import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s32319 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 878287698908119056) (lf 90117) (lf 90117)) (node (lf 7046897701) (lf 6862999537914772619308) (lf 7046897701) (lf 7046897701)) (node (lf 64327403610195) (lf 1004410480989077554) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867109) (lf 9002983966861419020308) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5033517067) (lf 1135006073083625524) (lf 5033517067) (lf 5033517067)) (node (lf 8929061901273753084066) (lf 7896044232040197341236) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139035) (lf 666607514057605128) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153058410180968664) (lf 1098997064119549988) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 14161240211) (lf 136352529055828) (lf 14161240211) (lf 14161240211)) (node (lf 8389140539) (lf 9150666026733141884986) (lf 8389140539) (lf 8389140539)) (node (lf 15906676933) (lf 9002902895471056437256) (lf 15906676933) (lf 15906676933)) (node (lf 17249050817) (lf 990889780730855474) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572230805) (lf 9298275985030361579536) (lf 121506572230805) (lf 121506572230805)) (node (lf 57730333745161) (lf 14965792804) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906726061) (lf 8560262104693537964044) (lf 15906726061) (lf 15906726061)) (node (lf 3457353) (lf 8560262135479863541828) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1204363) (lf 819744752848519196) (lf 1204363) (lf 1204363)) (node (lf 15771984011) (lf 7600896322462261133356) (lf 15771984011) (lf 15771984011)) (node (lf 64327672045589) (lf 1004413780731969604) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205941) (lf 93462246801444) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 9887652990688889487364) (lf 107214866645050) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7852204085) (lf 1080962874132201524) (lf 7852204085) (lf 7852204085)) (node (lf 8389369885) (lf 972852292208590856) (lf 8389369885) (lf 8389369885)) (node (lf 16846119099) (lf 945847186716295206) (lf 16846119099) (lf 16846119099))) (node (node (lf 810733704834072708) (lf 7084252365015470014480) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8388976669) (lf 981890277923520576) (lf 8388976669) (lf 8388976669)) (node (lf 9076870068535266164902) (lf 7748299120674179547148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 891820483057057848) (lf 3326217) (lf 3326217))) (node (node (lf 221199) (lf 7600869292068403839004) (lf 221199) (lf 221199)) (node (lf 1663173) (lf 1004400582834143244) (lf 1663173) (lf 1663173)) (node (lf 7449927759) (lf 990873288056274964) (lf 7449927759) (lf 7449927759)) (node (lf 3424597) (lf 8560280150977884684358) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 1135014318951071772) (lf 10000343173) (lf 10000343173)) (node (lf 15906218125) (lf 963864884029227052) (lf 15906218125) (lf 15906218125)) (node (lf 119311441649815) (lf 1004421477716131914) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130743) (lf 1098976173398310948) (lf 16712130743) (lf 16712130743))) (node (node (lf 5301739535) (lf 107215269298240) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 9298276004821570879540) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942181) (lf 8117333079141820743688) (lf 942181) (lf 942181)) (node (lf 1153060609606910172) (lf 8560280133385698639910) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 10805747849) (lf 7084360451406527102992) (lf 10805747849) (lf 10805747849)) (node (lf 1663171) (lf 117653516222536) (lf 1663171) (lf 1663171)) (node (lf 136355080093924) (lf 1098955282677268492) (lf 136355080093924) (lf 136355080093924)) (node (lf 3522847) (lf 1044946171204288568) (lf 3522847) (lf 3522847))) (node (node (lf 4362346525) (lf 8043618171436002656284) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 1004418175557320724) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 7969795161945964691476) (lf 132507192107241) (lf 132507192107241)) (node (lf 3260771) (lf 9003002018643323879512) (lf 3260771) (lf 3260771)))) (node (node (node (lf 11208417415) (lf 1080971124496269356) (lf 11208417415) (lf 11208417415)) (node (lf 16174817453) (lf 8855419034664868462636) (lf 16174817453) (lf 16174817453)) (node (lf 8120901717) (lf 1099000919389798492) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955258445950812216) (lf 1098986069003108388) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731940489) (lf 136352529055816) (lf 9731940489) (lf 9731940489)) (node (lf 8120639541) (lf 9150666024534118629430) (lf 8120639541) (lf 8120639541)) (node (lf 8929278100447367282850) (lf 972852292208754696) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 8707755008982864412714) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 8043645186436697161744) (lf 10537361547) (lf 10537361547)) (node (lf 118211393151111) (lf 981902372551442516) (lf 118211393151111) (lf 118211393151111)) (node (lf 16846250187) (lf 1044912086343680012) (lf 16846250187) (lf 16846250187)) (node (lf 3277117) (lf 1099008059235991608) (lf 3277117) (lf 3277117))) (node (node (lf 1400995) (lf 1116978477548503068) (lf 1400995) (lf 1400995)) (node (lf 1728595) (lf 127558314950692) (lf 1728595) (lf 1728595)) (node (lf 8255332403) (lf 8560172037099036901396) (lf 8255332403) (lf 8255332403)) (lf 3309941)))) (node (node (node (node (lf 155655) (lf 864770297789153296) (lf 155655) (lf 155655)) (node (lf 1333122668064718856) (lf 7896017206044386557996) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 51132995624981) (lf 1062972119552196658) (lf 51132995624981) (lf 51132995624981)) (node (lf 66528305913909) (lf 9003056024455457079316) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13624254603) (lf 107214598111286) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 8191345281055680184474) (lf 7305577260705321746440) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332443) (lf 1062977062656868388) (lf 8255332443) (lf 8255332443))) (node (node (lf 46732801187861) (lf 1117010368419266646) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959791645) (lf 963875879145504832) (lf 3959791645) (lf 3959791645)) (node (lf 7047274567) (lf 9002956938666584981512) (lf 7047274567) (lf 7047274567)) (node (lf 1157563659344281792) (lf 7305793456577180106802) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 121506840682637) (lf 7084324429206577840156) (lf 121506840682637) (lf 121506840682637)) (node (lf 12101532535098123517960) (lf 1004393985495842824) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 139104396091565) (lf 9003001976861882023948) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260747) (lf 8707854102468317904964) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1089541) (lf 864780749122306076) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 9150422824656682041388) (lf 24741897609229) (lf 24741897609229)) (node (lf 1761367) (lf 1004423676336767044) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863540) (lf 945849385739436068) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 95118293049483) (lf 1080971125435793466) (lf 95118293049483) (lf 95118293049483)) (node (lf 3557072917) (lf 9150512901047276126260) (lf 3557072917) (lf 3557072917)) (node (lf 139103053766813) (lf 1098953083654012936) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389566573) (lf 1062940778772758566) (lf 8389566573) (lf 8389566573))) (node (node (lf 1237139) (lf 9150287701274697891856) (lf 1237139) (lf 1237139)) (node (lf 516151) (lf 8043744292016778559552) (lf 516151) (lf 516151)) (node (lf 66528037642341) (lf 9002677717688710758412) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293453) (lf 990899676335603768) (lf 3293453) (lf 3293453))) (node (node (lf 1319063) (lf 8855247889082935050268) (lf 1319063) (lf 1319063)) (node (lf 14832722117) (lf 1004418175020449804) (lf 14832722117) (lf 14832722117)) (node (lf 1974511) (lf 747678905762365460) (lf 1974511) (lf 1974511)) (node (lf 3359067) (lf 8560280153176907939914) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 878300894926897196) (lf 13221666949) (lf 13221666949)) (node (lf 1958059) (lf 1135001672419442732) (lf 1958059) (lf 1958059)) (node (lf 135804116066455) (lf 1099000918181838922) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 115454224302116) (lf 16577781943) (lf 16577781943))) (node (node (lf 1171595) (lf 981890277923381312) (lf 1171595) (lf 1171595)) (node (lf 100617260679318) (lf 864791189650931766) (lf 100617260679318) (lf 100617260679318)) (node (lf 1892581) (lf 801715504221143048) (lf 1892581) (lf 1892581)) (node (lf 1056887) (lf 9002812842170206535722) (lf 1056887) (lf 1056887))) (node (node (lf 87970997764232) (lf 9150395787665754980368) (lf 87970997764232) (lf 87970997764232)) (node (lf 11953868501719538221060) (lf 138546787287112) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8255283307) (lf 765688906225369100) (lf 8255283307) (lf 8255283307)) (node (lf 3309861) (lf 1044950569250865208) (lf 3309861) (lf 3309861))) (node (node (lf 532513) (lf 864776895194464284) (lf 532513) (lf 532513)) (node (lf 1504262753983479822) (lf 1062972117538930708) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 1974511) (lf 909808493555810324) (lf 1974511) (lf 1974511)) (node (lf 3244397) (lf 8707908158857985982556) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1122313) (lf 1135014320024813612) (lf 1122313) (lf 1122313)) (node (lf 32439284441139) (lf 9298239971626505338924) (lf 32439284441139) (lf 32439284441139)) (node (lf 1794139) (lf 5460866824533992112136) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 1062958370958917668) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1204243) (lf 113262784577614) (lf 1204243) (lf 1204243)) (node (lf 102816351084699) (lf 8043645209526441345082) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047258181) (lf 1098953083654176776) (lf 7047258181) (lf 7047258181)) (node (lf 8658067577) (lf 8707809052178392956970) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698111123) (lf 79170474934288) (lf 14698111123) (lf 14698111123)) (node (lf 1035941177349128326) (lf 1117012562409111636) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941613) (lf 7969876222341210996748) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 8560181070686570725444) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 981870486714220572) (lf 1368103) (lf 1368103)) (node (lf 50033483997203) (lf 1004410480183771174) (lf 50033483997203) (lf 50033483997203)) (node (lf 16443662547) (lf 8117459186528457113620) (lf 16443662547) (lf 16443662547)) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 107212048072720) (lf 1106053) (lf 1106053)) (node (lf 12550774955) (lf 9297969755648862617644) (lf 12550774955) (lf 12550774955)) (node (lf 51133264076869) (lf 122609103093816) (lf 51133264076869) (lf 51133264076869)) (node (lf 112434528969722038816768052) (lf 91263223513124) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 13624369291) (lf 1080963977066709046) (lf 13624369291) (lf 13624369291)) (node (lf 3557187621) (lf 7896071253637961613364) (lf 3557187621) (lf 3557187621)) (node (lf 1810525) (lf 747672307484622856) (lf 1810525) (lf 1810525)) (node (lf 8255135803) (lf 801731996895559718) (lf 8255135803) (lf 8255135803))) (node (node (lf 10182981059645083369476) (lf 1135026965952036954) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362510365) (lf 1135012667535720512) (lf 4362510365) (lf 4362510365)) (node (lf 16577798375) (lf 8560280116893024223240) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 8117513246216660074546) (lf 3219847) (lf 3219847))) (node (node (lf 990879889489084564) (lf 7895981168451274506268) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12175256455500754599946) (lf 1004413776705437704) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15906676909) (lf 747678904554389524) (lf 15906676909) (lf 15906676909)) (node (lf 3457359) (lf 9003074065242245660740) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630585349) (lf 89620667334684) (lf 4630585349) (lf 4630585349)) (node (lf 59926403964941) (lf 864785692092792876) (lf 59926403964941) (lf 59926403964941)) (node (lf 12618104419557713788998) (lf 1004413780866187334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023543) (lf 1062942977795899428) (lf 2023543) (lf 2023543))) (node (node (lf 95118293049477) (lf 105557948629027) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322573461) (lf 1080962874132299828) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827031) (lf 7969741112153366380552) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 8560172046994641551398) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12282159251) (lf 7084324422609508073488) (lf 12282159251) (lf 12282159251)) (node (lf 17181450400) (lf 9150566950839874437184) (lf 17181450400) (lf 17181450400)) (node (lf 8121098345) (lf 882782497342259212) (lf 8121098345) (lf 8121098345)) (node (lf 3522833) (lf 909835981346619448) (lf 3522833) (lf 3522833))) (node (node (lf 1269903) (lf 7084369465202851627036) (lf 1269903) (lf 1269903)) (node (lf 1810629) (lf 122605478903828) (lf 1810629) (lf 1810629)) (node (lf 1958119) (lf 9002758786880050085908) (lf 1958119) (lf 1958119)) (node (lf 3408225) (lf 8707836095766389784658) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4764917767) (lf 864785697394393132) (lf 4764917767) (lf 4764917767)) (node (lf 130853293572238) (lf 963864884029325356) (lf 130853293572238) (lf 130853293572238)) (node (lf 9076798002144061472918) (lf 1062972121699680338) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528440295481) (lf 129749620293668) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1695887) (lf 1116998268757737507) (lf 1695887) (lf 1695887)) (node (lf 35737953558581) (lf 9150449851752004452406) (lf 35737953558581) (lf 35737953558581)) (node (lf 1876131) (lf 7969795155348894924808) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 1062942977796014122) (lf 974959) (lf 974959))) (node (node (lf 118757994446984) (lf 7084387473004291375120) (lf 118757994446984) (lf 118757994446984)) (node (lf 125357547602052) (lf 1117012562409111624) (lf 125357547602052) (lf 125357547602052)) (node (lf 8255266891) (lf 8560054939110678544396) (lf 8255266891) (lf 8255266891)) (node (lf 3244331) (lf 1044953867785797688) (lf 3244331) (lf 3244331))) (node (node (lf 1319057) (lf 8043645193033766928412) (lf 1319057) (lf 1319057)) (node (lf 13893197967) (lf 122607492284452) (lf 13893197967) (lf 13893197967)) (node (lf 1974509) (lf 1044916484390191124) (lf 1974509) (lf 1974509)) (lf 3285391))) (node (node (node (lf 9740205138888510980100) (lf 878304193998700596) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816619602099) (lf 819754093865517108) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033349713947) (lf 630578718380752904) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956283609) (lf 972892974139195428) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5570453523) (lf 1135020368882270286) (lf 5570453523) (lf 5570453523)) (node (lf 102816283967642) (lf 102260219117626) (lf 102816283967642) (lf 102816283967642)) (node (lf 7315693605) (lf 8117450172732132589576) (lf 7315693605) (lf 7315693605)) (node (lf 8658034801) (lf 8707854088174666743850) (lf 8658034801) (lf 8658034801))) (node (node (lf 8043618171440365453450) (lf 963849490866536464) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 57729259987013) (lf 1135043453861691476) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429734148749317144620) (lf 9002893890470824935436) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3227973) (lf 8707773037675025088580) (lf 3227973) (lf 3227973))) (node (node (lf 1035927981061849222) (lf 8043744272225569259548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 102158438020455122562727954) (lf 1044957720237375526) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 7969939277134040809492) (lf 16846315731) (lf 16846315731)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 1135014318145765392) (lf 1138823) (lf 1138823)) (node (lf 129205167038635) (lf 9150404810258172526636) (lf 129205167038635) (lf 129205167038635)) (node (lf 48933972254741) (lf 127558314950712) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905641320629) (lf 990883183660941348) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15944059559947) (lf 864793393975787578) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412517) (lf 9298023803242437673012) (lf 64324987412517) (lf 64324987412517)) (node (lf 51133398294557) (lf 882780298319003656) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980598971) (lf 8560090982201348735014) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147925139) (lf 1135043458626453624) (lf 12147925139) (lf 12147925139)) (node (lf 8389140509) (lf 8855365002464456196160) (lf 8389140509) (lf 8389140509)) (node (lf 16040911015) (lf 9003074032256896827400) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 9002983983354093436978) (lf 3285391) (lf 3285391))) (node (node (lf 270363) (lf 9297933718055750565916) (lf 270363) (lf 270363)) (node (lf 15772278987) (lf 1062972116733624328) (lf 15772278987) (lf 15772278987)) (node (lf 7584211051) (lf 882786895388770324) (lf 7584211051) (lf 7584211051)) (node (lf 3227987) (lf 8117540278809540624454) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2483200005) (lf 981891931620196380) (lf 2483200005) (lf 2483200005)) (node (lf 7315234829) (lf 9150449846254446313516) (lf 7315234829) (lf 7315234829)) (node (lf 119311441748167) (lf 1044957722384859206) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 945853783786012708) (lf 7986667575) (lf 7986667575))) (node (node (lf 6346382602072256233604) (lf 927847087293972544) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 134152566751380) (lf 9150566944242804670516) (lf 134152566751380) (lf 134152566751380)) (node (lf 1585337443753328672) (lf 9002758780282980319240) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 139104664527069) (lf 9002956955159259398182) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14429905047) (lf 9150359758868735950864) (lf 14429905047) (lf 14429905047)) (node (lf 614467) (lf 9298276011418640646208) (lf 614467) (lf 614467)) (node (lf 136905372803301) (lf 972854491231846412) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326229) (lf 1062958370958917688) (lf 3326229) (lf 3326229))) (node (node (lf 1826959) (lf 7084387479601361141788) (lf 1826959) (lf 1826959)) (node (lf 1810573) (lf 122605479067668) (lf 1810573) (lf 1810573)) (node (lf 1657386792662171752) (lf 9002776801278559600660) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3514795) (lf 8707908153360427843666) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 107213927120940) (lf 11208302727) (lf 11208302727)) (node (lf 1581201) (lf 1135001672419541036) (lf 1581201) (lf 1581201)) (node (lf 5973401673) (lf 1062972122102333528) (lf 5973401673) (lf 5973401673)) (node (lf 66528305946681) (lf 972885277557686308) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1224996691971784716) (lf 1135012667535679552) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 66524816023607) (lf 9150512902146787754038) (lf 66524816023607) (lf 66524816023607)) (node (lf 1892515) (lf 882780298319167496) (lf 1892515) (lf 1892515)) (node (lf 2105583) (lf 8560172049193664806954) (lf 2105583) (lf 2105583))) (node (node (lf 6107127827) (lf 864770298124697616) (lf 6107127827) (lf 6107127827)) (node (lf 98531217785703672605851654) (lf 1135043453861691464) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906726091) (lf 891789696731381772) (lf 15906726091) (lf 15906726091)) (node (lf 3277107) (lf 1062970465587003448) (lf 3277107) (lf 3277107))) (node (node (lf 319523) (lf 85767544700956) (lf 319523) (lf 319523)) (node (lf 1974479) (lf 122609103093796) (lf 1974479) (lf 1974479)) (node (lf 1990771) (lf 7453367392674450538516) (lf 1990771) (lf 1990771)) (lf 3482023))) (node (node (node (lf 1138699) (lf 107214463893556) (lf 1138699) (lf 1138699)) (node (lf 133603213615283) (lf 7084387492795500675124) (lf 133603213615283) (lf 133603213615283)) (node (lf 12765696388745191309338) (lf 8117197971152999383048) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1153058410315284712) (lf 1098993765584617508) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161191059) (lf 119857706909780) (lf 14161191059) (lf 14161191059)) (node (lf 1126002723126591642) (lf 963872580610719802) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15906709733) (lf 7969885227341442498568) (lf 15906709733) (lf 15906709733)) (node (lf 8657969217) (lf 891810587452309554) (lf 8657969217) (lf 8657969217))) (node (node (lf 6241361941) (lf 1134986279256752144) (lf 6241361941) (lf 6241361941)) (node (lf 57729259986953) (lf 9298239996915272777818) (lf 57729259986953) (lf 57729259986953)) (node (lf 139104396091627) (lf 9002902897670079692812) (lf 139104396091627) (lf 139104396091627)) (node (lf 3162439) (lf 8560235113882099269700) (lf 3162439) (lf 3162439))) (node (node (lf 3825524745) (lf 9150666010240467468316) (lf 3825524745) (lf 3825524745)) (node (lf 1089990970752647314) (lf 1004410480452206634) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867123) (lf 9002956945263654748180) (lf 68727597867123) (lf 68727597867123)) (lf 13086916643))))) (node (node (node (node (node (lf 155653) (lf 878301992559493136) (lf 155653) (lf 155653)) (node (lf 7046733833) (lf 7084360466799689891884) (lf 7046733833) (lf 7046733833)) (node (lf 48933972369429) (lf 1004413779524010034) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867093) (lf 8560280123490093989908) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9597722763) (lf 1135014320561684532) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 8043618184630142189620) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 138003407855819) (lf 6124985639985762959368) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056315) (lf 1044956066809085988) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 138551552344148) (lf 14161436819) (lf 14161436819)) (node (lf 3959857197) (lf 9298276008120105762874) (lf 3959857197) (lf 3959857197)) (node (lf 16443547845) (lf 8560199052099731406856) (lf 16443547845) (lf 16443547845)) (node (lf 17249018097) (lf 1044932977064607794) (lf 17249018097) (lf 17249018097))) (node (node (lf 121506572230797) (lf 6641602571436743295004) (lf 121506572230797) (lf 121506572230797)) (node (lf 12101460469257547055112) (lf 1004379691844468744) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104396091621) (lf 8707836057283482812428) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162443) (lf 8707836088069808390212) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 878301993364799516) (lf 1597579) (lf 1597579)) (node (lf 8633913990596238000266) (lf 837764094328520748) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 1004418178778546244) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461493) (lf 882798990016725028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9887652997286160605194) (lf 963877535123947578) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 31339638464533) (lf 1116991671688036404) (lf 31339638464533) (lf 31339638464533)) (node (lf 68725718556701) (lf 990866690986508296) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 972868784883171366) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 702640711539064848) (lf 1237015) (lf 1237015)) (node (lf 11658900732827557789724) (lf 1080969471202066496) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 1908841) (lf 7969660049559096819724) (lf 1908841) (lf 1908841)) (node (lf 3178765) (lf 909834881834975288) (lf 3178765) (lf 3178765))) (node (node (lf 188431) (lf 810733700471226396) (lf 188431) (lf 188431)) (node (lf 1810635) (lf 122604942196748) (lf 1810635) (lf 1810635)) (node (lf 16175194347) (lf 1044916484390027284) (lf 16175194347) (lf 16175194347)) (node (lf 3408215) (lf 9003002008747719229510) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 810742494416699427) (lf 13221568645) (lf 13221568645)) (node (lf 129753983303820) (lf 981879282807144492) (lf 129753983303820) (lf 129753983303820)) (node (lf 135804116164807) (lf 1004423676739420234) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577880279) (lf 107756703383588) (lf 16577880279) (lf 16577880279))) (node (node (lf 9731956875) (lf 963875879145439267) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407757334) (lf 7084387493895012302902) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 8560054936911655288840) (lf 942187) (lf 942187)) (node (lf 1139548161054703836) (lf 8707908129171172032550) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14563942549) (lf 810727102596153360) (lf 14563942549) (lf 14563942549)) (node (lf 1728707) (lf 119852807913544) (lf 1728707) (lf 1728707)) (node (lf 136355549880550) (lf 747674507715854348) (lf 136355549880550) (lf 136355549880550)) (node (lf 3178789) (lf 1062960569982206008) (lf 3178789) (lf 3178789))) (node (node (lf 270365) (lf 8855274910680699322396) (lf 270365) (lf 270365)) (node (lf 61028197556295) (lf 1004421474092253204) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194349) (lf 9002812830075578630164) (lf 16175194349) (lf 16175194349)) (node (lf 3309923) (lf 8707908156658962727000) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13355901063) (lf 1116987276527599660) (lf 13355901063) (lf 13355901063)) (node (lf 16174653585) (lf 9150566939844758159404) (lf 16174653585) (lf 16174653585)) (node (lf 8120901705) (lf 1062977070374420584) (lf 8120901705) (lf 8120901705)) (node (lf 113643491687329514818043960) (lf 972886377069330468) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 9731940489) (lf 138546787188771) (lf 9731940489) (lf 9731940489)) (node (lf 8120705081) (lf 864793387868880954) (lf 8120705081) (lf 8120705081)) (node (lf 1876069) (lf 990866690986672136) (lf 1876069) (lf 1876069)) (node (lf 2023663) (lf 8117477213021594533930) (lf 2023663) (lf 2023663))) (node (node (lf 12550643867) (lf 8855301925681393827856) (lf 12550643867) (lf 12550643867)) (node (lf 127008023044231) (lf 1080981565829988436) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846250155) (lf 1062926485121597452) (lf 16846250155) (lf 16846250155)) (node (lf 3350935) (lf 7748524331441874059332) (lf 3350935) (lf 3350935))) (node (node (lf 1466531) (lf 1134992876326420508) (lf 1466531) (lf 1466531)) (node (lf 50033618231379) (lf 129757338239012) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 8707745989688981749780) (lf 7718199347) (lf 7718199347)) (lf 3252619)))) (node (node (node (node (lf 155659) (lf 878307490117713936) (lf 155659) (lf 155659)) (node (lf 10994736881380184383522) (lf 8043591158634331406380) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 64327135158341) (lf 1099000916571226162) (lf 64327135158341) (lf 64327135158341)) (node (lf 68727329169461) (lf 9003074038853966594068) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476787339) (lf 927848737836482614) (lf 11476787339) (lf 11476787339)) (node (lf 3825639475) (lf 864790089333997620) (lf 3825639475) (lf 3825639475)) (node (lf 9224371956933029675162) (lf 7748299118475156291592) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332411) (lf 1099005860212703268) (lf 8255332411) (lf 8255332411))) (node (node (lf 10182836931262867980292) (lf 1135024766928781398) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8389091373) (lf 981890277923422272) (lf 8389091373) (lf 8389091373)) (node (lf 7047274535) (lf 8117540244724680163336) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 8560172053591711318066) (lf 3162371) (lf 3162371))) (node (node (lf 121506572181645) (lf 774704902646890524) (lf 121506572181645) (lf 121506572181645)) (node (lf 1663051) (lf 74771019005960) (lf 1663051) (lf 1663051)) (node (lf 16175177901) (lf 8707908114877520871436) (lf 16175177901) (lf 16175177901)) (node (lf 3293515) (lf 9003002007648207601732) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 878307490923020316) (lf 872488965) (lf 872488965)) (node (lf 59926403964965) (lf 9297996777246626889772) (lf 59926403964965) (lf 59926403964965)) (node (lf 48934106587207) (lf 1044957722250641476) (lf 48934106587207) (lf 48934106587207)) (node (lf 1117027414004498612) (lf 972870983906312228) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10537246859) (lf 1116999922454822970) (lf 10537246859) (lf 10537246859)) (node (lf 7852171301) (lf 9298086853637220974644) (lf 7852171301) (lf 7852171301)) (node (lf 16980353181) (lf 747672308692598792) (lf 16980353181) (lf 16980353181)) (node (lf 8389566557) (lf 1098969576328593446) (lf 8389566557) (lf 8389566557))) (node (node (lf 1237127) (lf 9297861653864642740240) (lf 1237127) (lf 1237127)) (node (lf 1581121) (lf 8855401031261475225664) (lf 1581121) (lf 1581121)) (node (lf 7584161893) (lf 747674506507878412) (lf 7584161893) (lf 7584161893)) (node (lf 3326221) (lf 1044942872669356088) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 9150395794262824747036) (lf 1319055) (lf 1319055)) (node (lf 15906463941) (lf 1004421473555382284) (lf 15906463941) (lf 15906463941)) (node (lf 16040943823) (lf 7231871355800711905300) (lf 16040943823) (lf 16040943823)) (node (lf 3391835) (lf 8707854105766852788298) (lf 3391835) (lf 3391835)))) (node (node (node (lf 882786900221427845) (lf 878301994438541356) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368207) (lf 8855364991469339918380) (lf 1368207) (lf 1368207)) (node (lf 9076798002144061571270) (lf 1004421478253002834) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 118753161838628) (lf 16577650871) (lf 16577650871))) (node (node (lf 13892706443) (lf 981891934036115520) (lf 13892706443) (lf 13892706443)) (node (lf 135252212596902) (lf 7896071254737473241142) (lf 135252212596902) (lf 135252212596902)) (node (lf 1925349) (lf 7231925392399170682888) (lf 1925349) (lf 1925349)) (node (lf 1056879) (lf 882798990016839722) (lf 1056879) (lf 1056879))) (node (node (lf 972865490509791368) (lf 9297969740255699828752) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 11953940559313576148996) (lf 1117010363385823304) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315742795) (lf 7305676342096147333132) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 1062964968028782648) (lf 3326245) (lf 3326245))) (node (node (lf 1319069) (lf 7600923335263932383260) (lf 1319069) (lf 1319069)) (node (lf 1504262753983447054) (lf 1099000914557960212) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175177961) (lf 945837291111645204) (lf 16175177961) (lf 16175177961)) (node (lf 3260781) (lf 9003056064037875679324) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1140924423) (lf 819754099167117364) (lf 1140924423) (lf 1140924423)) (node (lf 63225878437907) (lf 9298276000423524368428) (lf 63225878437907) (lf 63225878437907)) (node (lf 51133398278219) (lf 630578717038575624) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 1098987168514752548) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3422724115) (lf 963883583041880142) (lf 3422724115) (lf 3422724115)) (node (lf 138001260109995) (lf 8855301948771138011194) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258149) (lf 7305793433487435923464) (lf 7047258149) (lf 7047258149)) (node (lf 8658067569) (lf 8117540263416377835562) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627467) (lf 1080943082922901520) (lf 12550627467) (lf 12550627467)) (node (lf 1035945575395639430) (lf 1135026961187029076) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 68727060930667) (lf 8117450174931155845132) (lf 68727060930667) (lf 68727060930667)) (node (lf 3522881) (lf 8707755023276515573828) (lf 3522881) (lf 3522881))) (node (node (lf 12282290311) (lf 1080949679992766492) (lf 12282290311) (lf 12282290311)) (node (lf 50033618214931) (lf 1004413778718703654) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 8560181044298291658772) (lf 16443662515) (lf 16443662515)) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 963877532305375248) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 7084369473998944649260) (lf 11611234443) (lf 11611234443)) (node (lf 64327672078421) (lf 122609640030264) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434676543674628493180980) (lf 882796790993436708) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13624500363) (lf 1080971125167358006) (lf 13624500363) (lf 13624500363)) (node (lf 3557187605) (lf 8043645206227906461748) (lf 3557187605) (lf 3557187605)) (node (lf 6241869909) (lf 765686706262540296) (lf 6241869909) (lf 6241869909)) (node (lf 16980599027) (lf 7748434242956652068902) (lf 16980599027) (lf 16980599027))) (node (node (lf 83418980840616371454885892) (lf 1117024662070427760) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8389140533) (lf 927847081992372288) (lf 8389140533) (lf 8389140533)) (node (lf 15638257863) (lf 9003001974662858768392) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 8560235103986494619698) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489084556) (lf 8043555121041219354652) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12175328513094792527882) (lf 1004418174752014344) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16980484269) (lf 765693303332306964) (lf 16980484269) (lf 16980484269)) (node (lf 3490127) (lf 7969939304621831503942) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409392645) (lf 107212853379100) (lf 1409392645) (lf 1409392645)) (node (lf 3020201997) (lf 7896071249239915102252) (lf 3020201997) (lf 3020201997)) (node (lf 12617969311018801217558) (lf 1004418178912763974) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 8121147479) (lf 97860293378084) (lf 8121147479) (lf 8121147479))) (node (node (lf 10537246853) (lf 105564055601216) (lf 10537246853) (lf 10537246853)) (node (lf 12148162708) (lf 1116991671688134708) (lf 12148162708) (lf 12148162708)) (node (lf 1827023) (lf 8117315064743311228936) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 9002893904764476096550) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14429642899) (lf 774698305577123856) (lf 14429642899) (lf 14429642899)) (node (lf 1597507) (lf 9298140903429819285568) (lf 1597507) (lf 1597507)) (node (lf 7584161865) (lf 891789696731217932) (lf 7584161865) (lf 7584161865)) (node (lf 3178773) (lf 972886377069330488) (lf 3178773) (lf 3178773))) (node (node (lf 1826971) (lf 819740898920677404) (lf 1826971) (lf 1826971)) (node (lf 1941701) (lf 1004393986301149204) (lf 1941701) (lf 1941701)) (node (lf 1958095) (lf 765693304271880212) (lf 1958095) (lf 1958095)) (node (lf 3440993) (lf 9002984000946279481426) (lf 3440993) (lf 3440993)))) (node (node (node (lf 4765048839) (lf 878307491996762156) (lf 4765048839) (lf 4765048839)) (node (lf 1581229) (lf 981879282807242796) (lf 1581229) (lf 1581229)) (node (lf 9076798001593970114710) (lf 1099000918718709842) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 70926621122665) (lf 134148203675684) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1187857) (lf 1116998271643877440) (lf 1187857) (lf 1187857)) (node (lf 3825655861) (lf 1080963973643829302) (lf 3825655861) (lf 3825655861)) (node (lf 1925351) (lf 8117369107938839773192) (lf 1925351) (lf 1925351)) (node (lf 14093889000144529899582) (lf 1098971775351849002) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 118757994430600) (lf 8855274904083629555728) (lf 118757994430600) (lf 118757994430600)) (node (lf 1630279) (lf 1135026961187029064) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 8707628891700623392780) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 1062968266563715128) (lf 3309867) (lf 3309867))) (node (node (lf 1581217) (lf 8855301932278463594524) (lf 1581217) (lf 1581217)) (node (lf 16040714439) (lf 14965735460) (lf 16040714439) (lf 16040714439)) (node (lf 17248952553) (lf 1062930883168108564) (lf 17248952553) (lf 17248952553)) (lf 3375473))) (node (node (node (lf 9731907719) (lf 864790095440904244) (lf 9731907719) (lf 9731907719)) (node (lf 100617462112403) (lf 7896026217641687826484) (lf 100617462112403) (lf 100617462112403)) (node (lf 12765696388745191374922) (lf 7231754255613330292744) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 136905641238745) (lf 990907372917112868) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10134659219) (lf 117658683621460) (lf 10134659219) (lf 10134659219)) (node (lf 137451504287914) (lf 1080966172667084858) (lf 137451504287914) (lf 137451504287914)) (node (lf 7852564549) (lf 8560172030501967134728) (lf 7852564549) (lf 7852564549)) (node (lf 1056889) (lf 9003001993354556440618) (lf 1056889) (lf 1056889))) (node (node (lf 1286173) (lf 981863889644453904) (lf 1286173) (lf 1286173)) (node (lf 40136939708425) (lf 9150566962934502342742) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788193594314407980) (lf 7969885229540465754124) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3260741) (lf 9002920942854914785348) (lf 3260741) (lf 3260741))) (node (node (lf 3825524773) (lf 8855419025868775440412) (lf 3825524773) (lf 3825524773)) (node (lf 1089990970954113218) (lf 1062972118746890278) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 8117513229723985657876) (lf 16846315699) (lf 16846315699)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 774708756574732316) (lf 1204359) (lf 1204359)) (node (lf 129204227498123) (lf 9297978762848117375020) (lf 129204227498123) (lf 129204227498123)) (node (lf 64327403610133) (lf 129757338239032) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 1044926379994693668) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15944059559941) (lf 102265520717882) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412501) (lf 98961684234292) (lf 64324987412501) (lf 64324987412501)) (node (lf 68725718605853) (lf 891787497707962376) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 9002812839971183280166) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537312389) (lf 6346382602065745772560) (lf 10537312389) (lf 10537312389)) (node (lf 3557138461) (lf 9150512907644345892928) (lf 3557138461) (lf 3557138461)) (node (lf 16577781959) (lf 666609713080860684) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 8560280139982768406578) (lf 3293443) (lf 3293443))) (node (node (lf 270359) (lf 6862999529118679597084) (lf 270359) (lf 270359)) (node (lf 13893197963) (lf 1099000913752653832) (lf 13893197963) (lf 13893197963)) (node (lf 7584211047) (lf 891794094777729044) (lf 7584211047) (lf 7584211047)) (node (lf 3277139) (lf 8560262136579375169606) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630683653) (lf 1080953531236483100) (lf 4630683653) (lf 4630683653)) (node (lf 11611234445) (lf 9298023798844391161900) (lf 11611234445) (lf 11611234445)) (node (lf 135804250415315) (lf 1062972120894373958) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130803) (lf 972875381952888868) (lf 16712130803) (lf 16712130803))) (node (node (lf 1171471) (lf 927848738507571264) (lf 1171471) (lf 1171471)) (node (lf 16376045716) (lf 9298140896832749518900) (lf 16376045716) (lf 16376045716)) (node (lf 193522637176864) (lf 765686707202113544) (lf 193522637176864) (lf 193522637176864)) (node (lf 9445872513900345131228) (lf 8560262118987189125158) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10134659209) (lf 9297933711458680799248) (lf 10134659209) (lf 10134659209)) (node (lf 680003) (lf 113255335444552) (lf 680003) (lf 680003)) (node (lf 1117024664621465828) (lf 990868890009763852) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391773) (lf 1098987168514752568) (lf 3391773) (lf 3391773))) (node (node (lf 999887088542466190) (lf 837755297430192156) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1941645) (lf 1004410478975811604) (lf 1941645) (lf 1941645)) (node (lf 1657395039200723052) (lf 801722101290909716) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539297) (lf 9003056058540317540434) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13355786375) (lf 963877534184423468) (lf 13355786375) (lf 13355786375)) (node (lf 1974465) (lf 8855401020266358947884) (lf 1974465) (lf 1974465)) (node (lf 8120901719) (lf 1099000919121363032) (lf 8120901719) (lf 8120901719)) (node (lf 66527500640313) (lf 990899676335603748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784712) (lf 1135014321366990912) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 8120639543) (lf 981884780365381686) (lf 8120639543) (lf 8120639543)) (node (lf 1990891) (lf 891787497708126216) (lf 1990891) (lf 1990891)) (node (lf 2105567) (lf 8707746001783609655338) (lf 2105567) (lf 2105567))) (node (node (lf 6107127819) (lf 7600923328666862616592) (lf 6107127819) (lf 6107127819)) (node (lf 98531217821732469624815622) (lf 963883575726997582) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906726059) (lf 945832893065134092) (lf 15906726059) (lf 15906726059)) (node (lf 3309875) (lf 1098999263142838328) (lf 3309875) (lf 3309875))) (node (node (lf 352291) (lf 963856087936204828) (lf 352291) (lf 352291)) (node (lf 1695889) (lf 122609640030244) (lf 1695889) (lf 1695889)) (node (lf 7852679251) (lf 7748515297854340235284) (lf 7852679251) (lf 7852679251)) (lf 3506545))) (node (node (node (lf 1812045835) (lf 107214463991860) (lf 1812045835) (lf 1812045835)) (node (lf 102816619585683) (lf 837768491569725492) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510733439179) (lf 8559919828922833928200) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153058410315284696) (lf 990910671452045348) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12013723795) (lf 119859854393428) (lf 12013723795) (lf 12013723795)) (node (lf 4362559541) (lf 1080966172667183162) (lf 4362559541) (lf 4362559541)) (node (lf 16443580645) (lf 8117459179931387346952) (lf 16443580645) (lf 16443580645)) (node (lf 1056833) (lf 909824986230226994) (lf 1056833) (lf 1056833))) (node (node (lf 6241361933) (lf 9298140877041540218896) (lf 6241361933) (lf 6241361933)) (node (lf 57730333745221) (lf 9298276025712291807322) (lf 57730333745221) (lf 57730333745221)) (node (lf 132507057873069) (lf 8117513225325939146764) (lf 132507057873069) (lf 132507057873069)) (node (lf 3211591) (lf 8707809066472044118084) (lf 3211591) (lf 3211591))) (node (node (lf 7046897703) (lf 9298239962830412316700) (lf 7046897703) (lf 7046897703)) (node (lf 8929206034056095482002) (lf 1004418177033715754) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 8117540251321749930004) (lf 66528306159701) (lf 66528306159701)) (lf 119859854393379))))) (node (node (node (node (node (lf 286725) (lf 864770297587589136) (lf 286725) (lf 286725)) (node (lf 7046897673) (lf 810742495758942252) (lf 7046897673) (lf 7046897673)) (node (lf 51132995625029) (lf 1004423675128807474) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867061) (lf 9003001981259928535060) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10403029131) (lf 837769597188259894) (lf 10403029131) (lf 10403029131)) (node (lf 8929061900174174208146) (lf 8855274923874838855732) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003407790235) (lf 666607515399782408) (lf 138003407790235) (lf 138003407790235)) (node (lf 8389615707) (lf 1062970465587003428) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 981902379597906006) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959857181) (lf 927847081589669952) (lf 3959857181) (lf 3959857181)) (node (lf 1099008067021611204) (lf 8117513223126915891208) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 17249018049) (lf 1062947375842525234) (lf 17249018049) (lf 17249018049))) (node (node (lf 88521223348365) (lf 6715389547731715719196) (lf 88521223348365) (lf 88521223348365)) (node (lf 12101532526851584983048) (lf 1004384089891045384) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 132507057823917) (lf 8560280119092047478796) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195211) (lf 9002983993249698086980) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 837759151358033948) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 8043618180232095678508) (lf 1417261) (lf 1417261)) (node (lf 102762974726248130400632852) (lf 1004421477313478724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982863588) (lf 891806189405683748) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9887652997285959254020) (lf 981891933633462330) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 64325255864357) (lf 1135006070465953844) (lf 64325255864357) (lf 64325255864357)) (node (lf 16980353243) (lf 1044909887320260616) (lf 16980353243) (lf 16980353243)) (node (lf 2072701) (lf 990883183661088806) (lf 2072701) (lf 2072701))) (node (node (lf 5838659603) (lf 8043483056850111528976) (lf 5838659603) (lf 5838659603)) (node (lf 532543) (lf 1116998268757901376) (lf 532543) (lf 532543)) (node (lf 66528037642343) (lf 8117234002149041668108) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244301) (lf 945863679390810168) (lf 3244301) (lf 3244301))) (node (node (lf 10551816850932691550222) (lf 7896017197248293535772) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 1941707) (lf 1004410478438940684) (lf 1941707) (lf 1941707)) (node (lf 16175194343) (lf 1062930883167944724) (lf 16175194343) (lf 16175194343)) (node (lf 3424599) (lf 8707908146763358076998) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 810742501865848876) (lf 10000375941) (lf 10000375941)) (node (lf 1400999) (lf 1080958476085690412) (lf 1400999) (lf 1400999)) (node (lf 118211661586583) (lf 1044957722653294666) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880247) (lf 108856349229092) (lf 16577880247) (lf 16577880247))) (node (node (lf 9731956871) (lf 963877535526600768) (lf 9731956871) (lf 9731956871)) (node (lf 100617327796375) (lf 864791188845625398) (lf 100617327796375) (lf 100617327796375)) (node (lf 942147) (lf 8707628889501600137224) (lf 942147) (lf 942147)) (node (lf 1153060609204256988) (lf 9003056034351061729318) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14563844233) (lf 810727103401459728) (lf 14563844233) (lf 14563844233)) (node (lf 1613893) (lf 131948912214088) (lf 1613893) (lf 1613893)) (node (lf 136355549880548) (lf 8560036924712169029644) (lf 136355549880548) (lf 136355549880548)) (node (lf 3227941) (lf 972892974139195448) (lf 3227941) (lf 3227941))) (node (node (lf 4362346513) (lf 9150422815860589019164) (lf 4362346513) (lf 4362346513)) (node (lf 43435743043599) (lf 1004423673115541524) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194345) (lf 882786895388934164) (lf 16175194345) (lf 16175194345)) (node (lf 3342691) (lf 9003056061838852423768) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13356032135) (lf 1116999921515298860) (lf 13356032135) (lf 13356032135)) (node (lf 131954281644176) (lf 9298140892434703007788) (lf 131954281644176) (lf 131954281644176)) (node (lf 16711885015) (lf 1099005867393450088) (lf 16711885015) (lf 16711885015)) (node (lf 113643749955258445145505848) (lf 990900775847247908) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1187981) (lf 138546787188803) (lf 1187981) (lf 1187981)) (node (lf 1531963) (lf 864793388674187322) (lf 1531963) (lf 1531963)) (node (lf 7315726437) (lf 1044909887320424456) (lf 7315726437) (lf 7315726437)) (node (lf 2023647) (lf 8560199070791429079082) (lf 2023647) (lf 2023647))) (node (node (lf 14698127515) (lf 9150449830861283524624) (lf 14698127515) (lf 14698127515)) (node (lf 1035945575865442498) (lf 1117010363385823316) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15772246187) (lf 7305793435686459179020) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 7969885260326791331908) (lf 3440961) (lf 3440961))) (node (node (lf 3557138469) (lf 7896134290838605381660) (lf 3557138469) (lf 3557138469)) (node (lf 47834460741651) (lf 134155384815652) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577896691) (lf 9002893894868871446548) (lf 16577896691) (lf 16577896691)) (lf 3424633)))) (node (node (node (node (lf 286739) (lf 107212047974416) (lf 286739) (lf 286739)) (node (lf 10994736873683535806474) (lf 8855247897879028072492) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 46734814781461) (lf 122608700391480) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676557187077582389332) (lf 765703198936973348) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13624270987) (lf 107214598209590) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579237) (lf 7600923348458071916596) (lf 31339638579237) (lf 31339638579237)) (node (lf 9224371956933029609626) (lf 8559955857719852957704) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255266907) (lf 1099008059235991588) (lf 8255266907) (lf 8255266907))) (node (node (lf 10182981046450943836164) (lf 1080983770423492698) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389091357) (lf 1080969471201968192) (lf 8389091357) (lf 8389091357)) (node (lf 6912794663) (lf 8560262102494514708488) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 8560181060790966075442) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 7600833263271384809500) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979639883) (lf 122604673761288) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980484325) (lf 9003056020057410568204) (lf 16980484325) (lf 16980484325)) (node (lf 3342667) (lf 8707908145663846449220) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 107212853280796) (lf 1409359877) (lf 1409359877)) (node (lf 3020251149) (lf 864785691287486508) (lf 3020251149) (lf 3020251149)) (node (lf 48934106587159) (lf 1062972120760156228) (lf 48934106587159) (lf 48934106587159)) (node (lf 1135041812513980596) (lf 990885382684229668) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11610988683) (lf 1135009371618508858) (lf 11610988683) (lf 11610988683)) (node (lf 7852171285) (lf 963869282075836468) (lf 7852171285) (lf 7852171285)) (node (lf 138553297944732) (lf 7231871349203642138632) (lf 138553297944732) (lf 138553297944732)) (node (lf 8389501021) (lf 7305793449980110340134) (lf 8389501021) (lf 8389501021))) (node (node (lf 1499287) (lf 6641602564839673528336) (lf 1499287) (lf 1499287)) (node (lf 11806492703664705568800) (lf 9298122889031309770816) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047258185) (lf 765688905285795852) (lf 7047258185) (lf 7047258185)) (node (lf 3457297) (lf 1062957271447273528) (lf 3457297) (lf 3457297))) (node (node (lf 1826977) (lf 9297969746852769595420) (lf 1826977) (lf 1826977)) (node (lf 15906611403) (lf 1044957718492545036) (lf 15906611403) (lf 15906611403)) (node (lf 1958123) (lf 7748380189865518874644) (lf 1958123) (lf 1958123)) (node (lf 3318163) (lf 8117540285406610391122) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 837764099630121004) (lf 1105927) (lf 1105927)) (node (lf 1958055) (lf 9150512896649229615148) (lf 1958055) (lf 1958055)) (node (lf 8191327264458147414166) (lf 1004423677276291154) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2039929) (lf 120952453529636) (lf 2039929) (lf 2039929))) (node (node (lf 1171591) (lf 1080969474624847936) (lf 1171591) (lf 1171591)) (node (lf 135252212596886) (lf 8043645207327418089526) (lf 135252212596886) (lf 135252212596886)) (node (lf 1990885) (lf 7305712368694143107080) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 972870983906426922) (lf 1007735) (lf 1007735))) (node (node (lf 118757994446996) (lf 7084369458605781860368) (lf 118757994446996) (lf 118757994446996)) (node (lf 97926681115941660810297348) (lf 1135024762163740744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742763) (lf 7969759128750899150860) (lf 7315742763) (lf 7315742763)) (node (lf 3424553) (lf 1098993765584617528) (lf 3424553) (lf 3424553))) (node (node (lf 10805813393) (lf 864776895999770652) (lf 10805813393) (lf 10805813393)) (node (lf 13893198023) (lf 122606686879780) (lf 13893198023) (lf 13893198023)) (node (lf 16175177961) (lf 972858889278521364) (lf 16175177961) (lf 16175177961)) (node (lf 3309933) (lf 9003074085033454960744) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1140924421) (lf 878301994975412276) (lf 1140924421) (lf 1140924421)) (node (lf 92487031301390908245950482) (lf 6863008549512073887796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 67626206978123) (lf 6124949611188743929864) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775456473) (lf 972888576092618788) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 5570207763) (lf 981897981551394894) (lf 5570207763) (lf 5570207763)) (node (lf 138001260109979) (lf 9150449853951027707962) (lf 138001260109979) (lf 138001260109979)) (node (lf 7852630117) (lf 7748515291257270468616) (lf 7852630117) (lf 7852630117)) (node (lf 1056893) (lf 8707836073776157229098) (lf 1056893) (lf 1056893))) (node (node (lf 14698111115) (lf 1116971880478736400) (lf 14698111115) (lf 14698111115)) (node (lf 8486466157489704943750) (lf 1117024657037197396) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 68727060930661) (lf 8560172032700990390284) (lf 68727060930661) (lf 68727060930661)) (node (lf 3547567) (lf 9002902928456405270596) (lf 3547567) (lf 3547567))) (node (node (lf 15503646887) (lf 1116978477548601372) (lf 15503646887) (lf 15503646887)) (node (lf 63228026183699) (lf 1004418176765280294) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 9002902902068126203924) (lf 16577880275) (lf 16577880275)) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 981891930814890000) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 819749695013699628) (lf 15772000427) (lf 15772000427)) (node (lf 51133264076821) (lf 122610042732600) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676557187076642734132) (lf 945847186716147748) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 7453250302387237781643) (lf 1116999922186387510) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171315) (lf 8855301945472603127860) (lf 7852171315) (lf 7852171315)) (node (lf 8389369947) (lf 801715503818375176) (lf 8389369947) (lf 8389369947)) (node (lf 16980599019) (lf 7969795171841569341478) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182981059645553156100) (lf 1135039058432458864) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 4362444829) (lf 7896134310629814681664) (lf 4362444829) (lf 4362444829)) (node (lf 15638257831) (lf 8707908112678497615880) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 8117540267814424346674) (lf 3252619) (lf 3252619))) (node (node (lf 990878240020267148) (lf 8855211860285916020764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12175328519691862294538) (lf 1004423672310235144) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 9298240007368016167084) (lf 801722100888141844) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539279) (lf 8117513257211776352326) (lf 3539279) (lf 3539279)))) (node (node (node (lf 2483134469) (lf 963877533110681628) (lf 2483134469) (lf 2483134469)) (node (lf 7315234853) (lf 8043645201829859950636) (lf 7315234853) (lf 7315234853)) (node (lf 12618104419557713788950) (lf 1004421477447696454) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 882803388063301668) (lf 8121147447) (lf 8121147447))) (node (node (lf 11610988677) (lf 105557948653632) (lf 11610988677) (lf 11610988677)) (node (lf 16376045746) (lf 1135006070466052148) (lf 16376045746) (lf 16376045746)) (node (lf 193522637176920) (lf 8560036922513145774088) (lf 193522637176920) (lf 193522637176920)) (node (lf 141304224719085) (lf 8560181054193896308774) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 8043555114444149587984) (lf 12282159239) (lf 12282159239)) (node (lf 565315) (lf 9150666030031676768320) (lf 565315) (lf 565315)) (node (lf 8121032777) (lf 909804095509135372) (lf 8121032777) (lf 8121032777)) (node (lf 3277077) (lf 990900775847247928) (lf 3277077) (lf 3277077))) (node (node (lf 1237135) (lf 819740899725983772) (lf 1237135) (lf 1237135)) (node (lf 1613965) (lf 1004396185324437524) (lf 1613965) (lf 1613965)) (node (lf 1974385) (lf 7969759133148945661972) (lf 1974385) (lf 1974385)) (node (lf 3473761) (lf 8560280157574954451026) (lf 3473761) (lf 3473761)))) (node (node (node (lf 9597689991) (lf 94568939323436) (lf 9597689991) (lf 9597689991)) (node (lf 1417361) (lf 1080958476085788716) (lf 1417361) (lf 1417361)) (node (lf 1777753) (lf 1004423677678944344) (lf 1777753) (lf 1777753)) (node (lf 66528306077785) (lf 891820483057057828) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035172900632860393480) (lf 1135012667535654947) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 1116992771199664182) (lf 66524279136309) (lf 66524279136309)) (node (lf 1990887) (lf 8560090965708674318344) (lf 1990887) (lf 1990887)) (node (lf 2105595) (lf 7305793452179133595690) (lf 2105595) (lf 2105595))) (node (node (lf 1269787) (lf 9150422809263519252496) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1117024657037197384) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040960235) (lf 9002812825677532119052) (lf 16040960235) (lf 16040960235)) (node (lf 3326251) (lf 1098997064119550008) (lf 3326251) (lf 3326251))) (node (node (lf 12953329809) (lf 9150449837458353291292) (lf 12953329809) (lf 12953329809)) (node (lf 13893165199) (lf 122608700391460) (lf 13893165199) (lf 13893165199)) (node (lf 1974505) (lf 1098959680723943444) (lf 1974505) (lf 1974505)) (lf 3441009))) (node (node (node (lf 9731907717) (lf 878307492533633076) (lf 9731907717) (lf 9731907717)) (node (lf 133602945179827) (lf 8043600170231632674868) (lf 133602945179827) (lf 133602945179827)) (node (lf 12765561280206010400794) (lf 7305541231908302716936) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 141303956185305) (lf 1044950569250865188) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10403094675) (lf 117653516222531) (lf 10403094675) (lf 10403094675)) (node (lf 137451504287898) (lf 1116994970222919738) (lf 137451504287898) (lf 137451504287898)) (node (lf 7852564517) (lf 8707745983091911983112) (lf 7852564517) (lf 7852564517)) (node (lf 8658034753) (lf 8707908131370195288106) (lf 8658034753) (lf 8658034753))) (node (node (lf 1946329101) (lf 1080943082922999824) (lf 1946329101) (lf 1946329101)) (node (lf 57730333745223) (lf 9298140915524447191126) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788191944845590572) (lf 8560181039900245147660) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3293509) (lf 7969939303522319876164) (lf 3293509) (lf 3293509))) (node (node (lf 2617548809) (lf 9150566931048665137180) (lf 2617548809) (lf 2617548809)) (node (lf 981902380672499858) (lf 1099000915765919782) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 8560235087493820203028) (lf 16309182643) (lf 16309182643)) (lf 3383707)))) (node (node (node (node (lf 1335431) (lf 878296495806578716) (lf 1335431) (lf 1335431)) (node (lf 12550758539) (lf 7084387488397454164012) (lf 12550758539) (lf 12550758539)) (node (lf 64327672045637) (lf 134155384815672) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104933028069) (lf 1062940778772611108) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 24740957921293) (lf 107214866546746) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639461) (lf 963869282075738164) (lf 3825639461) (lf 3825639461)) (node (lf 8389369941) (lf 909801896485879816) (lf 8389369941) (lf 8389369941)) (node (lf 16846315707) (lf 882796790993584166) (lf 16846315707) (lf 16846315707))) (node (node (lf 12147990677) (lf 6641530507245635469328) (lf 12147990677) (lf 12147990677)) (node (lf 8389042221) (lf 9298086860234290741312) (lf 8389042221) (lf 8389042221)) (node (lf 16577781927) (lf 666609714423037964) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 9003056040948131495986) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 7084360458003596869660) (lf 270351) (lf 270351)) (node (lf 14698504331) (lf 1004384090159480844) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 945837291111481364) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 8707836089169320017990) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4630814725) (lf 1080971123422527516) (lf 4630814725) (lf 4630814725)) (node (lf 15906218155) (lf 927836086473392172) (lf 15906218155) (lf 15906218155)) (node (lf 119311441748119) (lf 1099000917913403462) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130791) (lf 990889780730806308) (lf 16712130791) (lf 16712130791))) (node (node (lf 1140973579) (lf 105558753935395) (lf 1140973579) (lf 1140973579)) (node (lf 1499191) (lf 9150666023434607001652) (lf 1499191) (lf 1499191)) (node (lf 193522637144096) (lf 7231889363602151653384) (lf 193522637144096) (lf 193522637144096)) (node (lf 1153060609606975724) (lf 8707836071577133973542) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 14563860629) (lf 6715425569931664982032) (lf 14563860629) (lf 14563860629)) (node (lf 1614019) (lf 1117005965339246664) (lf 1614019) (lf 1614019)) (node (lf 1117024664621465828) (lf 1044912086343516172) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3473695) (lf 972888576092618808) (lf 3473695) (lf 3473695))) (node (node (lf 1318945) (lf 837755298235498524) (lf 1318945) (lf 1318945)) (node (lf 14832672909) (lf 1004411578487455764) (lf 14832672909) (lf 14832672909)) (node (lf 1657395039200723048) (lf 7231925398996240449556) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3162467) (lf 8560280160873489334360) (lf 3162467) (lf 3162467)))) (node (node (node (lf 11208351879) (lf 981891932693938220) (lf 11208351879) (lf 11208351879)) (node (lf 1974417) (lf 9150548925446248644652) (lf 1974417) (lf 1974417)) (node (lf 66526426882121) (lf 1044957723861254236) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943320) (lf 1044942872669356068) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1224996691971768328) (lf 13086916680) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4362543157) (lf 1080963973643927606) (lf 4362543157) (lf 4362543157)) (node (lf 1925315) (lf 909801896486043656) (lf 1925315) (lf 1925315)) (node (lf 2056439) (lf 8117459198623085019178) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 864770298930003984) (lf 6107389979) (lf 6107389979)) (node (lf 98531217821735768159698950) (lf 1117005965339295822) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040943819) (lf 972854491232010252) (lf 16040943819) (lf 16040943819)) (node (lf 3424567) (lf 1062977062656868408) (lf 3424567) (lf 3424567))) (node (node (lf 417827) (lf 981870486714122268) (lf 417827) (lf 417827)) (node (lf 1974417) (lf 122610042732580) (lf 1974417) (lf 1974417)) (node (lf 7852679219) (lf 7969876226739257507860) (lf 7852679219) (lf 7852679219)) (lf 3539313))) (node (node (node (lf 2885787659) (lf 1116991674574110772) (lf 2885787659) (lf 2885787659)) (node (lf 133603213598867) (lf 7600896326860307644468) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 8707493781512778776584) (lf 138003542139091) (lf 138003542139091)) (node (lf 1121531563521933528) (lf 1044953867785797668) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14161207443) (lf 131954482479188) (lf 14161207443) (lf 14161207443)) (node (lf 4362559533) (lf 1116994970223018042) (lf 4362559533) (lf 4362559533)) (node (lf 15638241477) (lf 8560181037701221892104) (lf 15638241477) (lf 15638241477)) (node (lf 17249050873) (lf 945853783786061874) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 9150666003643397701648) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 48933166948361) (lf 9298276037806919712880) (lf 48933166948361) (lf 48933166948361)) (node (lf 16980484331) (lf 9002956940865608237068) (lf 16980484331) (lf 16980484331)) (node (lf 3293511) (lf 9002956971651933814852) (lf 3293511) (lf 3293511))) (node (node (lf 7046750217) (lf 9298275991627431346204) (lf 7046750217) (lf 7046750217)) (node (lf 51133264076883) (lf 1062972119015325738) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727329415253) (lf 8560262109091584475156) (lf 68727329415253) (lf 68727329415253)) (lf 136352529055779))))) (node (node (node (node (node (lf 548869) (lf 864780748316999696) (lf 548869) (lf 548869)) (node (lf 1333122666856742920) (lf 810742496564248620) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 64327672045651) (lf 1044957721042681906) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 8707908119275567382548) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11476770955) (lf 878304194132918326) (lf 11476770955) (lf 11476770955)) (node (lf 8929061901273685835922) (lf 9150422829054728552500) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956933029675210) (lf 7231790284410349322248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 1098999263142838308) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 1080981571400237142) (lf 1220629) (lf 1220629)) (node (lf 8389091381) (lf 105558754000960) (lf 8389091381) (lf 8389091381)) (node (lf 1892455) (lf 8560235080896750436360) (lf 1892455) (lf 1892455)) (node (lf 17248952513) (lf 1098976173398360114) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506840682645) (lf 6862963500321660567580) (lf 121506840682645) (lf 121506840682645)) (node (lf 12101532535098123534344) (lf 122604673597448) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 16980517101) (lf 8707854071681992327180) (lf 16980517101) (lf 16980517101)) (node (lf 3244363) (lf 8560280149878373056580) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 878304192388087836) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 8855274919476792344620) (lf 3020251173) (lf 3020251173)) (node (lf 102762974726248130400518164) (lf 990899676335603775) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9298276040563618513076) (lf 909820588183601188) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9887652997286160605188) (lf 1080966176089964602) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 64325255864341) (lf 8855364995867386429492) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832853149) (lf 1062924286098178056) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 1044926379994841126) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838921751) (lf 8855139796094808195088) (lf 5838921751) (lf 5838921751)) (node (lf 516155) (lf 1135012667535818816) (lf 516155) (lf 516155)) (node (lf 7584161895) (lf 8707529812508821061644) (lf 7584161895) (lf 7584161895)) (node (lf 3260685) (lf 972885277557686328) (lf 3260685) (lf 3260685))) (node (node (lf 1319067) (lf 8043591149838238384156) (lf 1319067) (lf 1319067)) (node (lf 1663117) (lf 1004411577950584844) (lf 1663117) (lf 1663117)) (node (lf 16175194319) (lf 1098959680723779604) (lf 16175194319) (lf 16175194319)) (node (lf 3490135) (lf 9003056051943247773766) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 810742495423397932) (lf 13221601413) (lf 13221601413)) (node (lf 1400975) (lf 1116987273641525292) (lf 1400975) (lf 1400975)) (node (lf 135804116164759) (lf 1062972121162809418) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577781975) (lf 111055640920100) (lf 16577781975) (lf 16577781975))) (node (node (lf 1187983) (lf 981890277923356707) (lf 1187983) (lf 1187983)) (node (lf 135801968418983) (lf 7600923349557583544374) (lf 135801968418983) (lf 135801968418983)) (node (lf 106994141370981130044981282) (lf 9002776794681489833992) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 9003074048749571244070) (lf 1056891) (lf 1056891))) (node (node (lf 14563942537) (lf 8855247882485865283600) (lf 14563942537) (lf 14563942537)) (node (lf 11953940565910847266882) (lf 136347495596104) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1925227) (lf 8707610877302113878028) (lf 1925227) (lf 1925227)) (node (lf 3260709) (lf 990907372917112888) (lf 3260709) (lf 3260709))) (node (node (lf 270353) (lf 9297996768450533867548) (lf 270353) (lf 270353)) (node (lf 1504245711217672206) (lf 1044957719029415956) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 16175194345) (lf 891794094777892884) (lf 16175194345) (lf 16175194345)) (node (lf 3178861) (lf 9003074076237361938520) (lf 3178861) (lf 3178861)))) (node (node (node (lf 7305658333200028598407) (lf 1135001675037114412) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 9150666019036560490540) (lf 1466419) (lf 1466419)) (node (lf 16644776150) (lf 1099008066416705644) (lf 16644776150) (lf 16644776150)) (node (lf 113643749955257345633878072) (lf 1044943972181000228) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1187977) (lf 138551552344136) (lf 1187977) (lf 1187977)) (node (lf 3959840811) (lf 7896071256936496496698) (lf 3959840811) (lf 3959840811)) (node (lf 7852597349) (lf 1062924286098341896) (lf 7852597349) (lf 7852597349)) (node (lf 1153058960071049438) (lf 8117513241818613563434) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 963883583311200390) (lf 1135024762163740756) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9224444023324234301610) (lf 7748515293456293724172) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 8117459212916736180292) (lf 3473729) (lf 3473729))) (node (node (lf 88255274414894044026257412) (lf 963856087936303132) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 63228026200147) (lf 122606687027238) (lf 63228026200147) (lf 63228026200147)) (node (lf 16846332147) (lf 7748524305053594992660) (lf 16846332147) (lf 16846332147)) (lf 3449251)))) (node (node (node (node (lf 77978150488493595035746308) (lf 927848735286345744) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884532266470469812234) (lf 9150395803058917769260) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 64327135158293) (lf 122608834625592) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187077582258228) (lf 801731996492808228) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 11476885643) (lf 981891933365026870) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864371) (lf 864790090139303988) (lf 64325255864371) (lf 64325255864371)) (node (lf 9224371956382669815962) (lf 9002677715489687502856) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255266875) (lf 8560054953404329705510) (lf 8255266875) (lf 8255266875))) (node (node (lf 10182981059645553156114) (lf 1117012567442522202) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 4362510381) (lf 1116998268757803072) (lf 4362510381) (lf 4362510381)) (node (lf 16040927463) (lf 9002983960264349253640) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 7969939293626715226162) (lf 3195139) (lf 3195139))) (node (node (lf 8117288054694580748428) (lf 774704903452196892) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 50033081278475) (lf 1004410478170505224) (lf 50033081278475) (lf 50033081278475)) (node (lf 139104127590573) (lf 9003074034455920082956) (lf 139104127590573) (lf 139104127590573)) (node (lf 3359055) (lf 9003056050843736145988) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 927848736091652124) (lf 2483101701) (lf 2483101701)) (node (lf 7315234859) (lf 7600923344060025405484) (lf 7315234859) (lf 7315234859)) (node (lf 65426915254295) (lf 1099000917779185732) (lf 65426915254295) (lf 65426915254295)) (node (lf 1135043461982748852) (lf 1044928579017981988) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10537279629) (lf 1135014320964337722) (lf 10537279629) (lf 10537279629)) (node (lf 64324987297813) (lf 981883680853753908) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827035) (lf 7748380183268449107976) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419804) (lf 7748515307749944885286) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1761431) (lf 6715389541134645952528) (lf 1761431) (lf 1761431)) (node (lf 17248559265) (lf 8855419045659984740416) (lf 17248559265) (lf 17248559265)) (node (lf 66528037642313) (lf 76969572335628) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490065) (lf 1098986069003108408) (lf 3490065) (lf 3490065))) (node (node (lf 1269911) (lf 6863008536317934354460) (lf 1269911) (lf 1269911)) (node (lf 15906463885) (lf 1099000914021089292) (lf 15906463885) (lf 15906463885)) (node (lf 16040911055) (lf 8560036929110215540756) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 8560262143176444936274) (lf 3375457) (lf 3375457)))) (node (node (node (lf 4764803079) (lf 878304193461829676) (lf 4764803079) (lf 4764803079)) (node (lf 16040386703) (lf 9298086849239174463532) (lf 16040386703) (lf 16040386703)) (node (lf 9076798002144061571222) (lf 1044957723190165586) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528440393833) (lf 127550328602660) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 13892706439) (lf 1080971125838446656) (lf 13892706439) (lf 13892706439)) (node (lf 135252212498582) (lf 8855301946572114755638) (lf 135252212498582) (lf 135252212498582)) (node (lf 1876163) (lf 7748434226463977652232) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 1044928579018096682) (lf 1007727) (lf 1007727))) (node (node (lf 118757323341960) (lf 9150404794865009737744) (lf 118757323341960) (lf 118757323341960)) (node (lf 11953940565910645915652) (lf 1080983764853276744) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7449960523) (lf 8117333081340843999244) (lf 7449960523) (lf 7449960523)) (node (lf 3162411) (lf 990910671452045368) (lf 3162411) (lf 3162411))) (node (node (lf 12953329821) (lf 7896071240443822080028) (lf 12953329821) (lf 12953329821)) (node (lf 16040714443) (lf 122606955348004) (lf 16040714443) (lf 16040714443)) (node (lf 17248952557) (lf 990873288056438804) (lf 17248952557) (lf 17248952557)) (lf 3342701))) (node (node (node (lf 4899086345) (lf 837768497676632116) (lf 4899086345) (lf 4899086345)) (node (lf 92487031319405306755432466) (lf 7084369478396991160372) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 67626072694859) (lf 6272523563778688778248) (lf 67626072694859) (lf 67626072694859)) (node (lf 141303956283625) (lf 1098989367538040868) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570256915) (lf 1117005970372755534) (lf 5570256915) (lf 5570256915)) (node (lf 138001260044443) (lf 9298023806540972556346) (lf 138001260044443) (lf 138001260044443)) (node (lf 7315693637) (lf 7969876220142187741192) (lf 7315693637) (lf 7315693637)) (node (lf 8658067521) (lf 9002983978956046925866) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698373275) (lf 1134986279256653840) (lf 14698373275) (lf 14698373275)) (node (lf 48933166964805) (lf 1135039055815114836) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727060930605) (lf 8707745985290935238668) (lf 68727060930605) (lf 68727060930605)) (node (lf 3178821) (lf 8117477227315245695044) (lf 3178821) (lf 3178821))) (node (node (lf 15503515783) (lf 1134992876326518812) (lf 15503515783) (lf 15503515783)) (node (lf 102158438002440724053245970) (lf 1004423674323501094) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 9002920916466635718676) (lf 16577880243) (lf 16577880243)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 1116999919636250640) (lf 1597573) (lf 1597573)) (node (lf 102815948431499) (lf 8855256905078282829868) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327403610181) (lf 122610311200824) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104933028083) (lf 972868784883023908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1155085) (lf 1135014320695902262) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 9150449850652492824628) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241869853) (lf 74770549080072) (lf 6241869853) (lf 6241869853)) (node (lf 16980599003) (lf 8117369124431514189862) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312403) (lf 1135039060579942512) (lf 10537312403) (lf 10537312403)) (node (lf 8389140525) (lf 8043708263219759530048) (lf 8389140525) (lf 8389140525)) (node (lf 16040911047) (lf 9003056017858387312648) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 8560262125584258891826) (lf 3260675) (lf 3260675))) (node (node (lf 990879889489035404) (lf 9150359765465805717532) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14698537163) (lf 1044957718224109576) (lf 14698537163) (lf 14698537163)) (node (lf 1957999) (lf 81367618846740) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 9002956972751445442630) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4630618117) (lf 981874339434151964) (lf 4630618117) (lf 4630618117)) (node (lf 59926403915789) (lf 8855301941074556616748) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104419557713690646) (lf 1004423676470984774) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 7986896983) (lf 891810587452260388) (lf 7986896983) (lf 7986896983))) (node (node (lf 11611119757) (lf 107215269199936) (lf 11611119757) (lf 11611119757)) (node (lf 134152566751380) (lf 9298122882434240004148) (lf 134152566751380) (lf 134152566751380)) (node (lf 193520221224992) (lf 8707610875103090622472) (lf 193520221224992) (lf 193520221224992)) (node (lf 141304224719069) (lf 8560235097389424853030) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 8855211853688846254096) (lf 14429642887) (lf 14429642887)) (node (lf 581699) (lf 9298239982621621616704) (lf 581699) (lf 581699)) (node (lf 136905372803303) (lf 945832893064970252) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293461) (lf 1044943972181000248) (lf 3293461) (lf 3293461))) (node (node (lf 1826967) (lf 9150404801462079504412) (lf 1826967) (lf 1826967)) (node (lf 1941725) (lf 1004400583371014164) (lf 1941725) (lf 1941725)) (node (lf 13577380161132323242088) (lf 8707628896098669903892) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3490145) (lf 9003002015344788996178) (lf 3490145) (lf 3490145)))) (node (node (node (lf 10134560903) (lf 107213927022636) (lf 10134560903) (lf 10134560903)) (node (lf 1974445) (lf 1116987273641623596) (lf 1974445) (lf 1974445)) (node (lf 5973401685) (lf 1044957723592818776) (lf 5973401685) (lf 5973401685)) (node (lf 66528306077753) (lf 945863679390810148) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1224988445433233416) (lf 1135012670153392192) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 4362543159) (lf 1135007169977581622) (lf 4362543159) (lf 4362543159)) (node (lf 1892547) (lf 9002812823478508863496) (lf 1892547) (lf 1892547)) (node (lf 2105591) (lf 8117450191423830261802) (lf 2105591) (lf 2105591))) (node (node (lf 6107144219) (lf 9297996761853464100880) (lf 6107144219) (lf 6107144219)) (node (lf 56630151028807) (lf 1135039055815114824) (lf 56630151028807) (lf 56630151028807)) (node (lf 16846266603) (lf 882782497342423052) (lf 16846266603) (lf 16846266603)) (node (lf 3162419) (lf 1044956066809086008) (lf 3162419) (lf 3162419))) (node (node (lf 303139) (lf 9298023790048298139676) (lf 303139) (lf 303139)) (node (lf 8781650092016033906830) (lf 122608834625572) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2105585) (lf 7305793440084505690132) (lf 2105585) (lf 2105585)) (lf 3457393))) (node (node (node (lf 79174032212100) (lf 98966985834548) (lf 79174032212100) (lf 79174032212100)) (node (lf 102816485367955) (lf 9150404814656219037748) (lf 102816485367955) (lf 102816485367955)) (node (lf 12765696388745191374874) (lf 7453115184498247565320) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9445854497302812360920) (lf 1062964968028782628) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12013707411) (lf 117660831105108) (lf 12013707411) (lf 12013707411)) (node (lf 137451504222362) (lf 1135009369000837178) (lf 137451504222362) (lf 137451504222362)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549)) (node (lf 1056881) (lf 882803388063350834) (lf 1056881) (lf 1056881))) (node (node (lf 51129237020685) (lf 1116971880478834704) (lf 51129237020685) (lf 51129237020685)) (node (lf 48933166964745) (lf 9298276023513268551766) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788193594314358828) (lf 8707754992490189996044) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3342661) (lf 8117513256112264724548) (lf 3342661) (lf 3342661))) (node (node (lf 7046750245) (lf 9298140883638609985564) (lf 7046750245) (lf 7046750245)) (node (lf 1089988771729391762) (lf 122606955462698) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 8707809040083765051412) (lf 2007157) (lf 2007157)) (lf 3506559)))) (node (node (node (node (lf 1597575) (lf 878300893853155356) (lf 1597575) (lf 1597575)) (node (lf 15772115115) (lf 837764093523214380) (lf 15772115115) (lf 15772115115)) (node (lf 51132995510293) (lf 1004411581708681284) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104933028021) (lf 1098969576328445988) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9887580933094851559428) (lf 927848738104918074) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3825639445) (lf 981883680853655604) (lf 3825639445) (lf 3825639445)) (node (lf 6241820701) (lf 945830694041714696) (lf 6241820701) (lf 6241820701)) (node (lf 16846250203) (lf 909818389160460326) (lf 16846250203) (lf 16846250203))) (node (node (lf 12147925125) (lf 6862891436130552741904) (lf 12147925125) (lf 12147925125)) (node (lf 8389042205) (lf 963875879145603136) (lf 8389042205) (lf 8389042205)) (node (lf 15503777959) (lf 7231790286609372577804) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 9003074055346641010738) (lf 3326211) (lf 3326211))) (node (node (lf 221207) (lf 810733699665920028) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 122604942032908) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960527) (lf 972858889278357524) (lf 7449960527) (lf 7449960527)) (node (lf 3391829) (lf 9002983994349209714758) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 1116999920441557020) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125901) (lf 94563637723180) (lf 130303739125901) (lf 130303739125901)) (node (lf 135804250415303) (lf 1004418179181199434) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130775) (lf 1044932977064558628) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140973575) (lf 105564055699520) (lf 1140973575) (lf 1140973575)) (node (lf 31339772796967) (lf 9298239976024551850036) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 7305676339897124077576) (lf 876645) (lf 876645)) (node (lf 1153060609606975708) (lf 9002983976757023670310) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14563860617) (lf 6862999522521609830416) (lf 14563860617) (lf 14563860617)) (node (lf 1630403) (lf 1135020364117164104) (lf 1630403) (lf 1630403)) (node (lf 131957033582820) (lf 1062926485121433612) (lf 131957033582820) (lf 131957033582820)) (node (lf 3490079) (lf 990902974870536248) (lf 3490079) (lf 3490079))) (node (node (lf 2214830097) (lf 7896044218846057807900) (lf 2214830097) (lf 2214830097)) (node (lf 1062970471896088716) (lf 1004413777510744084) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1657395039200706664) (lf 7748434233061047418900) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3228003) (lf 8707854113463434182744) (lf 3228003) (lf 3228003)))) (node (node (node (lf 13355835527) (lf 1080958479508570156) (lf 13355835527) (lf 13355835527)) (node (lf 12953428113) (lf 9298122878036193493036) (lf 12953428113) (lf 12953428113)) (node (lf 5973385289) (lf 1062972122370768988) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445950943288) (lf 1062957271447273508) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1187983) (lf 117660831105096) (lf 1187983) (lf 1187983)) (node (lf 66524816023605) (lf 1116992771199762486) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990851) (lf 945830694041878536) (lf 1990851) (lf 1990851)) (node (lf 2056431) (lf 8560181056392919564330) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 7896071233846752313360) (lf 10537361555) (lf 10537361555)) (node (lf 127008023109831) (lf 9298140911126400680014) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040943787) (lf 990868890009927692) (lf 16040943787) (lf 16040943787)) (node (lf 3178813) (lf 1099005860212703288) (lf 3178813) (lf 3178813))) (node (node (lf 1368227) (lf 1080949679992668188) (lf 1368227) (lf 1368227)) (node (lf 16107815056) (lf 122610311200804) (lf 16107815056) (lf 16107815056)) (node (lf 7986896947) (lf 8117450179329202356244) (lf 7986896947) (lf 7986896947)) (lf 3277173))) (node (node (node (lf 5033271307) (lf 1116999922052169780) (lf 5033271307) (lf 5033271307)) (node (lf 6863008549520194945170) (lf 837768492375031860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439131) (lf 9002641686692668473352) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315186392) (lf 1062968266563715108) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12013756563) (lf 136347495596067) (lf 12013756563) (lf 12013756563)) (node (lf 4362559517) (lf 1135009369000935482) (lf 4362559517) (lf 4362559517)) (node (lf 16443613413) (lf 8707754990291166740488) (lf 16443613413) (lf 16443613413)) (node (lf 17249050865) (lf 972875381952938034) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 9298239956233342550032) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729259970569) (lf 122605479125012) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639725) (lf 8117540246923703418892) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424585) (lf 8117540277710028996676) (lf 3424585) (lf 3424585))) (node (node (lf 3825508361) (lf 6715425585324827770924) (lf 3825508361) (lf 3825508361)) (node (lf 48933972369477) (lf 122607492333618) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329415221) (lf 8707836061681529323540) (lf 68727329415221) (lf 68727329415221)) (lf 138551552344099))))))
set_option maxRecDepth 524288 in
private def p32319 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c343c1903b872a11a41fc474f868a401c291874f0a0940e626784cd0816410238cc7191ea6140479383351c96075c3098079004200648038f5509c6133c2648c1506ae40bc3b7870d0f061ef43a78d5d0112021c79e8ecd0aa6131c1ca83930a1611a41e08ea30a123ccc1b684d1099e133426481f107f240823a7c4e3200e3d5430985011e4e0d5c81787750e3a1d24725905320723cf4821876f0e1a1d3c72581d700f208a42a9820ca073075c60a8093012202347668229204640a46e647198e32392a817c335069600dc6ae8085205d1c662b48613200e148c28290330e3140b63e387ed0f791c668038613206a3d542ffcf3d0112357401a87190e9e1c343a185fe8e33184c79e80931d9a153481a81d700f20832309d0071eaa40b426884cf1c96416c82c8f270086009c83190391b9a00e42808f5303ae138c81d8ecd0a9a08ac0f387430e8e1c3438c874f0fbe0834309808120c23d3a831c5db0bba3d140818efe8c271a9c2108612a0c30ea479e50399c9640b460a81f71d46092c81c505f83ae00d411b81e6a0bb152c2b8505b89a2133c15782991b9a3bfc02080f7004d4166725803d066a075c8038f5520b200fc0208d5d1b9a409c3ba871d0e92408c1149042a0b3392c01e902d200e3d5427184d1099e009c82c87750e3a1d24821803d03ae0aac11381e6a0b30cd4813834f1b9a102c07c8f44a0af15341188570a0ab072c0a650538a02392c01e8f26a08f411c7515051817205fc0c281baa09f0d2c826c57520971dc4824c7e30f91411e0fb8e4aa05b392c02c81f71d45401e27185031c963c9c19a803d205a401c3a4871d0eea0d2a803d0071c96140c793803d03ae138c60a904703ce07dc1018ea319c2016412590390552373281ed03d0e9d40e626884cf008240e2823ce4b09fe08d47a9502d9c96140c793833509fe3d4c27184cf09920dc41bf8f3319c2016c1b483c1079a3cf481690439d9a40ee0fb903aa05b152c040822b2059401e72585031e4e00f419a84e3200e0d5c1a550079c9613fc7a9903500f2075c3b7870d0e9e07dc7518245200e3b3281cc027028203ca81bc7190fbe184a2ffc1d709c60aac0f344458c9604e4166435786ae3cf404980891d9a357422282291c9511161ab8f3d20721dc438a8725011235748218079206e02821abd043066a138c264807900460064222876f0ee21dd438687150e3a1e0c3de87c90e92411c7a884f909f6392c7a98f5503ae40d42a5857503ce0e4c2ff83c1098e0da41ab8f32a08f0064009837f19c241160738076a087305401b803b006235746e68ce1205702148154445866a138c2648079004600642228f5509fe13ec7a98f511c96152c1b890351e660da41e0902d87261e0c38687c70a6615c2222c33509c60d3c266802300423054813841d081637347a78f4507f205b42228f3306e6410c81644458046133401083f902da11a41fb833509c6132403c8019002630541b484450782032c0dd8391030e1e0c090870d02820a243a18ce106fe3d4427c8e4b1ea6075c81a81e6a08711a419a807906e20dcc7a88ce1206213e40698e4b1ea640d42a580a120320e5281cc33509c6133401180210112357401b834f20723ccc1b88f5109f63d5420e840b1e9e41067a2847b07f140e62648023003240e281fc783207b1fb43b7503b848a3a8a81cc3cd06d140de0698019002601bc03b8ce0a06b08ac11b8ecd010e3572819c5011ea6152c19c8e4b0a063d5427184cd00f2008c01083b51aba08dc1d88f4f0d4e40543e3870d0f060e54234846b07f23d12818c019002601da817c335204e373460a834b006e00c4816cd5d19c240ae0419029828204ec0dd502789e600ec211834ea04b17cc3508284a04713d415781e6a043192c09c844ea03f044c80ec7470e6b1f4439a501b814a40663c187ed0e45405e334866f0dcd15de04380b88ae719b433a86e6897f15dc25f8572a02b152c2ba40f381ea03cc0dd501389fa14047445003896616cc1eb46c5845e38b2361c6c30daa1b127f0c1e305623f82003c0070002400a808c12d0291001611780048efb1eb43be4ff79fee1d3a807c7ed0f051de63868778a01b1fb43a7500b85120482804c02102411e163888784800b001400090078a9a0832802c12f03751e6e38c879a8ef71aa42ba47598e321d62388c7110ef5400e2a583928f331e1c3f18798a0030e4c7ffc78b0ea53fc6018802f005600a47f88d311ffb0cf41a84ffb8aea3fe63c18ff78fda1f1a7fac5d50a7d3fce07b81208f171c743c54ff19a6213f469e47518fc61d427f7c0f902413fb606e8feb8f6a1cb63ec872c826704cc09b8026826b04d409880269fd304ac09480269fcf1a5c0b2848a8c5f01940f846298c5e13343144ad185ba0b841698ad0944b3f9c18782fb144a124c5114fe79fce3fa4181849314693fa62498ae89fcf28c47f2c30315c925c64bb845b12e13f8e7f183fd08223c927f1cf27080a3d127f0c0f70bd60a0a7efc1a9035e064a7eec1cb025a05427edc1ab0362064a7eccf5b055639327ebc41d080a3d3267cc37106fe0dec67c4fd59faa0a84145829d1c813f567ea8295055638ca7eace5305223c1a7e9c05d00c206ea7e8c04502413f3e1ff84111be531a67e78c69005600bc68d4c699f9e320401a8c689f9f00b4019803918d5) (ReplayFast.packedGroup 6 0x1f9c3bf47c58fe21fba3d5c7f10f551e7e3f8879e8f831fd43e047a98fea1ea23c7c7f50f1d1f0e3e887de8ec31f443b047878fc61e1a392c7e30e491ef63f687bc8e171fb438547978fda1e5a369c7f70da51f063f986d2898f1f0426347bf8f7e131a3dec7bd098d1d063e284c68e7f1f0c26341a58e7e069239ec73d03491c7e3a081a4801f1c7c007471b8e36003a38bc717001d1c4e389800e8e1f1c3c007470b8e16003a88cc3cd073d1c560eb84ed0e290e4619c8390872b0ce41ca43f186760fc27e7c4191f9d3abe0e48eae86a30cf41a850bb83be42ea844c4b121114276057909ca1870d0c8615117838e41b2816c6fb2059420e2a99082a0e7033483950638bea418a813c335204d417e278905ea04b078c81245ff866e17fa88ac4fd1ff93f9e2548fe687af12cc1eb4487895e121a1cfc341073d0fce1a183f283e3077c0f8422383c2088a13fc1e304fd0a0e0f1828287f70d0c1fd43f586860fd21b5c33f06d5114e258845288a312c4228444f8962113a143c1e3050d0a060f18280850b078c1424369867e0da21b2c33f06c90d9e19f836687f30d0c1fc444b8962112a226c4b10899123e257848e891712bc2454489895e1222246c4af09190db619f836ca1730d0c85c509783c2425a810c4b120411c760f1871ca22700ec1a651118226443e83d834c8e9b1f9c3a650d1825e43440a547a78f721e9a3aec7e70eb91f863f08610a21b0844178510b82c60632884c611219f0d343f0c7750fc136ae6d590cea20f147428a8678a20b15e42c184e0849f1b9c12781ba86db019428f836ca207078c34c8693050d440606680c9004d0d3619a834ca1ff190487ec12d05993abe37d84b89b5b36b4200841b082e376a6d6cdad081e102c6ee4dad9be2108c7ba43f786860fda6d5cdab1b5a108c7574dab881e102c6d550fb881e3dda87cc423081e3de287bc16d018606ea0cdc6f321e60f8c3d487ab0fea1fc43d787a320e2066c21a50f589f21502879c15d0d2243c61f18476a1df07440a450438d320bca0bec09d208605f2876d0ab1cae36642048e5a86a3010c1a850eb8962119a874c5150a81439e2d285a309c1439609682c8a1c71bcc838865d21c31ecc3f2c7e70fc9437e0e1849f09712cae5918b2b07c62cba86ec5150a79436e6f28f8508063df286cce051f1610347db50d78dae1b7435d50d5866a00ec088907b06990fde2fa83f6a16342c44ea89c505fa265a869c161015206322c4c6ff0b121af2868c4b10c5e42ec3238450a19f36c475c840d1d6543365e58c53081a30ba1fbc10307ed11d60ab83e308e942c68588a3905fe28a2865c1a7035e05223aac7630ea943260d681b70291431e85990c5839606bc0c850c381f20fe2860d0b7217542fe1438027043a42f60b582f6a17701640f850b9895e12c41f950b78a3a146437350b584220bca136c1dd04d942ce0e58148a1630c2418a8aec95fb27b457e82ff164942be1a180f907ed42b634c82f4a15742ac6ce84051b4142ae20f840d1ce51e0e37f8782a1531c0419850a786860fda852c1d102a1428e09682cea1430cfc2898368a13f074c198509d839a12ac84c509b8d320bda84cc1630325425e2b28093044542568469090a12716c42d684e086930cd41a4509183b601f41074f9b9f363e041bc8f64a07b08c481e4f9b86fe0dcc7cd508f879e0e7a846d00d0e45422e36e86d50cfd4226097844ea0030ce42a990012105421e01b9080a10b069c0d7814aa107076c040820ea10313bc1a7503d89de153419a81db00fa00dc107903d069d1dd63d68774a0ff069c0d78150a03b407408847378f5a1cda83ec5d30b8e1b9a83dc7770e731d8c39c50799a0a344c2058cf0a0ef134c26a86a28c5f147c317507589f2145482950738dbe07bc128507188c212e2837c7010d8141b637b84ba8ef713b43bd506b89e215340ed807d20be0834834d00d0e85419e82986fd0dcd4196040820c8eaf1fb43ab4f919f2207fc0fc8e129f233a740fa8e4282a7054c27a84f11f21054e72f84ed1cc1053e0a781a902a5418e08183fa85830ca4160502d864a40b2830c031069504ce2588133004e057c0dd505b897605f43d8873b8fe21cea82cc12f02a1414e34a869309c118be0ef862ea087068406c503b8d2e12a4360503982ae11e281ac1c9205a12ec819c7690f6f1ee43db502f86520b5c816c1c90659401e02280f3004d1f2609681d302a11e0e2d186e68e9f12bc35086e68e3b17d40818282832f1794270863d0c5506560ca81a7032d1c66263902d0ae917fe286805306b5138e071807686af138c1ab8f511c9613e47a984fb1eaa13f4793803d0bfe075c38ac2ab046a079a2ffc7490e3a1dd43a287150f920d5c7a884fd1e4e0cd4725803d09f63d5427c8f5309c61aa411a834f0aea17fc2a58f3c8e1b392c1558f5486af0d5c67082031c951a0634c86e68cfb1a0436b867c8c2741243a245ff884610742058dcd1e9e3d1407c9038898b1a9c2ba4357a00e3d5430983571e4e14047258f53206a17fc309835720663c9a1abd0071eaa1c642ed8f45098a130c30980790042138c26784cd205e3d3c20e8357068e1dbc38687830e9e3574044903b1e7940be81783a31e7941063bc876ea05f184c8038f550e32176c7a284c5098601e401084e3099e13341ab902f0ede)) (q (ReplayFast.packedGroup 6 0xb5c54751df89fa0d428eec5e92185476e8ed8a8b060229ea8edc30706262b8a8c1c5f32305476629785b88793071c06083c90979475e05781cd0325122e0b786a10915030e06180c5004d01d60b0815f00ea01cc01351d58b261b028e9c6ed092a12ea560c1c7158147460e384bc858718e409382c2a39f1d2c3a051cd826a009c13982cca39716742dd5007810e078480351c982f205ec6915129a252299424b8998a2531254250899296ef14c48944b7396e62ddc22d8b51092a2d625bbc9db09422d325b9c46308b22dcc24a8b76a38f04e422951c58c66198207ec10101fa06ea8e1c533070d47060c9909902c2088a8dfc163037546f60b182f6a3770a248d38fd4a3731a448ab5169894a45a28dbc163215946d6168894e8a8b17ac31545438a8613242a251b39fd603628d8c163141d46be10882f6a35b00fc05c51aba35605a413f51ab8e3a46ac1405171838645c28d5c5f30915409636e902505990f261e487918f221ed28d4c2c90c8a0a128d3c0f704fd469609c8450a34704bc22851a186860d04244519f82c606428cec39d02da12328cdc06901b546660228576a32f011405c519582ae11da104c74d0411464e0f48208a3231cac3bb471b8e361d4a8c3c04121b6009a8bac51b06d5451e34b9146a2e704b40a651418996136c315513f8f4a1eca898c4fb0c55423e0e58192a0e31eac3d8472f8e5e40b2560c0c101b12af68b2834c957304bc2294a9783d609ec0134a0f8422426a38bc7590e2d26ae0af8161004d21f643e89ab039a02bc55c8a9704aa283c8c39172935721f44d58ab9152e095418a8a0e9573096443e4ab38bd242ba551c53300de16e484780dc950f06ec16282508e7b1cb439e4a778a6601bc890494982c6426a43ec87d1292071c551825b152e1bec8a0872d0f6a44fa43ec87d14ee41c456082652262073c3808a87077640ec5594a878922064c0b28ab294ef283c55e82651292445c3da87d10f5e1ea40e3913114ee15a42b78ac10e0212ac81d86c10d862ae434186930d322a1c0ae84790716464404b9174a3230efc554c5030c5529de2dc8533154521f655e887d1582094c54b86f71292071c89880b70b2612ac36181951fbe090c122821114ee0cb43f787690ec62acc0b291690d2e2aa253bc2d714ee045c16782c90bca0a128c7c6d70dba1b028c6c57522ef1cac3e7487d957a1bdc89880b704a62a5c43e8301150e21fe0e5909890fb094c54b9131016e21fc43e8491076e1fbc16b830114ee2a1c0e5812d02c64434108818d01ee45dc17b91010dc206ea8c5c6990d8146262c386c0a30f12ac18b8ac0a30b190c37351838bde1b9a8c0c1cf213145fe88c83bea2fb1da43db84bca2f71e2c39f5179806e02928b9d09905fa2a1a8b7c107029944de1a987b30efe0e1a898c9ab129206fc8b98ac1226e175c2e89141154645bc39687b5226212da89bd173158221fc43e8abd0dee44dc54b82650b260bfc5438211213606bc0d8816f02ce05ac55c84970fde0b5c53b9177004e07ac16786e304a145de05a8242a26f2af44a49137037e094c507809d22eb3fb40378aa2a2e70c6454b82530642283a8b8c4a10dda12ea8b7c491092e1b0434b8ab8a2db140c7fe5005896240123c0c7810f6945ae08d8117004d2ace55c8493156545a634b8165228d44ce89985baa2cf15a41df51658e961dda8b1cfeb097945860da8148a2bf08542b3515d8d42123a8adc639024e10da554c48d15520e2c89ec59d22794566037906aa2af057423c515582ca12328a9c59d0791454603780daa29f147c1b5514d82ae126c8a5c68508f14526060859d01b6080c2de5147872e12328a2c4f1046e417c3098574a2870e5c365c16f0d4212322dfc6e308a116e62df86cb0b714506551806f01b603041ec8aa88e5f1cbc3b4513fa26212f289ec0c1079144ee27d8540a2731f442de5137893e2aca89ac59d06aa0f2a3eec76b0fb944ce89284bca263117c559512f86aa0e1a896d0db00ed44ae0ab868521e144a62ce85bca24f12ec892c7b70fb5448e28a90baa243036c84785bca23f1a1423b511d836a054288dd11722133fac06d50f78eea1cfa3aac7550e81438e3e087aea1b7015402b81baa1a313e429e50c1820e05227f6cfed222d42fe0d286d2a11f1cc43ee508189e6442283ac4f921b941c624e8ab2a0d7030406d5065820617d414250618022006c090505b83c642fa0bec1bf02f941460229050a09f0d048475035866a413a817c1df21a1066e319819aa0471184871500183be43023fbc1c320b51fd60ef91008fe736b486d47f18de641c2262c4ed09891fbe19290348fdb12bc87b47838d2a1e0a3f3c08120011f8e0ef90748fbf0cd484047d9846e41aa3ebc33520c11ee62a990648f5b00e481147938df640ba3b6c03f09c50cb6192832c8417076c105420f83b6083a106c1db04190d6e19b835a85870ca4161439386720e4a0f3c1d703cd09be0ee826e86970cd41a54347866a0d1a1a7c335069d0fbe19d83ee86b30cdc1ac435d866e0d7238fc76d0e3d1dae3b6876a8e631db439841a58f7206923b1c7b90f251cbe3dc872e801f1d8c007474b8ec61d2a395c7630e551c863b187208e371eb438d47298f5a1ca23cec7ad0f391f463ec87d68f231f643c847818fb21e023d0c7e70f411e963f387a48eff) (ReplayFast.packedGroup 6 0x8046064c5da502308c62e84e9006e104424f80a518961cac3bb834b06fe406e0a28b92989f300c03f9281189e11ac61184e9006e0d3c3bb872b18ba31960bd80a498bb08cc5ed4c578ab61652627c4af012e06b40d9817b032627a2623d1250b75300e9408c3f188630842748037080a0d3c3b78797189e311c27f8c5d248a300c2f582b10c5a05ec62b4c5d98864a0461f8405188e310c04b81ad0366125424b8c57032627ba62bc097035a06cc2c9819317b208cc4c74c4f812e459a622c20317b5301e9408097035a06cc2578bc5177e063c5e0846b180e27a42028bbb1857478c8644c0782f62f125f8c4eb006a079a5f0c5eb01ee0ac41424bc7806a1ddc3958201182201fc052817b182d2eb627b924a8a1b014c28683588e271c4c3c392588e4f4384332409f97c22fc4615809f18ba2eb462784052532311439384ef0a9600f43ef877120921ab411a8574975b027c62e872717e230ac25884af0686418c603927d178e00ec20f80eb0fbe1ddc39c81790219027e3939299188a2fc4615854b013e12bc1dc8bad00fe00dc62b84ad02e631949458bc724fa313c1f1823920360e52632c4af18ae12b40b98bf118560ee45d680372532311403f87270fbe318e3bb872b0472029262bc3b9175a1a945f88c2b006e4a64622807f0e4e13bc2a58569013e1b8436d86bd04724a042ba8c4f0f8e1f348078775072a0f8c3ef4bf1876230646278bf118ca1c9c2b49299188a1b8436d84af18ba1aec203846b18731a9c5b54c19896212bc1fa90b9002a13347fe4bf18a060d448648b978a062b6e0248ffc8e6b12c425992768e4f1c9c5d683bb18c51c9e6319299188a06dc25886e5095e12cc39383b718ba0ecc6159281189e11ac39a8405178e315c0a28c19172e44e41b98c3906da2fc41678fe115b60afc6035139895e2d0a62bc4af013e315c22c8b428e6b025c0d681b3095e041c0bb818f08d610244f4472798c61c9c1db8c5c8e4f319494c8c4500fe318c94f913925222f1c0bb80a50e4e1cd494e529f806e0ecc615529187664a4494c8c4508d63194615841d013e1b6c25886e5095e2d0c22c8c570cf2119a94ec03302ee10841568114898b08c4262411182221dda94cd299074e2eb294dc4af13de125c5b5529981260e94631809717c208dc12183a318c6025c37086db035a06cc62e86c103261ab40bd8998812712bc25980930aca0e7a94bc5eb05090cee01980ed0676103483d9086a52b1a942565293803202e2948d27d189d4a3625884af24f5279e37086db0d8123d62c383de813f027c47a8c5d0dc21b6c5ba8b6713ce27c61dd86c093cf12c462e8493095e127c4f881ad0366064a47ac3b11856027c9458bc724fa313c1ff8c57183205145cb81ff17c1027e47a809f18560ec447ac4af09622d8437086db035a06cc62e8b75092e2d9c4f388f5188a11ac62790b924fa17a40c783bb0d7523d662e84b1095e2d8424b89e7035a06cc1d38192813f027c1d18c44813f124425784b116c212cc5ad88f5071e4a345b1859d076e0ee46318bad210e00dc3bb872b25121bdc04f928f83864a1c25d528d8b6a0edc1dc8c63175a00dc11c926e96eb12c42578495093a2d825b3c4b1095e2d9c2498b74a0f741ec086528b884610346329281189d1d9e3b3832ca5131bdc88b9287a24a16f2942c7250e2544e61198be08ecf44e43b35283a4fa2ea293cd279175949f625884af24f94a062f490b8a4ff1dd41a5527d81f20fd293cd279174549ee1a19062a4f308045cf527780b60d9a93ac9ef24e712544f452718d4205bc17b526f8a9648b6277922ca29f01948a747f1893a180c3f890e10cc149b6381867e8d031bfc340522780fe489a3d6c2370f5949ae1148cc4a4d3130c1f852618466498280fd01f20bd499e39c810ca4cb1a5c243526389aa07c2930c2a902ea407c0f3525f80fe028292ec165091d496e0e5818ca4b301fc92a52578a120de40278358a4ab152c1c950918a9a08c484852538d321af2088c7390221407680e905ea4a304bc226524f8dba1b5c926c6230d79471e32591c6a0d301f4114820f20d2492e01e81e69ff701fc2a58ffb0725491e01a802f18e509be078829104de491c0f3454585621512924c03d09ee0d3a923c7570e85491607885e307e1490e35c84ff0c594906075810aa45348a40f3523f8a9a15d291ec7490e6e042a91dc30114051fae3b587ea8f971f0c3e552398dea19843f5876b065948de18c8a2aa46b132c919c4db0c4948c62a68570a45f13542668540a45b0d3c8258570a45710341a752298e921dd41a744c58a9a1312913c46b072948963098570a44701fc1c952218f0a0e4a90fc0111ff948762f490a6a4371ab490552198ce6054290bc6730a7548563be873ea42703dc143521185ae2b7a907c4ff0d721892906c4db0c4d1c4603e80a08c23139c14d86108e1f1c4438746118bba1842905c4f103ce184c80a520980b60daa040c0810aa60e52903c07f0149481617f831915fd480e2e685428c23195420d8610a40317a431251ff861a2b928fec1030bea0a1a8fdc049222947e68f980a0a3ef0bfc5445177a2ee02928fac07d014947ce3928744a3e3062c7e851ef933a266c18089aca3db0de4284804f06b547ae21c90aea3d310e48f3c51306d547962f180f107dd478e2818350a3c3))) (q (q (ReplayFast.packedGroup 6 0x49f45f5842d040207dc236809f0db612c437284b3028a19dc60e88ff182a304c5f3840106da2d942158c0e88db080c38a8b9a885b194c006800f0f4e49f404f8bdb17ca2dfc2168b8707621e9c5e38bd4885b2f945c086db09621b9425784b300d2039c0a28bdd0cee10044b88b6516d22d740e380c1085a11c42364653801a003c5b88b8504de1e9c5cc807f0a96027c2728c030d4a15d43e6877517d62fcc3294c03801a003c5b88b8504de027c2728b990f4e01fc2a58beb17e612bc2568173014a1cac3bb865387622f545e38653170e05145ee4beb895e1d243a2872917d52fce04f826f0f4e152c5cc820320be080414483b1181a2e3404f84e50db61b940a28c150cfe0dec31486a520691e9e04f87a717b12fbe1bf87d697db1ddc3b8872b17d741240528575179305cc94a4bc7813e2e14006800f16e209bc2a5807f17321394257837f0fae40d43bb86a50e5602945e1c17309592e6601a803707622f52137c26f1732027c1018be284df09bc04f81b70db606b4372875700b20514198867f18b2306c1678ad10cb621f23abc041208909be144927d18a2027c60d8bc305622f8c60484eb006a2fc407885e304de1d0c173875717fa09b415f824517e52f0e37086db095e1af45c8c11d09592e165b8823904662f8a4bbc9ed013a25da5bfc65717a52dc61db800c96b7156c11149e5857e2fa23d3c20118211cf628585090da72f341b68bd68ca70dec1a5464f83921bec19690331d5d0fb68c8834a801f00345df83ed001d11b639e80da87db0ec45dd8037013e13a41b8834b076e2f2403f8771209212bc2368173095a1a941f6446d876e2f245dd8037013e13a41b88c630695003e006800f001a2efc5de809f012e06b40d984af09d200dc028834b076e2f2423686a50c1b0634256446d8ee2412427483ed84724052028c4b109660dfc1b3805b1709003e1d88bba801b025c04f84b1035a06cc25983ed001e2f145df818f001a2d6c0288bbd06da1cd45d981fd170901465e58bc51776025c0d681b3031e11540288bcb178a2eec20e8371227101465b8841d09ce00dc1a787730f861dbc3bc833916fe12c4257846b08da2f041a19063176e07742ee860d0c9e194c3de854f071a1b4c3d389e5086210d41b8805106b1279625884b3092e27925b8c4b10966142c2848bb306da2ef2306c5dd0c192d6e5e58bc51776107404f86db0dca12bc5e186770caa2d6c5b4400d9796003404f4b6198062d6e24b89ec8f17125c4f0400d89ce30645e085db080e1e2c5de850900191e2e25884b306ca141c006c00d0766152c5e44789802a3ff2007c3ed001e1e243c58b6117de49f436d86e5095e19dc5ad8b7108d60ff45b44b718dc21b6c2578c5308262da424a8b7107661aea5adc4af18b6312c2038b5a96c3003c1f687890f1649f45f784b1095e2e4462d8c5307fa2d825c8c09f0dc21b6c25786551896101c23583b30d7630e462c48ff980a2f1c62d478b813e312447f878b0cae304247fc6db0dca2fbc33b478b989249f461f8407013e1e2c5f78c408f172d1c1c0837517221cd46184789801e0fb404f88ff24fa1e2419a84e9006e1e2c5f68c3f189210142ed834f0ede2fac3de81d717b12fae25884b30a1614245f5836d18612fb604f84e924fa313c6228bec989f00dc2029227207e0d3a5f6d27d20351e2e47f809f24fa1e2c61f855317f6406c93e81fd048a2fb23c5c09f0f16313c5c8820317b1313e0a288fe8f170fb447f809f0f162f94101814517351e2e26183ed001e23fc3c48405006e027c274834f0ee61f0c3c58145189e1836355860c989f195c1018b8c988703040e38c37a2c6036a3c5c8ff028a0fb40078789080a027c23584af170e0dfc5a14789813e30846178c370cae3032006c46b0672489c3c4878b0f361cfc00683f0986f30bc93e8c23080e11ac36d86e50cf2300a47fc00f07da027c36d86e50cee23fc6108c2f184a19542098c0308d6301e93e8c22980712bc5b448ff8dca0fb436d8677001e027c60188ff180b195c32a8c149807027c62d86e50db619dc47f8bc78cb630725b0c46b08b62d8247fc8ff1892316c208927d095e314c5adc46b16d123fe37086db095e10745b484950d7e2dc23a0c0f70509003e1f6800e809b039c1ef400f801e00d45ef400f98c249f462685db013e2f1c2738c4300fe0ce436d84b10dca12bc5ad8c5f0a962fbc33b8c55080219545b28b6911fe0fac2158741009a003a5f7c6db0dca19e48754b5b96b60ecc6144b5b98ba49f462685db178e139c621807f067212bc205834f0ede1ddc395874b0f7a2d6c5ef8bef0466294a5f7c4af044a164c0528bf1063e2daa5add27d189a0ce425884b325160e345ad4bc7896212cc285850917de0db461b43ed813e4a046038b97189e313461483ed07fe31540a28bc7172901360268c36978f080c5ef43ed812e027c6038b971806313c61483bf006e13a49408c4d00fe06b40d984af069e1dbc3cb83ed248a30141588aaf17be064c5e3831b13d10fb662e84ff013e13a49408c4d067212c4259928b11ee2d6c479838d252203c41f68c050f7a17ac15885070c5a15f42705291813e12c4385804d186e0dc45a0528b87d61c2c0268c370856013c62a81451729013602684b109660d9a62ec1d717bd313e601807f189e31742028bd522cf) (ReplayFast.packedGroup 6 0x68c1e54cef9f3633ba93dc37f06f2395293cc03d069d49a637b85b70979498635686a91eb549360b7816707f1492e09c82ce9f3b3e0c1b88f9ca48f3bd476d83711dc149166c58d6f06e235da91ecd8b18fa0de46bb4fa59a2a3e341b98fa4a45704748cb52298dbe1b649265227855e108c5e242d5929a0b544a0521f80c207c28f2c05708a51c9e3798726a3c317dc2824cf98c6a1fc2677cd0d19f233ba680cd011a2e0dc467b444180c611041b551c59bc2300c70451a580224a4a8b1ce4322c6325a8b3d04b0fbd1d968b3876519320dbc64d476586ee0df472a42c38eca1d74161519199520dcc7355167994239641b98e62a2c70dcc72247818f0212f2016c02d1931451e1aa8436a27303dc141512b86f20dfc7b550e38d22438a889ca0714b2181452b5111804202e287bc0fd07f51c9e23187270979029e31a86648147029c00080a2a04f43dc81350a180b64282866d0e1097942e60b182f48b6f1ed43e885b6945742e418982fb145542e650e83071475421e305860914d541a607d8282839b07340c6506380b60da2827c1130016029280fc035203d407601a901c952f078c54b503d8aba413a81ac4ef20692e7e2498b9e80a301f4028501b807648aa3f8c6e90fe1066e22d819a989f105c6274c1b8a1e306a5f6c1c317d92f1627b8bc496ff13a45bf47ad83ae1eb25bac037069d2d9e5ba8b669fdb13bc80a4fe783a605227e9c499225511d624c8474898b13dc2624c5184623142631c03d248d3186252914698bf0cd484347b983b61ee262ec701213d316e2578fe698b3387c6c884231c252fbe2748bee98ab13dc20f8bc498a301f42a6820c989f13cc1be834c989b03cc0904c458c964692620c4fb0ce643a261fc50f0a221b9a3f8c4610fe10b0631a82c0987308449384c3185460a9c6544c2b80c60d9a614c1af0352063a60dc55509f21382608c4a707f1302628b8368980b017c0dd4c03883a108c7014bfda16e3f4c0f84bf7a3060a125f9c1df067e147c8294bed892e12e25c2c45b17092fae17d82ff13492f8e2d584e08fdf1bec3f74bdd8ade1bac2dd4bcf818216741e54bc78bd618925e2c03d24512ede0438222976b073c1984ba38b3a4a223c4c403083610643c48c2e973f115c8799071096d2e660e391d2970b1bcc8e24b818bba09b25bfc371222529c621591e48f134a0461146278bd6189a15ec78916fe0af4291800d14e22e8a15ec78916fe0af45c08b85076a2f525c2c78904062e141da8b8e970b478c6064b81970a13ac101803925022e648f18c2317022e925cccb9301da2e625c2c10718562f525bfc201040a2f548f18b868f130db429184e906e21e245bf8b8504022e7c006803302ea0af4076829f22212e669308b82970b2f4c29187891746003401984e9057a2dfc5c0c0ed24c12dfe3c4836d06e213a494085231752003401982bd069a1ddc3a58523001a13a49408bdb055208cc9254b7982f22f7a5b8c29305522f423c4c78914e2080410284e3170d29c63c48bd304062e34271c03f00b2138a3c4cbcd04022f9a3acd1e114e11cf62359269244d1b4e2158b40857b0af494087890da610341008c128da71e243699166857b1e2427581d70da60db419b873d096212bc2598b7117d230bc157840f18460d0c83183f521723004074802109aa176426d839f1842080c5c790bb057a09b43ac84c7048a154c5fc4b718f1200e427586d3020e0db425884af08460dc48668bf50686418c1fa90b9181603a400d84d50bb20a5c5b8826d057a07c25b8d27f0eb51e26369878917aa108c5f247898f124a045ed47898da610345ea46d38da6133485c850307621e22369c3b1020e1b4c61587898f1231842078c4c8f1310842048c528da712c4257878907e90db61b686d28ab3024c37086db036612bc25986c105ee15641428021073d1b4e25884b30da52da690f836696bb48f40f3436d84020db24fdc4b109660d924b8c10721911cf6285850906da080439e436d896212cc607836d17cd1cf625884b30e7923fe14e829117fd1e9e00683bb24f1131601e834a808f011c7fe447197621e9c04f446d978249ec5db442d86ea0dc461243a9838e3fb2007c8ff13f5003600683a5001d01461168c64801f003404f846d085a11c40498bb509ca0ea45dd803700a2003c1a54471813e11b4216800d01262ed45e284710a9a08c4272803700a21ab481a442d88da10b40068093013e2f3c1d18bdf098a0e845ea44c58a9a08c403e84e5066a00dc2628be524fa2f6c2029087207a1dbc3bb877105ca1e5c395904917c202942ba8bd109364912007c54d046201f401b800e898b0cd420e84c52096421a236cbe3085b027c216846d0402306a3d3c201177111c61d08bba80a301441b88bbc88db11c42a6800d012610b42368035013e13ac3d3817323ea1cac3bb87cf0ae20804299834b074230323d3c00d085a1e9c23848ff892e2de23d3c54d012611b404f84eb012e1b8436d81b304860bdc1d083a30d8223fc0bd87a7185215d418f830d20d123fe01a91f5130e266439483070e92417a3d3c7c70f9e40343a59091060a417a238c00d08e2027a329c4bf0c26417a238c09304022fda236c23704522ff2216c3a5001909be1a791910149003e2578bec801b194c006800f16e22e1413787a70a9601fc5cc809f09ca)) (q (ReplayFast.packedGroup 6 0x45615e809e821f0454001810ea747144c29f528f8dee4a3a90bc50f242d4e8619f93a0a7331bdc3768b36a6bf127c24989d0a69f14cc2dc407583a2047403a818c8337124c0cd50bd842e42f29a6c4f726bd4d062b49340989f00c462752b38c8a4aca85cc69d217112a634b84a8a497192c92553398dbe1b6428785c126721af28f2cd611ab20dc46ab4b4b80b647925a0cb412732115c5a553398c464d3a56ad33925152b1656a82db05c62b12823d0471ea12b5656a82d7161d30261e98c088b8317049a64b4f8a6214d45a7849713bd3aee75d820103f6385a75dce7d03e63aea9d0c51709c14e7e11b8e20a73b412c1a34e1983f6080470c4eab9d5607dc729539b9d4a3d5c0fb8e4ca73311845a053978a1e13f429f4b41968e116c5a04ef59d123bd46c55395847208bc11a8d2ca727023c17480ff02e14e463f98dad08320ffc6fc538d939a125c59053898a020d429bbc0e726ed359e2078d66a6ab4e249aa8da6a713102c2118d9ca19f13cc01d8423219e18529bbc5c92709073608e81cc988f1bdc623927ea6df4ddc9b7820303ea3b023aac5530eaa1ee2893c6f7224e16ea0e6d08503994e169c286df0db24e342a19388a71f1fbc516538d8c3e1af265bccb71ca24e346534cb7a71e4e340f98cb6a71f339c0fa8ea8a71b07fc0fc8e1ca71739446b182291da131be6378231046e324a9b3d3671d863a240fa8d14a6cf4d9c65381f7196d4d9e1019366a713093464853878a624ca29c2c24d269a32429c1c41d069d31d663a837118f53e9e1bf83731f4d4e0629a853316d94dfe1738986a6fb270c51b537b9462263c17f8a22a6f310742028d08a6ef32cc65181f71a2107560ea90a8a6eb07fc0fa8eaaa6e707e470f537198da07dc63d536f9d0607f470c536d9fd243ba55ecbad09ee00f455e536b87fe39e29b4c4f31d154d9e70e81fd1d114d966e28dd50816372a9b1c2e305b6284a9b0c0ed081a43528b2cbad22ca13129adc40b2101324670d8cb5194a32440fd8c96996b4d6c10081f319694d6e9ad8ce49c374d8410281f903fe386a9b0cea71c2207f47274ea7840607d4753535f89de13a4744535d89d613c427b8f8ca6b707dc6555359806242029abd357084610347a653579e5e103c7924c8ba6ae321c645840b191d4d5e9ab8423081a34229abccf7081e33b29aac40d1cf14d4e81f8392a6a3395c6cc840f1cc14d3e30f8540a69b143c9a5c4f90a7d2bf622f8afca453338472581f51d452ae655c84669d1f1b7c36c86bd2452186c8734e0d9d1e07f41018e0c9d1f38bc0fa8e8e98df31bc1158c6a9deb08a477a526b98fa49ac6534edb9cbe089c76d53499fd205429a3c3ff082e34229a2c03b084642028dac5f523694d0e01c8c86a31b1534118807d231a02829a0c4ef02a54cfe16c87eea67b188c2825337a66e2724516830915c54cee36f86d90d814ce637b9286a66f4cdc18a82ff143d4cde4c582fd13754cd6233907ea66705240a7812f08cd4c3e37a930f06594c7e07e83f493874c7c4ca82fd13854cc6945852f250d4cbe29785bc9be737cc2058ddea65b1be4196532b8df216ea994d27f224b44942dc5327a2fa40b2992c3731ae94c8e37b9132a643187c33c531f862a0bfc513531d842246f224dc68502ae126c23b531b850e0ae298cc2fb16054c5e98b83010632271298bc9fd05fe2c0a98ac6f308b643345c25313923e259a988c1af036a02547f4530f8fd6198a986d065238d4c0e1899302a3ab1b7c36c84ab23a9247e48f8921061a2542985c305060e275a984c313060e2bb248fc3010632247a983c49513a14c160e484bca6070c1c57553018b1e138297fc7c50d5d46d608183f8927b33a41b98f2e85ab24f416a8964927b46d416f82d9127946d68da887ca5fb4b5c22952fb823a42ca97cc11d05754b4e13892d305e94b2e30492caa5ef071c3934d239b3e00d469152f59e663d441b88f26a5e70c1457147818f020e1a978c30113754bbe2f58282a5bb4b7454a8aeb060a274a976c4971661031606280669a173dfc68583731f314bae5528495153d4ba624b849f16854b9e28b8364a5cb0a4c78352e393ae125c59952e185f60c4418989c6a5bf118c22d8b08a5bb4b744d482ff15094b7618882fb13854b6e7d083731f0d4b66042808303754b5e02f83689f3718cc1aa8f9b086d4b367f492cd004d4b5613890ad25a706bc16650e3a1c62fb285cc27921714b46287853e803b00741b452cf81ee47c2966c11902914b2e3f2866290b70d0c19f91c710b54b26964898305fe2802964c31105f6261a963c5550b294b160b192c384e20bd2960c1df03c60b2a95fc6df0db21af25f1c5af17c54af64ca831914d137de37486030cc1378e6fb83ff1bc54aee18f8988a57312b41df40a78a5e029a95bc1e3068617d427043cb833a0f2a431c86310ca1382053c2d9014d4ad609690a4a56709d487e429b853638ea52ec69102ba11da364c46308b22972333ce6706e63972331c6670d92198a958c16507f14abe36c86e30c4219e2956c165031d4aae0e18920a553129424652a7a14e123a952c60b10f9455629a8388895312a48aa5285a50a0292951c6f309794a861388444a53f127c25b529d824e10d294cc6ed093a12e2949c27121594a46246848702d2429a945c6f7097949fe37b84b49f37) (q (ReplayFast.packedGroup 6 0x10bc47b548b867e0d042cb859d07ae23a242cc33d06820efa12fd48b10b2522443f8163067a0d041df85931206228412f83011181522e43f816311420bf412c88c0a91321fc0b188a12912230405b82fd10b1522612d887f03620394408947f02ca23ec47e86f7038e025c1a183bb01b21cb43da942523a612f4480890308aa116c8c7908911ed51fe19f8341018251fa43fc87f290e21ea856d0ad0d320ac435f500381a2400aa43c1cb023a0642a42c27127fd520e44691c711ed51fe80188e890ff423c43f8903063a02dc42c487f8512137c267947f0c561b0ca4183bb10fd520e14484cf09be51fc315802529030a147ea547f8512137c012947f050646dc450942505f62302a3fc28909be009487f828528fb1a648de8245285151ee32082cd059606dc12686e6a8f317c41f95477839646fa970c31923dd47de8f792e123ed4ab60e592aca8eb118c22f8b24a85751d4155942aa8eb51d46d382951b2951d614982ad1c8150d63738483286951ce2408170a8e3188433e546f8a36192c904546da052063aa35c4630a6a1e02a34c091073d519e28d863f241115562aa85570dcd51967008d9f05323702a31c5910b021382a30c31916dd517e37e867ea8bb1884282520d89964832a2dce591ce210346cf54598dfa18b2a2bc5e907f14d76045808d0acd4d3637186d90cfd397e9ae934d1cbe139472e54558c2e187427054539cfa195c740545183964ef40a640c9819202440dd544f863e2bba929c70124a5513679284011e5d3f1e6f284131bbd37fe7e38dff082e382a7e3c41908463f1a9f9c1e100b60cfc01f93f2a897055c3428478978f2f1c159544980760d2aa23ce4f0caa394aa22c12f0c7e1194227544384220942a11c157284544d60608459226a1e449e354418386125c25d423f8ab608fc5db543f85b629ba8e1d28b0f661dfc8e152a3838e4a8aa1ec12d243d443e887810e88f711ec8da543b83a64042a1cc3cd1b0150de29c93cea86b4f741fc543389aa133429d54318baa150aa17c5030c5950b62f4847b07f150ae15482911b8550a632090a2a84f127c3f74ff784e243fa2bac22f0aea3fdc84154258e0a427a986d30d0889508e0e1849720da41c423b54218996136c31651efa3de4b8498589b8a83f1ab480a4c6580fe31929f7c11527a546162589184833b460c14340dd80824fba06bc0d7033a03723cfc1af05e9109e25c84270f3e1ec223cc4bb20e211e2837c69920dd43469d890d0a83b132426a862ca837449488b541989561b0aa0bc2e320594d9637b9287278d4d5e9ab93648bc746d48e340f181e2178a6a9cd3f044e354aa0ac1e10485504e11c8d2ea82313dc2758f2aa6d313a49b44f459e4e3d142068dcc9f273e4c7b2540f89a6132c29d53bb83c24eea9ffc64105993ec61e690a09f3f00cc0ba80a49f0719cc89d4f7b808231340c090289bc7378c6ff8f83081a3ec26f1cde30832100c7bd4bdf8c3e4ffa5cacb9517bd305e25980e3281d2e567cf85d50966305c0268b94982f07fc60b540f8baa0f7aa06c4f90b9a16527cfc09f0402305a7c9cf9f08163e4a8cac5db07e140ce9e3903326591eae24c91948f471eac3d1540b8baa19faa04c5b10dcd501e289836482db17a4844416982da05a20a5c1cb0295501611d9270a80705bc35082f48fd7144c904465f8fd6197aa00c4fb0c4905a60b48026a7ff1bf433d53fd8b4e4b428aec16f22b91a6e34d869f09c14fee288864309c14fe61558bc48b87170c37353f780864ea29facffb0c16417a9f9c087004d4fc600d90a6a7df03e401345e38bc609b29d3c4ab274d4fb623f83f907ea190c8d153eb880a2f12039c07321494fa62a58394a27f167424f928e8eab11949e04437a51644fc21b41db83b61d5293dc6170c3a2f8a76ac6410dcd360603293e89ae714e429b84e09ad318fc33c4cbd9daa3b641bc8cbc993735a46b983711b01199e64d927b0ccd4fa628f83689937329464c837119354f9e3238450a7cb134c2658540a7c7460c14053e199a233341b78ccaa7bf4f7c48189190c12220a9efd2a51202181443d52a58c064a929eec5f10bda1b9a9edc6430dce17c422953d9880e395a9ebc40b1ce54f5628a81f0a7a7179c2f286e6a7a31a6417c5151838a454260acc1503754c9e37d81c9264d4f3e31e863b09c14c062bf9300a79b1c145da51058e06441431d86170cf14f2e7a28f5508163c9a9e4c4910fdd4f1e37b91d0a78b1bf435d53c38de247443d987b50fca1f4432e86d10b794f0631f8450a77f146c37353b5987e14ea79dd1db276924f6842818e8a0314047fe47d5927a3cea22ec45d0fa93eee202841d1f754ef608d8117220206ec0b0916aa777077c1285097a12e094202fc05f06cd4ee6183831315c94ede08e8194a76b2c4417d8af6a65f1bc499747d58b3a1bc429785bd0faa1f6c3d287631f3548ce27f92330b293f9626a853a94473f949da8a0705f6288a9dac30f05fa29fa7f2ca311fca2a3a00ec4d90039451e8a38a05145a0c4c5245147a28e2a2c18b8aa4a28f0c3c18e8b1090af18cc22e914690ab215442b8026a76717ac14353b18992134c2ca53af9d124eb61178e2ea75706c40c8523b940248ec50853a980b601da9d3c5930d854e962ab8594a6631bc4998517d8dea0724816846322f90af629c853720a5) (ReplayFast.packedGroup 6 0x198e46f86610cc618d4a5b52c58ad2164c2c391d910c1215646f92a30f761dac1e582fd205a227418a82d90d3220b442a92c511112156012801f0046005c43c882d113a0c3c8d8885490af1ebc3c787b30f4a215c1aa81a3078d2fb63798bec905f0304237882e90eb0cfc1a1863310e952de444852f112544260e39108a96b09c415954b38362521a445c33f0686222c8e388ea90070cfc1a18802970b1bcc46f833f068619845c288758c6a21d28d0c33f068618cc31a91a0a94f1b54198549d91be3e8a482c0b70329223e48291c7111d4bfe97f87b091bf1154a4e94a711bd52c62018f76a95f0ff46ed544da89a105c1ff8f4ca95b072c0c694ab835e0532a54c1cb2215529e22c845711b95296060859d14ed237e47b845f11bd528e08e92a4a9431a6437e861f0b261af2a4fc2331579527619f834324a1526e0d986e6a933038c8d65497846e3572a4ac5d104c94e4632082caa70b058c17853719cc60dc473e51cf83ae13c42a591cf03cd4b8603b91b29f4746cc0738fa3236547de97091f6a4d3039c8d9479f84e20b2c16486dd0f3d46ce8d98ce124d234341008ca0a4d3133c26b8ff4a36746cc26784d71c96080c7fa8f50a367133c26b81ff040a3fd473e507189de1f5a623c59d08de23ba46dc4ef046215c482587d6919f1b7436a867a918b099419583ca91830cf41a18dad1f0a22ee700840d1f6522de36e86bc90eb225c8e3890a90b311549c84853838e0362415c1c7236612ea405c4a103861bb422b8fd320e212e21e5c80b04b223041e5882b093e070c23788bb10160f74467859d0dee41b445b87b50fa2233c29985bc8797202c12a880b04ba202c12c88530796236c467856f08de22ec2ce84cf09ba165442c8491118222dc22f8c468797202c12c833f068621d48e388c508de22ec12e9493119e16742b486f70b7622dc3ed853326e20d543b183cb24d121d6405825910a6031c00f84cf0046137419e84d7067e09740f89495213a088c0738251116e14fc9c2866703ca21d2a4ac8cf10a6133c26e88db0b2a15bc0738cb6a9270cf41a080af09560efa42cc0af10b1448637880c10b3a14c489048138ad216ea401c803238e204aa48c1a706614cc637984b508c62032943d2870969202e998880aa91f1bcc37b8912a91b073c854548b9fb60942998c25b263711bc1ef51a19046471c41a4d0b9d0e38f41478e4c91971674991480b9a16202c12b88529017342c1a0833d2636202c23788bb266222dc9b883bf012e008c00b82250172468446588c1092652260e384b70f6a1cb456053318b16161c42988db0642035445b531b876e11bc45d880b038e030499884ab094e236c46591d30f6a1cb498d80daa8ff08e456053319a16095c998537188be2302998c82b1016342c011801710a602e404e88b710a6202c00f833d002e0cfc2ea8077248a199c0378c6f048a4dc27d0c46326610f9609283e50869342e23788bb119e202c7d088db1a164c6e98d880a9f43202c7d0931b80de22da7d0c8cf08de22ec0608fa09f47007c00b80769f433e5446581c701b61cb43da9117092623027cac34106861a5c25284869edf129c8d0446f8b6611ba685c0c1038e036c39687b5222e2e648b8849111964684415446f867e0d0406883d684bf06ac12840d584be11bc06a487f8e0e2ed2237c45f08de137c2678d0b1f4621fc312846727bd21fe19e833f06863dbc9ef947f20f23e8498d887f08160dcc7ca531b867a0d0c83c8fa1218e047419e931b2912172c7c44fa1867a0cfc7d05489867a4c6c3548f290542220aa3fc01f002e01dc0a280af03294f7e19e834324c93dbe3818b952342137c26784dd0c5a0474a438f6f02c619ac35185a90dcd3e8e6858343288a3e8a98dc33f0686102c7ca8373028a34127d1c46f1f4549967d68f7f08163f027d1c4df099e189419f8343238e009419e81cb025e11347d190d903224f7c0b1931a9f47137c2678625067a0cfc1a18145023a41e49ef8fa19f460dcc7c54d0b8ba2342a7b3c6ff0d821a6401184dd04461b0c8c7833f06862ae430f8fa10d8b3d9c3628e849f43213c42982fb10913dbe19e83431f5a3dfc2068dfa9a170f74237918f0dfe1b0434c845f0d8617546854f67844e08d47784de9838e2e7a685c4df004a007c19e84d7002e0cfc1a180771a162ae430f8285192243fc0f84c27816e0efa237d1a1067a0d0424e849312221bfc2c383bf0d8202dc34c885d114a0bf412d88ca81ab097c1a0834301aa1274249884124ca20e206ac25f08be0cf419f8343184e0f6441780d51f5a3e64685840d06aa37ec41a813b0899035612f8c2707ba20040e3845f096e1ed439687af067e0d0c06a8f95081a37a40a28cfb06fe17547d040d587b220bc06081c7067a0cfc1a0834306e20dcc1aa80d5106a025c8e383bf1046172c1948fb508de3ea2613c25f07ba20040e3845f096e1ebc19e833f06820d0c7bf8f771ece3dbc613846f07b220ba237c33f06820d0c1aa83c3106a471c2328823107e2ae437986350dba1f04243846f107146860b291a090ff0cf419f8f8719e210be1bc8f6684bf20cc0d2d489032a21fc0b288fb02c622840d881af02aa097c40881a512060c1c08e887a834b51fc0e388590ad21a44193833f0686161c47e86f7291616ec89987db0fa611540d287c1089a))))) (q (q (q (ReplayFast.packedGroup 6 0xca418a868e86670ca437a88df06661972192c0ef0652237c2c485f7064a0cce3f487b70fa50c9619483cb0dea237c171866084c70cfc1a1812f08a61b7436b80ef23124c6a0aec27121f903be46f80ef02ba12741e587fb0c9d0576131832911be03bc1a18341024622bc8ae891109261f4c3d987e5170a0cfc16d8897238e0572131c32901de180c1a1833f11ce098c1ee881902ba471c192889682bb239c0ae80ef09be133c31288df067a0cfc1a1890b08ce0d547c9432590ea4bda131c8e711be0ca407783430682048c457915d1222124c3e987b50fa2057448b859d265d057623780ef02460ca446f8341068623c444f915d093a1f4c47687b30f5e1e943f287a902ba222c31983e3034b10d40cf911e82bb237c31a82db1bed03be32889030682137c2678625067a1ffc41981a502ba03bc7b983b70d523dc2077c15d11be0ca448183430682048c450915d11f612543e987af0f1e1ea48a581a1078e1a1423980ef0dd2098c19287c10b42167c3d987e50ff20ccc35786010bf21ef439f876f0f3a0d1c42b83ee8d5f0ca448186e904c6237c32e837111b905763ff883311be0ca448183430682048c450915d11f612543e986e90f5e1a1413183250f820f2c189887b034a16742d0859f0f621f143fc84df099e1894199833f0786200c357815d0796072419486e90ff20ccc30085f90f7a1dbc1a3834f006251aa401c33d067e3db41db86a91ed51abe34286e90076200c357831724dd200e30085f9204d1ffe481831907951f4e37984b4804b058c26f80250fa646da3fdc3cb05c60ca23e9d48705051a3e46f885b1022212a345c33f0686228c8e388868a9f1b7435f45298ba21af20aec11d1bd9048e09183010795048e294812306520cfc1a18903108205748e3890b03363dbc488415d8246225c29488410d160ca443a8903064e1bcc3e9891102ba124c34787af0f521f048ab84770a9e11bc478454f87ce153c249868f0f661f943ff8333067a0cfc2ce85a10786245c1e582fd05b221a45c2858b0c0e102c38c8f6a8fa7048c2948f6f10811a3e37988948d170d041a186830d22497448841239f2a048a292c33d0682164c613426386520cfc1a1883e82470ca446f81230a4a1bcc345885d04c620540e384bd0f761daca0b83ca8d170bf41e54525824614944078529106514962c3833d0682124c29284ab077e02dca468f672939149624983290336237c19f83430a5220d48e3882310220f2a091c32911be0cfc1a1948f024623f4486819b0926241c8e38893096a1ecc3f283cb0c6a237c16c866105fa0bfc2fb8861274e20f2091d48f0652048c47d852508de23b2292c817064e16743e987c10d161a3c292452985fe0f2a292c59d0ff61a941e588df260a1ed43e881c906664c8c2de82fd0a4a14a438c47d38b3a237c3d787d321be4f1c41c88151026524a38fc3e32539048ea47832911be048c38f83db10061674474819b09260f2c445881185b2193a401d48f06520cfc1a18803102220fe31986352905204619388df21c620cc407c4ab0349200ea478329092614c446f92868e3f1a4419383291022066c24988030c6a1c7c3e087af26611c7e2ce846f101d048e0ae8691064e0ca446f81c7278e1ebc0918633173e1c7a091c8df278e1ebc194833f0686048c47b91c7111a18d438fc7c10b3a194623788e88247237c9e387af0926048c32886350f82167423788ea8ca3237c9e387af038e21943e092890ca240cc1e5412391be4f1c3dd87af038e0cfc1a1883f10ca1f04318845302461c7c060886290cb1674431c46f111520fe46f81c707960b648194817867e0d0c3198635111d1a1e6b58d7b08163622194c8c10f5e0ca4a478913188e0c9434387c10c62237c19f834310c91ff610280da8d0f23043da87d10e5a1ebc3c789010d0e243c24983291226311c3fe83330d0a1a34344846f079623bc41f881726562b045e79289047214242728718907f0f2c343890f0d2222ac342891909be133c26e84d7213a20fc18a825510c50c9619283ca91832404343890f09260ca4a47889591be12d2343c6871ede20fa343c9011f2a24641a1834122ba22ac34383270652244c623948f11be0cfc86f87af0f8218c4432cab91f450ca61a08343065245747ca88ab12322194253830d107d21961948f951232240424e84df099e18941a1834111be0cfc243889527bd0ca61e588c112320ca418b88648653230448c8329067a0d042c583bf016e0c6441f48c186522404487849307b223bc46f833d0682161c1df83dd012e522440b4329921e0ca4255883f0796240424983d911de070c46087b50e5a0f7440b80c122a22382460c8df096d225636e8ab886532404487849307b223bc46f84df099e189448c84ad0d0a0f7440b8329173224243d987af07c61e943d48477033e10cc1aa88e086530cfc1a191c7112a1a144808493102e2e643d987af0f421ea4194847702aa23041dc925a9183240446f810729461092194cb990f5e0ca434286ed118204741e5831310f923061ec88ef1202237c19e833f06820d0c4608dd9081e10347b98f6d07861f043188ab89bb3240446f88c107b223bc19e833f06820d0c7b18ab90c621f041e18dd9081637ba7b1c33d067e37b42058dd699f73e5c2118f6299e333c467d83711a214bde29a82db25ed) (ReplayFast.packedGroup 6 0xf2e20983ca900718d497b4801865647da3ffc70528f51fa60e490328f8313ec90b46f58dea32d23d1c6fb26091d9e34b92a88eab13dc9b44073825601ca39fc6fb27311c1e00b801d22011bd60ff8ea68cc70bec98545dfa84a21f22bac2d70fdd14f60e1906c88df125c81c43278aa615d200ec01d018e09549dd82590e7e0c9c42888990f460c0c9bb8872864f0c9c17e8317061e22b49bb886e864f213418082fb10ce4ddc42241db9d76411a077c1f91c2d007607794250e7e03bc00e81db0df64c143dd876b03c6077c81682dd272211bc159811d0cc5076e39f80ef003a1c1c40388b91132071c06083270a7a233437b93c70b3a1ebc3da91330f1e1cb43e8947f03b514f639f889903c6095c42887a3060621cc30f82b481df007438381df03c2177c29e8755100e22e446981c70de64a8c3da872d0fa21d9c12b885101de1bd4560476796ee23323aac5df003a1c1c0e486fb097a1eec3b583df0b6a40b417182dd0f8221f229ec4d109b214f238fc5310b7900762ef801c8deb08b4706401d8eaa00743b3873f0fd21bd412b92dc8deb1cfc3ff871f0dea4c0c48a47e98e7e288c22f887705f6226a3b3c01d0eaa1f049e482890e7e1fa43b388a70e3e0bfc41d47e983be07842d4825704a252cc3f447c183c6077c16b82b321ca224412b811d0fd111be16b886a803b1d5439f88cd04ae1fa43d181df03c216a412881b50ba2115438384ab003a22cc8c7845108dd1d5638385b507bd1c7e39f81e1016e1ffc121871f076e4eda2f0c12f0ea9177e383825b07bd076e06d81e303be07842ce8bcf2396454c8a485bd066e148c272852703fa383470781db0bbe17843e047ff83be078425591d5016e522a3fdcea91eba07dc72847f99d4607dc7a847f38fe620dc24988308fe7125c24f88f88fd31cfc3f4885110520c2444c47e98fd2206c17f884c8fd30bf418a88248f8b071499647a390a2235c18588988ecf217c46682fd114d0cfe1718531067d1cfe0f181e105e20bcc0d886df2775198e16b86628e3f21cc440830110dd1c1e06885b327751be63d190f28deb02dc2c594148dd302dc12146af823a0aca347c707066114f62ea853c8d17078c0f090428cc7221417f88208cc316b412846018a621802328c6dd0dae524417a46018392167419f45f98cd619c437345b7a0820d2a2d0d14f0b3f51bc8514529883e10347a345258c7a14821a6c03b01da41ec1a644df95e20c1c5a444dd9b5a1fcc42c88ba89af06ac9d544cf808601da237c45f08b223ca1fec1fd1c290fbe01890348797105c2008f76878f104c20883fd1ef90d0e1868a9886830d04189831113dd0d0655a831913450cfe37c8766867b039c1324017802e0f2a199c3791e410ca66b083711ab1005e00b88df264d098e66d837119c9008e1b9837f1e6d005e011801708de09541ef425d8c721c7a011c257002f0f2c011825d002e0b7416b88491096187c32082bb25aa047442782ff1039005e1e58315061e0bf416b825d04c6097434c801700460ca4436947d103d0ca6381861f0a51098e0118871104e187c97c425d8796008c131825d05ba0b5c441889705fa04b4a4288ae84c70f2c011886905ba0b5c424884b025a5214180884e802f0f2c01184cf09ae14fc00b82dd05ae21244258641025a52140e0884f060221a200bc4cf09ba005c2ca8262802f231400b83cb11be1bec18a82fd04c615a498287b50fa20ca484e934f11510ca600b934f1079098e46284cf09ae14fc13143258c820702131c0e7002e0cf419f8667046608d4072923c84bb0c5c1e5401f87ae0f7a00bc25d003e005c03b83cb00460b7416b8879111243fc096827125f6227417f882c84bb097444482d7079509761e580230c82133c26b90ff05ba21e4138889d04ba14fc0e0830111cd070637e9320824706a419840ef818230da06acc6f24d5029e1bf8ede804b190416740238046009406a833f06862ae409180a7067e0d0c23391c70dae18c4077858706521bcc34c88df07964c143d987e5038217dc1db86be8383237c33181c10cb9048e1ee83290de603bc053869911be0cfc1a180d508ce2ae48e386310dae048c24887d30f661f941e586bd0bee198c19981c185b252da091d18b01dd035646f9268814f0f6c0778f9502460ca446f8827114a227444f8bed0f661ebc3d287e50f1e0f2c05383dd1151029e09183290de6237c2ce80a71f361a2a012c02301de048c19488df068212a41ed909d29260f7445088a5113a22a444f8569291e124c93f852f0b3a16da011c8df067e0d0c01180d51f46119c8e380ef024612ac2928025109d0356077832901aa215440640d582e603bc25580d52635008e0e0880100460edc416832911be4a8c3da872d0f661f940e3882f067e0d0c1318ab9233646ca131c6d701de048c413869906521bcc8d088df0d7a17dc29a865c80472004416832911be4a8c3da87d101de0cfc1a180231f464b148c78ab88047200419488df25461ed43e880ef00460cf400b8341044a02e41df85690b0e476441e41c191be007c00b81c108ce4b820e0c0ef0652237c19f8343238e04bc22986310dae1b741318491064a0edc35e85f7079607041e38811296d0f1ea47832911be197498787e905b21edc93f8892864b098c19f8343025e114c36e86310852124419283cb0922)) (q (ReplayFast.packedGroup 6 0x7fc44cc1b7035a05440db81ad218222623f9c7f32689226646f864d170e1b845d888cd11ba027c44c867323f62f5c5f28bd50fe6102c1b9935891bf1b9446e809f113225c45d8927d157123765c382050371183635c860c91af4a0461948d3848a090a236c4b1095e11b2466cbdb24fa2ec245dc789117630bc5e583ff24fa314a45dc789082e10046038bba837306dc0d690c117a62e340dc81b7096206b40d988bb182a119c5dc927d182600bc370864d119a19cc44c91fb183a303c60685db06e64d6a466c203013d23165cd8b9308162e3a460c1b7035a054245dc1b7035a11540a848b981260ee45ca48b389aa18aa452c4b1096627ec2648b688f2f13a480d46e18f2e1b8460e82ab17a521be01082228dc31e5c4598bff036e1b94370811503d20b3c7f088a48dc306dc0d686e111420532370c4fb0f2e22cc5ff85eb03c61b840db86db03661b947f08be110de0b3a459c79705222f4a457c09307622e523cbc8af0f2e027c0fd81148f2f22bc27d88a5115e1b840db86db03661b943cb92c1059a0b3c2f58be110df21bc270821f05ed22be14e82a117c922b602081208f2f3f8447f828b17a11cf680787970e7903c660681b70dca0b34600912313ca03c2453c22b247d229645282a9053a2ee2452cbd3053e2ec23c5c78b16a1228e01d910e913f10ac2ff489ba7d2002c8ca4899896212cca03489588c6116c5a647f38bb617745ed928d17a11e9e49584951249156644a89e28127228c3f98115013e07ec45187f3022a027c04981fd1719024e3f9809f113e303427488a32502304c2ac80930e6a0514607847106e205e41a6455991461fcc08a809f0ab222b43d3865b03ee2f4a3d3c8a30fe604540db809f037206b40d981fb1829156645187f30126229c30f88a50c2e045404f92811136124425781f713ce1e9c5b88b790ab222644f448ad8126226c5b047f39152228c0db81ad243212bc049889b0db606b4198938d0fe607a437281b7059e22a44558b8d03ea2f4a455c2e324211fce3f988a98baa12cc02647f38fe62e2445184fb21d2228c0db81ad24311fce45181b7035a486445184fb095e226c3f986e1036e1b6c0d686e52192151416688a910de07c4008801921d620ea454cbe703fe2f3244fc8a709221b8436d83b30d81024e37088a70db6124404986c0875700345d4409391464a0404988ab114e228c94080930b2613fc44d84910dc21b6c0d681b3083e10445e08c4b06620eac45490ad05ea3f442a2889f175122a62578493093e4d7c4c982fd13810eae45388a32502024c20f8bc10b262f6c2be889b0dc206cc257802101ee0bd41118bfb0926127c113899281270ecc20484050126229c2c9889b095e30842358bd507560eec5d243ab846605ec4c94093914e164c451889b0dc206cc04983af07560bdc5fc8bbb174a2f84116817b26fe3002451c6db0dc2124445388a30d75229e44d88a9114e4a6a454c493095e127c24e89f6914722a445988ad24fa22bc21088a2915f2f2c20f88ae9167101c20288af876630ba456cc53083a22ae1d98c229153226c24886e10db6229c35f929a914f226c25784a124e5229644d84af155e125c4d147e189e61f8493c48a39796101c20e8bc118322eea450c67321d5227e339800c913712440d681b3095e064c05b889b113e228452c849514a5228624e849314c9227e0d98491035a064c44d8b67012e475c25784b3113e1274249845716be22740e380c11146228425e48a38de61bec5bd93cd1665227e0d98491035a064444d927d0dc2227c24a88a3156a0c0c57f91bd0126079444c48a38366521a450c7b50e5a214a44fc6db095e2dac18b8bb5164122764b9849d12f5226e24881ad0366064c37086db13e122665ec846b17b516be1fc85e90d261afa2d5c6e30db216bc2d58897912619ea44ad2f11391194631c929c8247194496982cd0daa048a2e1c5cf0b85224e310861909c122462a294291fc1223e9388286911b18fc33d488b9bf63f3c6ef4889a47e3fe4040488786de35d2442c4fb0c59220e54e84571535220627c859490f7018c602487982de1a8496148779042063a43ac16310e7072c0c848718396432c0c6486f83d242dc28a811490db033c013486b895e129480b90d70dcd21464288219249e1382434c157038611e2433c1c722350d6690a835889b3136428a851300ce009a432c6970d79218e9868d812495218637186d90cf1217e28a81df09f619bc80b93d30ac6138242ec5150a7d216e28b93be8df31be412e4017802e514242bc01728a9215600b946290a3005c980484f802e50da06ec01701b91a6e00b869a909b005c9fd4169802e05a2425c01713550af600b82bc9093005c8824845802e4f3a420c017277920fe00b927a907b005c6b9483b802e4d2203ac01700e920e600b936c906f005c7474835802e4c42419c017259920c600b8be2905f005c60d40c3802e030a416c017239920a600b916a904f005c8034825802e424a411c017152d208600b91868feb005c3fa481f802e439a40ec01720b51f8e00b87e29033005c8334133802e04ca0cbc017032d205e00b9052826b005c09a4815802e3fa2013c017004d138600b84e09027134426c8ff49023078c0ef9390901f37440fb8d96869300dc1a4480d806e34ea403cd4303ee3582300c2e30c01) (q (ReplayFast.packedGroup 6 0x27324d5c1cb200909f613e84e092e72114136497186422c42492c13f028e06da366d26d0cfa13fc4224433909606da218c0f7004d067e3d987af0f4a1ea421884330d9a067c23b4711a12a1c42098d297050204c44874919902a415248bc931125e0b6449c491592221d22489c1790d5a26b2488c0330e6e1ca4827490f804a0b3c288853a921b3d1c0bb8d5a8f3b08dc3ce475b8eb621f2485c091011a184a484c2e90485241e25982829207428ca1485110a812406242889a91e323c44808d7704523b82480c22b046e352a474c5c725a1226e2b0839e8f7f1ab425f479b85de088a399c8e91409044e076817700661cf439981128f0f01fc3ce44c789da152c19c846b0bb61efc26387870f36226a3adc4630eb523fe11a88fd8466360a1cec169073a025247dc7050cf523e6a3282af052e3c6247bcd2f1c9a05dc6cb48f3852e0a8c77f48f19a6639a41188e2491df38b469d82311d0923b678080eb1b9d1b263648a4708b62902475c4a1092a27720b5c16b02ce009a474c4591411239e22c8a90889311248ba48e18356458246fc12d036d237693891b491af1bcc0e3806f28d5233608c811f0e0d23160e880c7036d048e13881228b97172c460c4f9274522ee383825080c3018402e81b69173492c1fb48af8caa05fc0db48a98c7e119433d48a5914a22a46fc841d1bb522a620284071bc922966f98e049143023c0db4899839e442a3f1c4f90fc64e9243dcfe50c490036006887a90bf003442f485b801a216a43bc00d10ed170e00685c28bf300342fc4841801a4f8a064c00d0191209e006946c8aab00342aa4821801a50d240cc00d28ed005e00680168ae700342b9419d801a06723f9c00d28111e5e0068f7a8f13003498f4783801a4f6a3b9c00d17ed1cd600693b48e2f003442046e7801a4b62372c00d27b91b8600693d28db700348964681801a3b5232ac00d1899184e00690288c2300345fe460d801a30fa2eec00d20f917660068680896700348c144b1801a46fa257c00d104d03f600680fc88e30034410446d801a2a1a216c00d21b5093e006824e8857003482843ab801a1e0a1b6c00d216d0afe006900084db003440c41dd801a405a0ddc00d205503ce00680f28373003437341b7801a06ea0d6c1cb1852053208ac00d27ba43da088c2e308c2193a078c8450cf5027e00681df0d621ad42be90b709c1024e01a80331b2d003608a81ad012612cc25881b9001a49dc07886e10db61b94238809f00760dc48758679250230cc20680ed02221e5a0d6c093028a06e208ac8a90371024e1b6800d01e20d1425984b1037249dc61a842d1152027a006c36d012612c423381ad036e45bc45c8bab28620032049c64d01e206e43708093172a1b6c37281150cf605140ee826d26c213bc27983b718cd09b607886e11796102c2ed88b9075507760dc86e50db6045433d81450cf2193425984b124ee03c419a86e1036e12bc215928d07ea0fcc16680e90042176426d9123073e09b45e58bb9177a11b45d98bbf1172077415f8053173a2e0401b85dc84db12cc25881b924ee03c419a86e100764d1461e8c1d18162fd462488b903ba0afc0298baf04da177603f8716885703c43708093172a12bc6298bc109e6433c01d84230d4a2f0c887411586da03c40dc86e10db61b94940842b013e19fc08a84e9028a11c49b0873488574a0437084b1095e19cc6258613153a2a7c1f18a9a87572e7401b908086db0eac37284550db603c41b6836f113210ac30692810bba19ec0788345250222ec37084b1095e150c91785cb07f603a486a84ef09e6319a2eec0f1068a183494088bb24fa18443708b9d179611b401b85dd210219645dc460d81e20d1437084b10ee62f0432a88bb16821834441477381e20d143c4865588aa1b842588b410c262a6a308cc1703710eae45c836d113210ac1d58471001a4a0a1d5c0f106da0dbc44c842b0756228404f86e116fe1dcc3e18611114a2f9432a87f2914b03c41b6836f0dc2527a450c09f2502045439ac1f717b518465d49281251a2ebc3088ba086db22840dc8735013e0db40fb8bd6914303c40dc8093172a12cc85088a511722e9c1db8c3b1142317a452c0f1068a22ec1ff88d6914306e425990a10dc21ddc3a5905f17ad226644c80f106de12c45a043ab81e20d1445d83ff0f124a041d5489981e20dbc22a86e109622a74309c093172a06dc0d686e5095e2f7c256811d029903c64578bd511722e940788c2f0dc2024c5ca84b309ea22641ef83a3076e16d46108c2d20be08dc309905c9133039c0dc47e1a3f22fc23ced05f006a47e23bec4d5099a14fa3adc45b153906ce22c8b6481e322bc07888b9174903c694088af184606e437081b70dca12cc3f08c2503662eec00690a109f6307c44c854501e20b34600875b22461df43ce8be914e2117c44f4899915e30949408c23096606e48508c1f08561b84258860d155a117c441460d81262e54257861f172106ce4578093172a041c04b81ad036612bc44c860d1859226645787e1184a1e249408c2301da1b8480e8bd48fc322bc4508c0d013e08045ea41b9837212c43f088c108ce43243398107001a22e45c147e1836e06b40a886db0dca1f844528c19157219e48fd90c88fc306e45cd88990dc212c45c790c924fa2e4c46284670bb619343f041b98372) (ReplayFast.packedGroup 6 0x14cc29a89f8924f249c18689529e333e3c2108f869ab7152c6ad4f059a4600cc69c40818f723ffc0404a01930628441868a009deb06a40c648f9868a23e204fc58d013d21a624b8868869b10341a64d7b88b244ba38bc1cb0e2d01d600e8074991b32349644bfb97f635ea646c30f19192e0e20d8b82914f13c4453488f8bd6223a13cc69d04f13bce09692fa992717cc6494eef8b0615e4776c01d09c1236e2a688da9dc304049f6493d839624f2416d2c1105920de00e88369dbf11140f692b69dab0aa41558dd494bf36b451c427d94be28ca0b3c16704f927ce20889f297033b545c08fc69b6b36d42118eee9dab3dfc7c284211bb9372e6e58dc508063c92768d1fd04324ada5f3c01d17cd22ae4558ac905b62c924f9c41713e5372e1ff84191b9504d616692c102692fd65fa81df05912e862048ba11ef93b16593831f13993aa62fa924d20c93a9e1bb8f209d3b1b94227427d803a09f417b427984f20bca44bc5370e06213c44b4e8f803a030a742c7030cf126c64ea82db136139eea3a8b0f08c22c1a13ec21904fa0bd21a1c34314f1198e331944e9cd30bfc57b4be7903e2f9a733c2bd0d792e7686c8b9d21f622920d9cb4108be118c0d94e55933e2a2c18c8aa49c8b1bb497f84ba9c63291c51682d9142938b631f945e9c4b207c0dc4e1386e23d5a5cdcb9b037135ce6bd8d729c1b28ac91d4d7b9af64aec51d48c5a87a2312702c6ff0d8137ce33382a916f137ae9938a2c97a321145e886b10371377e1708dd71471376e1868a1c9bb31b848984a5794ae117c2308a469baf0b74171887c9b5b265c18c8a6a9b3f0bfc91b4d838d321af252fc9910632297a6beca490632262a6bdc313062226626bbc11f0232009a6bac07d0f3935ce5018a110632260a6b2c45520b21b226b1d36314720b5c50c4d5b89de4e742b84d599f2233626a9ce4b1ea2080c67047e1806a1f82658c1ff03e632c26a6c5a30b4a224c4304d4b8c96119a52bca3f08c6295a690c339239d346e34d85dc90470bd410e882299ff00740c981950082212a67ac1690911331669d822d1c5932fe11982271a9d044e2048112812b06bc04a8134997b2fec4ce8317135932d6184899c99270bb407f8286991b0bf418a899a8b9f160c2bc85cf0b9a211453286b10b85322617b8167120e0bca643c4ff0c4931d635092a698e731cc6a682271a7131ce11682331c5531be25089d898cf338c629cf57040639323c1c78327ce1382626c03d1a5d312e7678d610452393a624c03b1a35311e74e8e4303ee3caa61fc1fb0402384a606c1f31d89201e4038d2e95a32b446064c3d846a4eb261acc35194d30ee022865491d723ac97489e293ef124c4fb4c35844e3312619d1e30cf130be11a822f192530b64b8816317f9309e6a9822d046638c247fc8ff1a71309626484d50c492f6e5ed883a9847089c7764c21844e3b4260fc4810959307640a802701e605324e3cc01138e26e418589d69837158c0dc48fd91fa39fa60ccc71192e08dc6734c178466358a60ac2371cf9304e9ca8ef4846308140ff8ef51a7a08c47174c0f9cfa08146504c0d90fa0b8ca1f4c0ba716302c118939e981734bc1158d48980f3d4ca4b8e4a980b074441990ee938f0bf418b89c698030c54190830915dd2ffe033884a97fb2ff4588830b15c51af637f86bc97fb0c5c17e8af697f70c3c18d831d13ad2fe62f982b497ef21f42318a9a97eb2ddc1664bed96ee43f25f4c0490a0103360d581b5019a05440a6804100ed2f9e2b384e097cb023c1114be389f22f0a5edc045029d1996378866497b313cc27b93411d192f5e370862a93e72e047024833823e20ca007c00f094212544f94bd58dc61b6433d4bd38a264f9a5e8c8450ced2f367ce8fc2979712849834bc38aaa16525e0c52109c12efe27f920d0b292ef637290a6977702744d4400d801a0daa1f9d29107e52ee65bb81b89767224c33c4bb180ba07c25d4cba918ea0dfc9924b699ca22da46e94baf8dfa1a025d5c36d03e12ea66b28d6d06f231ca5d3c41f08463bca5d2c41f08463a1a5d0c41f11492e76452842321b1155e2ab869d09c12e6e8c2864709c123e65cc93708537519447c829b1d01221e4438d6506ea35b2443c37b110d2e665cc8e5506ea39725ccc37b06de399a4bcc493093a2cca44ec89d092612544bc4b9590ae21825c9c09d13f12e4620684231af92e3e3728b8d81fa429a5c4cd1f1a52102c6904b87970e107c2108f2e970f3ca42118f5a970b10746e74b83884610847bf4b818832106c20a8f8a96ff216c1b44b7996f2378464683731bd52de65bc837f06e232225bccc8706f2375a5bbc6490c8a13825b8c22309b60a1a2b0c56103712da614b8f0496cf390c72783711c89209e0e5882696cb39f472c83711cc52d866508e7d06fe39625afce591b3e107c73d4b51835606d44668148889316b441290b90445018e0318448953f274c1848aea953b3e948958cf506e233fa053ccbd153a029c65f4a9d86e20dcc6614a9788720d9a543c3711e7129c697489d894cb211433c4a53813a27224fdc13d028606da4f4c9e90dba07024f8c4b3058e155427049e98c3e279e37e86bc93cb07c44258135036d277636e86d50cf125c64ee89711391277618b831513c506260c48183036d27064e08317062a27ba4e0cb270642)))) (q (q (ReplayFast.packedGroup 6 0x3341328073118a3cdc37e93b0819b00742e789c7019908860a7907f1fba072c08e81510c22406c90f40c7a16201e40a780890cfa32441228c0f21164d3483f80c704ca4ad403990a51fc23cdc09782f90dfa271c99b845904f9031e85880790112324412281e921164d341ee870324da1a0479b863f234a08c406380cda4da18fc607845f08b2294203cc08900f215a427c85cd21023df429f88cf1f66503203cd0b120fe44bc03c40c7945a285452082d705861e4a03cc14f21620074044907f01de50a40638247049201e40e589ab023604740a888150442087404391a7019a09943be91d721c612ac39988851fa9033638185390a6e213c84a867a80f302240a790b1018e47ec03c40c7818e0f745a0825e818f0994066910480f3446c0a780892162031ca1480ef003a41fc82880d307ba01cc85281d10efa04bc09490ad00f20a0c3998c4b106728b4188898a80f332dc077814f051220cc03c821d18da4cda88dc14f011242c487180c7808a446c1ee807303a2031c5a0912ca23709940668577220b171c12850e3a20a183a858d425011142b6289800c996329144c58a3f227e28f2636c765215a1e7475681f318d9312e3b290ad1d5a0a349f04b4197aa13ec9684089829e2d045f48b410112312c09690a52929312ea188c0f14ae41fca1880892266092c607862f22a22d041228cb122360f7446284d52762027c84d8c4b21c642c288dc089292a2d02658c3bb168350c46079133048a2d0488d8a56968350c46078a570112454c09690a504ca44cc0f68fdd2862303c1228231196231145a08b65014e08ac54e51579bae2c3c1708a8aa2a750c46078a5720fe50c404491330496303c3179151048a455c8a95151935645428abc0e50461454e0449133048a50c4118862f181e46940f8851d234645468a48f2116814526562845f1155022600e943103a61f240a8868f22660914317921f04b2022485493b08113303c6b2823117b6022480183dea26750c46485125a24a31c2897c515118a41426efcdd71bbe280a896c4af0c2944ae0f98cac8443088412851259ac2080c6974a1985c20b4c50c511b876a08c284bc5b32006034484b4c219c964594793441b9842371420d8f2ea21f183427040ef81de48a26a9cb77059d0d9692583651856146c1674d0d8b66443a658c3dd234a0f641b44c0f9aa6303c1008d0c984732c411a8c22996332c473f510f81a20942118c2311815438e32c865b21c50b2e5bb82ca9d5b07e41bb837d1d59097e30a870504be0cc2882ccb7220a08e463581f91a5544160f981ff046e31b2880c22f046a388287dc4e909de3d7287bc4fb0cd219bc30f8bc29843105c20c8dd48abf157c2b181dc982f3084728460f8c1e305c728502783620942625cc4b204e080c69790ef845a3882875c0fb050d439e5ef86fd0c3e22da30ac61504c9438e74581ff1a2d185606f82508c1f08d4a0944c18c2a13043074d0d83fe343286fd48d04c9436e3a08fd4a1b3165c56a4e2ba24a4f1a658c22f1c5503be65880eea1ab36a40fa8c84a19f33a4864d3751ca508c611880d4a12b19bc3349094a183179c3598884a1734084317844b089a147490f50b78c7e49b2856cd59213b0df41b78cdaa12b09b43708884a1271904936508189f619bc33492d10a7e06e428a9001196d419e38290669943338c3538ce681df03bc650507d992e08d4673507b81fe0bda833c70304c9416e14e82a11d01414e07d8284a0a317541325027992e08cc638501d860a0c7c58149f7893e12744fb4fcfa03a2bb41868b389d8b0d047628a8e86270c4c588831f139103ae07580ed1e1d37c6320902691173f3c4458415295d222e7e794b1111537766ee8df1080a37ea4f9c9f31701362e1198d8a982b30547e15027904a409a7b1c4db1ec5413e5878531161940ae7c38bc51d053e067c08bc51cf93d9e8158f6723fe2c9a189c3130622278a77acef506d5410659b8495165d40e6588849516153cee8ed8f3b154923fe249849d16a523f647e823911fd40ce3768c42a05748147b35029a6aa4d42200c401083636725e0c82504a208545bb8bc08b0f164c2c38264984f4e5461350279ffe09b25e8c57f17a139667308e590802395a40ec0fb103927064e08a5914620c644c7501da62e275277ad07710b52e860d78ef4973b05a42474a9f85522eb24e1c9c3153e4df25ccc5a50a4122965ce88a508422e825b2cb9916c9406e26484d528b13c8679092f4a02f291c2988a44a00f374472782971e05400627f85550d6216527ffc1ed0a493fa69938a8a9fcb1acc34b8fc791360efa754cea9238d3ece37e860c9f4b4bbc07dc0ff01f606da7cdc87d0a6a14c45504f198dfa19e22b0d1c51f363c622aec55d0ac13e8e76f91c69e6f1a045d5478386420c5454c45bf8b7e1e0a790cf211e560dbc79b4f2186ea0dec7904d1f807a347a7cec5350a662cd27cdd1c51806107c7e54f998dfa29926becd7d14591afe37e86be97a3163c5e84f979afe05d46fd4f95a14e13727c9c5630bf1120624083be9eff19044164f7d89a6132c29f4dfd9f0237f42118fc49ef7127c24e89e2989300dc6244d1f806a00e468f4f7780b6302233bc6dd0daa19da7b9c4051f653dbe18c8ae297a31bf45e84f67937a27bc18089cc9ec713342ca4f399f7a3dfc1b88f9892a7) (ReplayFast.packedGroup 6 0x23340a64bc7978e0aea633cc671bea34441008ca28d9b173436642a19fb20a8414e8e869fff33142598fd4939f273c1828ae69dc7461c7b949f180fa01fc7714811a1b60ab2224c81113e107360f0844880eb01d40e64bb3a3760ab24f9c45513e5222e22a888a945716c47ff4787846e1e1a18ec31d1455240604889008863078c21841318bd604c24f2c1df13c921ae37e886a86b30cdc1ac482390460bda4f8c6411765131e20384c6915f078c4f84851808a22ba345c68b10a13b7e76f924a98eb05bc63a49f793ee49d2846c24519212dee2cc859b0f792d6e3658697233a2d6a4facb7b13fa12544fa4cc5855a44e47ea4cbf997e33126b9c17b02f2347265ec07d23ea423410649b99096064a181c31b191a0c0c4dc4983942212844c147839ae61e0c65e431d861e0c0c18e8aee96f7128424b8b7aa0f70a0c83d82808f071e0c6b9521781ee485a90ccfd71e5d485e89c91a104fd485662e8264812b02541665213931226543f4891aa1df08cc8774fcb9f0e3eec7e583caa423105c9b5509b90de06e2734c5b301a239a207fc283050203fc84d4cb5991a29e465a8a029dab1d0489c812d10310ab6156829d05420a7c6d342ad9daa394c1568d96a317071c4a05079838e4aaa2abc55705ed33b6676907882cf0a0c0b3828097d7361469d820318f1255e17182db129924ae07d827e923f4c4c48f895705fe24aa267c059099d2a065408beb152129be53c8a9314de1be45484929925225923aad18b0eaa39842738e5ca41b071c98a501d968a14c45a3418d8f2e0632666c3711999213642691a28c731b3c89344378c7210da4e2d01d13fa0c1c4e25195838612f2696c01d232a24f23dcd00d1a6a1ee46965205806200ec6404b4396862d228ffc2891e7547e60b784aca3ef02a4058802694f729ec54582ff133d47be5478ae5060a27327b7c1b103560632734c2ed293606da2acc5591cd23dbc172830d0ab120065868b570632277a331cb59063e27821a1c34323de2004331434390020d0c8f74b7d8de61bb437b8b7c90db032c43651f385f626ea8edc0fb0339476636c85208a9f1b5c2a751d7a2a20f7a8ead1f303cd3ae69a383ff082e3ae40fa8e78992b38fc70781fd1929473e22f8ec4a39b061c0c081b6a38b0c3457151bf8c5e09345dc51b39ee617c28d0c5f323790bb60db82ed20a5466e0ba8d84a3171d5427a84eb1f1d3ed612093b69f0f3e1c8c58fb49f97080c6764fbba0f23e1c1018f749ef31b9485743cb9f763de21e3c3c707953ed69ec8e609ef33de42038f8e9cd339a45884f879d0e4f5c72d4f759f963e1c2058fb499db4de4676840719ed3dce55a8495155d2bfe9dc8b2705f62bfa1e3c3c71ee610747ba4f73878e3dcc7c251878926127455d47dd8fba4cb25a1c495168542660e590989f6f1b5c8c345f18fde2a3a179d271236a0bca1e5d26507963e2c1ff8fb685e70bcc17885f12499465e29885b8803f0e9400f4279803a09e41788825204d3ace7308cf703ea3aca8cac19302c220a284cc19521321d028c5c41d080a39e23eec7dd0b7146268da8c3920c93e7e0058f9e9c4f47d4052807f1c4d461e36e86e31735460e22f8a8ea2eb03ec141516f874a454668690f98c5e400a7bac4071ee9237646e91fc92ab31ac1028d3c9253255417f89289edb07ac7b64fa784e2057436e82f29edb04b438b90b2949f293c5178301144136ee6dd85709beb07fc1028e829bc30c241908af69ae343e46fa840b1bc134066808fa71eda0de47c74d67811e1e6a437c56305d621bc0ce4b91a2a221c25c4cb891722359c6b8516b88ce01e24dbc467029d26c64d882e305ae26da866c5c904a12ffe5ff81928d231a44434465d8de64334379865ca2cf022c4fd5153a2a604748a8516196ee428a8a9c11d10e112fe8b384bea2a302c4054912f902a42ca896c49f0c9d228604588a0a22300548884a19943221f416d89fe95bf0b841698adea23b02cc0558814a23704f45fec6e7232d236e46d8c9686672ff45168a1f06022922131c9711af9008e199802304c5208621d882097ff3f6c5ff4e559896338472a8f26a20b2a74053822b0ccd2e562ec801d0b4616945ca510183220ee40c650e38716400a529ca5312b142f69308f610d563d622dfc2eb0b7d088631e8220986b262c1868a1e985f30bc61a4bf997f231b2858c54d1f6539561b98f32970f0c4c72a4b85970e37145c28dd49837306c5db50a5a64e24c2199cf2b066633626ddd04b069502560da8094852b0a541568dba96070c24581509d86420c2c4e25081806200f464b4c17a202305a82dd0bd05e609dc17b8027035e06c4033501b9e5633641018e429f9f17546484e9da89a4f2a5e9cbd309c2213474e4fb389e248940f34eef99d20abc6424ea79c6a0a3c7304ceb99d60a941478c9499d7335c1468ca8996f3bdc72182991e5d31b615a92130575312e84e8ea719b1294698b8fce918b14cc53345bf8ac61a8a223c44717190d966c0836482db04bc5cd85bf0dc605b49d0484f96ee1cce0f690a28e1b3bbc132468f80921952308d05b0e19173e1c08cea85f3074c34742c3825e31149f381f084fb509413242218dba18ec5f340cd83c2011404388150855031e5628c0a811306ac88e4079811241fc85880790cfa4d348458c91048a088406382f7266e)) (q (ReplayFast.packedGroup 6 0x33ca047c255011d1d663ac82dd05a62b223f6c89b25711f864a989e10a62277a3cec3f7056d1e6e9ab8dab03e640a23c3cdaf1d6e10347584711a7024072047c0e7011d1be60e48b9e8bc7178c22246018622281a2abd2a5210e2842240c49f093a2662047c0e5011d109e35b86b32935054e5ec8152873b2c1c5a38b450c022cea1c6ca1b05b629aa1b1c1df00ca009a062c99f140a0c5454540a1803a155a047c0c50142037c1ee808f014203141b1855b281a0e941db8b5b0766078406f81d102924ccc09786730f120964452804b1072087415d8a2286c7031405080df07ba0d8c047c38d0cda19d47be89fb0492023c3cd81b8871b0f742a14363818a02840e893330ce619b433a81d1266650940e8901103c2097c1d8804b1072092410e909b056e0ab465a425f8d860aec3c141d59e5214a46e740c5a11a02861ee80a1018a05563398542818b028406f83dd018a03241ee9233076e074400e90a90d621ad427f933308ce04f45cb80f313f615148218445266e1e1c233862f08720d8c68686612499032627f86710cd640045e18555003a1fca062c0a101be03144fd83db018e2e5c1188155020e17dc06980c903aa28fc4c58a4909460c3463391f9143d075654e80231752029c333807d0a9a318c100879d03fe0a343888cd501ab0b945f040c981a6115411883dd0d4a032451f8a45131628f489f81c3093e1bdc29e88c51196319c21387f70f5e11942528037206a1ea45208a43071a11d2064ce5f1d51031e1ed8d81192103161ee80a103a240440a4933308aa037c064801d018e012c41c81d104620524095839d018a3244a1e941d04b20a247568d7c819304bc3178c2b07a6097a063c1d1029204bc094921d2196034c1d883a107b6122461580c504623244a1e941d04b20a2489487e11af903160e893332196404430f8fa527a208c412c9011029204bc37c937a8143037c41a89fb07ba031405091fb0a86217427c80c7049a15cc1ed8901090249ca063c3dd0a8611948a7885d09f247ec29180df13f60744079813d08aa075412685730d2e1a640b880c9200647d4613849126fa49fc37b87b50fa216f42ce8a2f131a0bfc51040a1818a20d41ee80d3018e0ecc06a83b71ec648941d287ed08ca27748579291102602847e58a3e902748dc4758cbe8fdb03141ee80c7244a0f6c1d980d30fda231465880a18eaa2ea405392290cce01f463191d501411fb606280c701aa48941db88350766037c4fd9237197e23ac0b789ba81ab031c06a86fd0cf20edc2a740d5818e0ecc06281d107b603523c3c023246e358a06ac46703be36042c6857d1f6e2ae485482f31f464cdc46e82b52475031e1ed83dd018a360406380d301aa35d41188a3f148a262c51e913f118a509413140d5818a3604063883501be0744069804907620e8432a8ffd0512133406a846513ba08c4857929113e2292451f898b1482202c52140d583a220d406f80490caa0a247fe80c707ba034c61388c51f5203543c386ad24ca29623c3d01303fe345206ace4f1ac23d743c38f40818f031406f883507b627ec6c080d503be11540698d750a0a1fb423380c7088a2fac1388c5d266d1fb637e886113ba299435d83a30acd031e62e80c71c6103561d886c2818f035406340c581be20d44fd813d07ba49a49388c910a863df44098465281a34341ee854303a2501c06292730fda3014a128782a4e712b48fa5271906a47ec648526ba49650a4233526998ba0f7430a86df1d8221842e089e6a4bb0b741698a129d83150c6484835857607440a48ec124ba204c1d983a5106949760e8933302920f74430925d0e0a1bf430a93b1287949760e8933313ba21840a4812b01be3cdc1284ec183a24ccc1ee9425029204ac808925d0dbe27749ea8614916713244594ea98cce318c76046f9991a4d7c37c4b718d422dc21b1c01906c60e940b88817090d2fae754844493e30ec41d0848722521f865f58fa913e21f847328379194538c67188deaa4cb127c4cc4b7189160e8c2474835809620d207dc08f01f60ba45b8526181f60ba40ce525d93ce1e0a926c46716fe48f67db84529d5b2ea433380a70fb22a72659d0a30dae0cc2657d2f3139120ce419830f0636272261ac12f029926ee61a8de113c60c2c4dd4c35986a29223b2c0ef0eca312c75681f327c232bc6568cb3051a4faa80bc1f31d61231680b8535118948ee0119237143135d633380a717522a749148d74a46f199c0538229175148a60118667054a3402912c0650a3e0f6c1b4521f943a0c144c451f587ba0f6c1df8f7d28d1476664c83811cb946368a782511a1a4b9a760ca9d175246340534dad8dba1b548004303860632d2609cf571ba205dc6b048f19d824e6a06acc1301aa0de447849fd9b5a0c5c18a89fca3773d5c67183791e693ea66c28e831f921e1c7d448e791ce2a2a827d3271f3b3e748274b4f847234f24facb4f13e93b0674181f31d81427697689d4820b06d4082886c9607427458189fca33b1bb425e4bfb92c212544b34bcb97964b8a49dc43911491be65198a13146a1be450e478397f61e0a1fece7507fa327a49ac935092a24ea8c3c09d13f910262048f249e5f3cbc14c8ef68fe7215c42287f2812b190404a4d9d87fe367286dc6d723b13f664578bec9eeb211474243cb87963dd2743c1ab036a) (q (ReplayFast.packedGroup 6 0x3aba2fdc5fb0c0e1c6253ac6f308c601bc61b4a73a1164d3479b46aba0be1d243948743201e00d42a5807f072a451405284691791112e7db844a835706ac0da814c89831aac2604a6d8a8643a47e74a2181ce4ea23ffce410ffe3a6c0f98f068fff28845398f1d0ffe095c89190ff0a8528865108cd68fff3c1c1228ec91442335c02c87ff1e3e29b482247ff94e63c7489180e70a2a173487a82650fc61ffa51dc143147529ce72082011e0d29b6720803f008235546e182a30fb128f60318117222128ee031911a944339040ff8f06943b14542e6934a8ea3144c7fa472580fa1d44392904921220294186923e812302444924997932e345c67b837b1a1d265e4cb837d06fe3f124cbcf8f07023e1245bc4fb0ce62654a004197837217e48a08196852b0a549728dd491231a548af4077816e01da37ccdc91df60a5c723407780ee2e5c9d34269816e09a22afc23b04a10b4e36b88b684d309a427d93a684d317542a1859304d2090c03b801d042a09141238249042621141368513274e26547ef8067105109a603b804101ce09a4361818703021b6a134c5d500ee039c37e903b0486265c00e861f23ba19cc33486170abe4224a4684e10276143c28a890f2362265444886f904d21d6416e82d315862b344a68de9159509a64318a1d160e2b945648b1f08b209a477f4a1d94424c9c22c8a1c94430bec57c4a1d85f62bc237cd48d0df2218c547894515622ab454d84590fd11be63ac899905ae29b453986f914e9266653c918b15262e7c54847358d6e1acc30f8734932f13f405b8adb00ed265635b86b30dc2443a1aec77906b9264e645902903ea36aa4c8d18d2005038e01f80e30db50d3e45c834e8d77030c0db4693a3ba430c34986ba931f277435d498d86ca471a4c5cab50642268a4c4c0630ba2132403c83a507be23c40e9900324124ea4097898780820532478c0632929196e9cd8e1911e11966a23865b0cb23a2a4c2d0a7078d246e68683de8f2704ec38b47638ec610646ce47639cae100c6cc448b8e3a122c8d545a782ae43c222ec45d131d168e031826488bb117422f898a88bb169c4ca845d04b6262222ec5a3130a018c48d81c708ba26648ce87bb0ed61e4a2d1c45d0ec6261c4cb86410b45261e3b1898900c6246c0e3845d1332467440dc7bb0ed6505a3b1c5a705f2265222ec5a7132a1bfc22e909f131111763b187a3264e1ebc17187a908ba265a3b1c98518ba262416b93268b4f1d8c2d3899700c6246c0e3928b0f761daca0b8c5d13111d8e4cc85a7132e018c48d85312786180c4c745a780c6246c0e3928b0f5e1ea42da85a7130a50944c482d72425169e320845d284a168a22ed0ff08ba2ebc34c8697131e261c4c991b5092643cca2289908b4726244cc8783060205744c3445d88ba17244ca445d8b46265c4c585970dc64cbc3ed87b70ec6018c48d85a708ba2f3c4c88353234611549e345a390362874248898d132a28842d285a30dbe1b8c42b85c327892636031891b038e262c36c85970dc6206c51d898f08be2b54291867f0cf2119441f8991226a263251dca1d144312044c74a1d80c6246c4c585970b52265429992888b4f26342d389950b2e071c7d0898a898f142c26349fd9e52459472643ed806e0fb48bc48b99a3e3122441ca6314d645344cb487b89f621ea431cfe31e523d1c1ff8f4e8f973fac06b478983c2205435f47278236045c0f080271096459a35fc2230b7f1c1c40c44d992da02744f0443d9172237203bc4ab0329006e00a801b00ed0f6e1be83da820b06c408243db86de33f21cec6a709821f2c80a4363a3923e5a181c6d10e4d09663538b4883a327f459c832113a905869938a3881bf4af451b40c9860a0c4450e40c7991a0c0c90f8cb4818710f45c640af896616fc0dc408f9bb628ea03ac6731071018e04780af00c501ce414814c80c7039c1ee80630a861df404781d1284a037c06192b500ea053c0a8807320b247ec7ef91e727aa2e342558885198a03bc51087591896220a061c0df07ba018c04788710236045c8fd813d13f62ea40b0816509b214fc27c91f480c7039c07280c3011e018c1d881d100e634b2061cb5b011e04740318adb099a046c08b84d101863b541d88b9717d227ec0b28fd50d862f62031c08f16b604740e880c701920964039815120b20dac0318a3d116509660478b5b0236045c06480df13f605841b18c9081932cec063808f16b6045c08d811d03a20f7409e8ba901be27ec40c801d17fe095412c80c9049a0f6c1df89010bf1096600e816508aa18a4a4682451eda48ec5688e311fd2289465f40c79676031c0478b5b0236047408b83db01be1afc09e881910c611945d4845507ba09645688023209e0e747958f5f083a3d5a35fc08f16b6046c08b813d1752074423380df13f620640b287890d7e288e8a78c908d7f277435f808f279a007408d811d03a22ffc12a8f6d17663b8c7dd8a2297b33b8c6334ba99d1e47325adc871011d2d1e6e58f44811f039c0478b3b84aa01e253dc67d28be18b2510c0ef289a288475c81ff2255299644286b303b928f6a2f941c9443484472c485b90b60daa50dc37d06f632924f8ca9b151e2ab44a9c459264d232e53d8caf062247ca41cd433226120d667681ff1f0d204e8708664886f477c6194127824e10da3f9c20103fe) (ReplayFast.packedGroup 6 0x784310827303964474045811d039a05347c9822284e709cc0318087233246b40a786710cd6188430c81e1104a426c159483d80c6021c314941d284211245db808b233246948d6814f0ce207c47e7909f04c91fd620f8dda8f9b06d497e40ff81fe410a34dc0132011112622486410d363c6430e90ff0bd60074a14945f08ca453c6f84449889209cca1282fc8f7350942d1469ba84a37d22b8c0411fe51126139942501161e0a139d42504e619042d18703256604b4a148063003a0aec30f8621103e1a04224926d029e173444b905500b2133c3b6855d0d3e4ae2224d42903da43fc23286410b4650a48a78273057619cc22a8703003a4acc310881f0d02187c2da815d089222bc2a3855d0ac6092c1eb869b1b3e00a48a7828900c605cc77980b300d2133c6138a4f0ae224cc8198a488ae3397c3e692450ae23ecc3dc87c68f9b397c65e92470ae23ecc3e687291c4d1a6e096801d1b3e3bcc02c843284e719042d1870321fe09cc0ae92b3285200745f0811f023a19e433d91070fea14e441e91fb147627ec40f83ab0aba1554a4d869b2571367e4e3845d011f367c0474df9828211c26fac06320a10c0e7d0852f060537be30d862309c1316e4508c1c8867072c2194017825a005a615ca07093e124c22e8c5b14151dee0218a208ec3018c0a386da8ebf0e5c1eb4417882e10642e5432382ee30aa173c2390ef5083e173829109e21ab42a683230ebe1d848068747041e00040f34c57847a315a6f6d0991fe537a61218daa9bcb13bc1a54ddd845648c26edc41d0b9537561dc82429b57039c13e8542906719cc03c40c5906603126c7cd8f046608e47464d8f9a8208d46c74d95853a0a2c14f8d9489b323143f0809d1b56136232cc65928a6392a389cadb099a47aa19cc33900fe1c4a6e5c6a92289370e2f491ea822b06c40b281149b7f1acc35b836c9b7b201c85d91248d9b13fc366881f0bf136de21c921c9b4b13141a584e91c9d203e4078da89b27364c11a82271b6d364e6d2822f1b2535d66ba8eda9b7705e48cd439d89da0e726dcc06327523b8436d4b8397022e0c4f9841f1f8136c6277826e9b5714c44b54da785ce0c9a6cec01b07f135f611a8da29aeb08d41178e229ae731ac11c8ca69abf2b4c0918af28e3f1bc438f4d5589aa4acc0f84d4780862eba696c4e1102e15543604d2983c22092687c4ef20b9169e24c85a6932303444c84cb383a632ca437c6d510dd111e0d48446819b018c06648b9868a22e267ec01d0dfe389267bc1c900c641e266bc01d20b5330627d9094978300745e0413189f604c265fc1df237d20864108bbc996313bc6dd4bd78a062f5a657c6b11fc921ae34b886a85db17cc176486f8dbe21ba223c1b5088d314e4458ddc892b37d462944738d0a12542394c8f90ae4f12646c365188926e600e81cb1371322e0248fee989735cc6af81751b9d2e6e69e822d1c5d16362c6881717352966a388ffc8903117424084a114b1312637986fb161d30fe80b8e5c986f08ac7694c339aee0aea2b3d08b269a159a615c03306961ddc39c83ed021b002c0864c05879a418a2e5cdd50b96323c0ff8da697ff11948a74be388d622225e4c4eb201e1f1c299905c8da700fc9d445cb8b9638243698da6975f0164822485980864112369c2011ba9172e2e591df1bc9172e5d785d50a861df4073801b1c021b4c07385cb2752369c705803f179234a2369c3451bda17841b790a71bf221643694baf8baa150c3be80e700360d142328dd5214e1fac1ef9003074a0e9c1d18e0b1a52229462f876f201a31446dc8245175e36c25ecc3a320052f2670080e7046e4fdc6f28bc91c1242847d883c11bde49643c6874b055a2eb25e4c37b098a07dc3b78db1201e3604a1c83c124b237ba5d7c1f31b4d1c3e14687fe809f013c38791ec97531114457924a96ef065422e4b5b89fe019428f836b087e0da40ef86710aaa13842f385b323092cee0da82cd1761017e8a78d0d00be463257cc20503fe4eba578cedd19820dcc76b4acd959a48647ad4acd959a3d1c2058f28959b3f5c2038f2484170b9c1054acba07e41c2448c5ad112129e6381867a90eb463c99d826c907719cc43d48278a762ed436c88ba8a774334132431da8060d0c253819484df00dc137427b89f24ec413d853a8323072c0c842fd863a209c54c8a1105fa2a22413c6a51c1a0c2c18b8a788ec71d8ca2d421d82c61b6c01f910a832305340c894ac842f1d8c151828d1b7a0ffc6df4191803a44720c7c4ab0321022e04588748317417403f91768117046c08b818f02c6072c0c5818d0116184c0418fda8117022c0c7811d1fba2b32045c1cb02c6063c08b811b031a062c043808b042e209c03c418d803a11c441d418b823a063c5658acd0316046c08e811702c6072c00e8707043a063441d4acd82c6485c1784acb8236045c0b181cb0e0e237a13dc6750cda2f8a0c7cacb07b2058c0e58063003a063c0688d0d13f612c4108911d113209920c7cacb031e058c0e5801d21f243fc46f827b10da046c059910a9597058c03183df10ea051408b811b13f61fd47e7487590ea0ee4a544ac9987e311a0c7c16303960e9c1d1818f022e046c38389fa958733a414c8cc8955b07dc11a8aac82d305a41fc4aad8466351a54dd29705592a469278b768c0f115c1f18493033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x174448183b507720e9c5db805707ba01e461584e300f2115412293cd137217e402e82b30892324ca434c2b976e015c1ee9111234a28ec3b68465219648742448bd184e6319a5dbc3dd003a19e433e89dd0d9a190415f80110032095c02e912f017126e670c9147220a2e020e6c5d50bae19e402b81cd0b921b840dc84651f9e428c01f8145010626e4130876119260acc7e783dd00360ee41d380b7068631d450dc2730cb526e601f83dd235a006c3b68055104d082e2a6820a92f743140a5436788ca0d9a481c3d91b023f3c850927708ca240a4a4c5c90371240e93694671f9d23d650d91d8916f478c33e487598fa08d4635483380aa0f5a414c335066e3d92261c747098640da412c02f2685207e0e593328f4f42f4508473d8e7a1c8c90345d98f4e128424b897a8b4b114c1ea87cc80bb04f40a186e7003a28ec215805d1051144662083dd0ce613ec0a28f83245e006c41e85a50a2222cc48185d9050e0aca3e0c6730f82503ca1988b689e713cc9c14727810e46b2315d04b114d18063008a308c2b364c113840d1dd109b627d860d0a7d063e2f5826d0c461854142815f17c2072c0c7461582c6252413686230396091c46f8fa48a8b49ac8b9426d895601dc13685450329135e7f593c684db01dc2f5862b0bd630aa134c6b10d6a065c0dc85b300c623d20cbc6b9032e3ed42e8821b80c648520cbc5e509fe18ac03bc61d00ee1ac400e81970af221142e1419780c61bf430f80770d6207bc637801d0c3a065c5e890de83df185c30e81868327007440f4187803a209203bc08b0dfa185c30e861f291a135c03b819517421acc7b7801d00c6072c43894ad20a619ac0cb82cd1a520afc121853a80ef135c00e86170c3a1bf403b81870236064c35988250371064e0e5801d0dfa1b0443a89b903261a545f29072830f01dc00e861d0dba1b8c3358845231e061c0c08117023606349ae8dd9239901de26b801d0c3a090c0e58117023601dc3358845231e086c0c0818c80ef072c26b824304d201dc37e903b003a185c30e861f14f604f439388a11a5206e413686b30d2a07bc8bf8cfa89af007426b80b7030a05fc30a842d0f25185603c86731bbd135e26b84e3291a37ec072883289af2edca46801d0c2e187426b8dfb10660f744128614906720cc02b82649bf700745c844d7976e02dc070948d0956135c29d4bb7803a187411d8bb709a612ac43a4ddf80ae1ee26ecc13b027a01e2615c11d0396463c86284d7233e431c37390eb007e20b402c82ce944b28946154cb5839622843c44c6f83ba376209ac43102692e0e08d84329703377c5c0844924b92e065018ddf05ae11244ff49f39eb6393414c8f008feb27cc5c08b830fea37ea366c9dd1e6d01867bd8c6f1691015e12b86cd0d2a0f7400e861d102e015c30f861d003a1b3435983b5102e3f3c28f8cb50156431c0c2817f00c220a270cc0231be7305c6f54cb5a1161a6451d825b018a37cc65a46cd8c3a185c381801d103e06e42e883b9231d1afe35886cc80af00fc3b690310036015c83986bf234938361018c849c173cec9c28b869c1313ec37084e09c0319cca184df58ce629b26f6c2b10bd637b242bc66f110a430430688569be34b1c2fc92329bcf216c21f81b8990f1ae42fc8c868a8318342a0475189f61d42632c72b18c924563d682af122913b692c878d0e9613b411b93f48e2b1d2c38a4de58dca3de4861843b08fa06e26edc41d27f137060bd826e9af749647fc8d0e812300dc6f2408d811a0242176c6dd05da0b324cad3e5245e0074a0084fb22624ce44ca4d4586de0dec0f98eb496bb46447304aff98da0d0a56fc8390c5123ce57f8a8f14fe0c0455a440380722d721edc01d0e0e084c1ed429595be0a5214bc5cb0ffe100c14b8e78830700fc0c186da8ec708d41139246842f2d1c3b18217051a23cc6e04cf3803a046c09d843280e7072c00e81b500aa032c0394cef803a0f5402d843286ef0ddc67745cf848609921edc815036d0dde1bb837b07b50dde2e7837706ea33ca2e7c5cf1ed129e63be863b14f1179e334888509f619bc2f393fd0371162630f8bdf21ce233c2c4863d26952f6e01f8bda930f04bc0e58433130e4162345d2b31f4e1a2c0ae4a75838e29d26a1c2ff14fd34f63028f5e9a5b15bc893483990721bfc6ec4cfba31e14846964c479a720e0469e4c3f9d42350c6d48e9f02263a92403ccfb100d2b266238ac9187d34ae69581f304023b0a67dccfb03e608046a24083810602144924d2b9d1207ec70e4cfb9a7a07ec6954cbf807e060c3b049698d6618a24adc969147e02744ec453997e632fa1fac45500d225648ef801b028a051c09f94310cea19b433984650fd6257c4ae853912c20fd41f18d7b07b2256c1aa8cfb1bcd35ee24983e312b2258c3be927f0f661ebc0cf87a50f520d5412e90f312b625344a890ff290a39a229cc95d12be148c4ac801d0a72258c3be86f7214e229424884b50f661dfc6bd895b1a370e5c80145398a7214dc68d4b6b8dfe1a5c3064a4f80b61db24fbcb23063227aa41ed22f280109de1588ff2839b08ec0318087107a48ac0e6427393ee125c24f84a116d5073641e81cd178e09cc41e81cd246a2edc61284fb00c6021c8d68063234a0acc13881f1192109ce41e81cd246a2edc04380b30f1209dc15941cd810e) (ReplayFast.packedGroup 6 0x39c26791df2712478c07283b102260e843fd8081055e00cc11b87ad0e921ca41be8911240e108479f437d81020dbe0bb865a82270ec49c48e5123c6039404b91df0102393c72688f708421a9c1a884cd0226478c04b80e723be4e241b789ef13b2435c78c853513d90dbe9568d9c8227478c08980e7099e477c07283b1074202041be8f4708420dba1bec0810066025c07685db081e0df411b82af203e30fc0bb8c130a16348479f437d9c9a393c7088e4703b2131a1b7c097121a392411b8914822702048f180e527123d2c1d883a11eb23d0c08982af1ca10d1e01981770e79039615682bb07623d6c04083b5076606547b086c31225020604080e507623712072c08101ca0edc6e940e5810203941dc8d1c81cb02041a38c8506de039c2ea842b1f624e8c6e484fb0a9603921b7cd97047202046e8836f06e2371c1d18dc900fe152c5e4839307823604407436f9b2e08e401b84ef098a1dc44078725048a36ca1a3cd970cd202041a383a31b910d1e6cb85d504720074277807f0a9603941a3916507da0c7c1f7434781020df43e08dcc81cb365c2e582ad1b95020607284f3068e371c1d6836f190a02047d883be86df0d1c6e383ad06de039468e84eb1b2e312c0ca845d03ea23044698da8875b365c6e88e0d068e371c1d6808101ca13cc1df43ada872203a1b7c3471b8e039468e84f31b8a13ac04985b50ba217546e98dd106de0dec6e685d51ba2203c29a914f04b6095c232816086df32c4407854b287237221a3cd9709e637146e780e51a3a13ac1a385b50ba217546e98dd106e213143b890490f7d0d1e0728d1d09e637142758d97068e0dc41b78dd11b9a50c43398b85055a2f121a3c0e51a3a13ac2798dc50a1a32140738d970102459415683ad101e0d1c07288d2875b13cc6e28d97098a1dbc3bc84fb075914366e28d9706e6459410181f51ba236a442e84fb055913ce6cb850d0baa13ca286cdd111423832279c4fd10ba477c86a44eb9b2e08dc4818dd2868f03946258b7681cb0eec1a38d9701ca38046e88e0d09c6203a1a3c3b51b8a365c01e8dcf1ba6172c27987150eed03961a38dd11b2e03946e683b51b8a13ac1be836f190a1b4c6e344eb8baa150c6e78dc51b9a10446e992490ede1de41d684fb0b96233c9e28258875b175442e853f1b52144c6e3850d07820f7a1a3cdcf076a37146e684111ba613bc1bd83470ee241241d683a7283e37221d6cd97046a374a04fd22124ad020604f880f23be37146cb8295010236ca04fc3ad0b8213ac12685d1075a17043f181e913124fbc04f923293131ad491947e3875a36b402c8f3701ce419a2e0c0e72246173483a87e3049a419c34044998d6a06e2040c03d09ee0e941db83bb1b92373c68e807f0aa608a41068081197a1d4c24c877516e913ae1228db309d60eec68e44eb9b2e374427583b71b9e365c114807d271237145c28dc0875b0eb49c48dc4875b090468e823d1b6601f46cb80350b823744275822513120fb46d2916518961dbc18283ad201a420c6e449898b8237441b88dc71312203a2e0c0e70b16170446089b987be034400f4989849a0914317851f287a018c12b825300be161c2c0859113122ea4a22870893134adc5fa490384520a546d948a181ce133c4074881839e467a334c2031ba11576334855d1c1100c601b8031007a31aa20bc4171b692126424829d1ddd212664b8c3119011f2e28f806513c91afe28a84f9115d15e600e86bf1e3215e416946bf803a1734733454f80ee1b0a0cbd18f032e153a2c1c6b30d6e06e22bcc8490af2160c26a86bf1f311d6e10882648cf3069ca5545959d563d7a200ce9103ee3c0a178c3f724961c7214dc1fb1c3d0a562e8855b047a091c14a829b05e2165427f82bb056a27ec1748be485370a6c178c063047a3174a4a429b847a018ca4a82950ba209142ad82471ec616549d8888109fe0edc1d28cb303a633141ef9003088222840db822302de0a5e771865a852b08f403194950ba2156c4c48c5d0b2907963ab80590cf2448c85d81e518ba0aec612870514e507960e98757029a06d433c902f217613545c6851d099206bc891825b22ea29ec4598253048a0a6c3ad86c9052e079420082948537132426a8a7b11660a6c85482f12762308c500475780b21d5a14bc4550cf242ec26a824b03a640bc0e98b8d08aa19e415d875b22ea0a5c14a467983a645ca2b3c0490bd609dc15884ab285d10ae5ec83de884f0e841eb40dd80c6007409790592112053402d903101b908862138c1e822b2814552856f154101763e592a280af015c02e84e30b9200fc08a805707ba088400d88ba84431c0c1ee8727010e00fc00e8247019a022c60d866b1231045602b83b9076a240c2e8870307ba00742e48567007e40c43b680b9102a1784224942500aa1b0c04581cb085606dc8ed811502ca0ae445287590441159e02b805d80ba3f3a0c2c18510a10886a1591b2839b07ac7bf4057847617541d383b50ba21c0c02b8505044219e202bc261047617242ea80b7074e0ee41da89030ba2015c4dc85670cd607322b3c525003a159c5db83430d9609cc8e78f38976f00745c385678ace224a4dcc5d500ae0ed41d383b91206138c2e88e5f047602dc1128c6700c209cc0118a9d0cce029c23486ad040207fc4448d0280bb138c2ea85c90bae)) (q (ReplayFast.packedGroup 6 0x25433e80e7003a024c1e883cd0196159444b811d0c2609e62e593930569032e00e83d10b56094204ac01d0b56024c014861f0c420ac406581dd0cde02542e780550cc615743098485098e0bbc13c45cf8052411204ac66f0a2a217c891855d0129032e049801d0b56173c406805901960f5c4858d768197203402c8093003a032c6bb480d8126007440680cb019e35da406c621003a18642e785ab0a4a13841eb856504a1173e04980e7003a03d4014805b07aa519c93681410276316c00985ce81eb039c07a8093028a00a400e811910da16ac1d293a907ad1f8e3f18d6b006a396a3f1c03d101903d6073801b012600a400e886d074a1f8c33180f48fc705149a68bd509f623a2280c077024103d63098cf301ea0482268c4c909aa18f453d409391721f8c1d884d08073020404980391a5d1346414880f18d222e43f183a106a213348f191df13ba119494884d1099614042648c8f106606541394833906600e401a8d24906734ec0198da0905322e43f18c6923be115445c87e3116e31a2407cd2300723c123fcc0e70035109e00e842707bd140645c87e3005214023f1cd1f1a6200cc6cc41e583ca27ca3e7c66b0ce22f0a3e0d1af0422409a3d6c67328011e168778d49044e34ba104c2090f651cf651b83dd1261155e2ab91128e2b2e6c11382331aa1159e2b38dec8e1f2f1c3144511a69a14920aac51102a91b4e33886b72401116e88a867c83a307442318262802750940e98013035619e4880900508b5182e2578d8b1d1112be11a8b4e891b35f4703401385f2018c1ef81d306621b6424681510082004c1cdc6632089004e0e9848d02a2010417c801300c60f7c00e83d107360f341d18c1d00b212bc8c08253212d12be0e982f900c60f7ca1283cd06621b5c8d1845a891b0be403183df003a04bc257881507361232257c013284a182c22dc1b308b5123609781b505f2018c1ef81d306621b641eb914f035e42b409d8c9080270be403183df03a60cc436c86d5284a317400e83b907760e9c00986d3035e06d4095812f0276205488e848d095e02b422d8b730d8a3592369c1d302a21db4331c05b1065004e0098bda8c17046ca56457180c6136460e445ba84a0be42b8854304a6116c0e983310db231740319031235a0f7c068860b0856172c1eb801f0742326c79c912913ea3052305c2f9284a00140e983310dae03742a1914f1d7513661ef839b07ad109e436842688b715c4a1282f918ba116c12984d88c0b0c3416d8d5e89b3018c524845d148e24cc52288c514ae1284a0d86a92785116e0319031284a0be422d81d306621b5c62e801d044a26ec8d68e8709b210b48028c33044a06cc91988fc89b3018c81891ad0a8619e40b7811f11d612b49d491a3036635fc26c8fbc88b7509462e860b03a60cc436b82f9284a3174302806301ba116a302caa5133e0c841298a0488b7198c302831f1246276c3f089df08b64f0a331c2e1112a0012305c66310f9037609780dd08a115c612980788aa7053c00e94ad007e246224cc6731f0620f4a2b8b6b0a8511062898440877b0a5468643578d621262135c12d20d107961528d0a81df1b5c36e86e3237a1dca002c0ef19c209ac02c885901de338413580590eda00141ab826b077a09147668f5310ba3d447938e4b09ee00f46ae8c510ea640343ba87c7069614cc6ee400584d603bc6708f27000a392c01e80e7074a09141dd94951e7a3b346ae82290aa632f40b981e4877b17441ee8f2701de3384002826b1c9601642ea85d714e60ef4020803f0102301c91383d91b023c841618a471266483452043bd84d603bc5d78ce084d700140778ce11c961fe40ebc5d51b550016002826b1e9d00160eb823b1d9a09047a98e4b0d5a229c3e3900d000a392c0eb823b1d9a09047a988a70f9e1d2c0778ce109e208940f3828905520a440408eff016e15c2135c26b077a075a135c1d704763b341208f530a9a392c1128f270e2a09ac81a870f184109ae0778ce103ae03841ab86d309c61db479080550baa4b442af41e1855202020ebc1e103ae392c12287f883c3075c0f08e4b044a03bc670835701ce17548ef801b206221743be8f7d22c2150c96893a31e4e21341088247050e3bfc1488bc5214e2d1c74e88630c2604ec8e6947303b9075e7258d5d006a075c11280ef19c20d5c76680e7003a1cf47a885d523be006c42e853f0efa3df48b093a31e4e3a8c2838f33105213dc02987851ea609ac3a1876f0f8e417c924923f0512182c35288851ea909ae2a6807d201a1ef4385909104d60b941438efe8f0b0e948eb473d8a46090c0778ce127120edc7a790471e4e03bc67080591c9608940778ce1208a010404087258552315238ac03d1c9519a600d88ac81df01a43348f5106ae175442e80ee8e1f0a2414882a90d5a3bfc04092cf1e9d19a62918069181d14a62788f2c8813075429484088c1b45947658f2d0fb2355a2e5cd1b07bd15065618c968a1b14540ef8cc115bd06160c2824289e700f4902402d807600e401644eb8f0a4fa2263d0770c19131661490b2884315cc2a0410182024ac2207c27f23420a0a1f7c2a90556172a1d6c039046a0aa490d4393845642c2152c2a50e1d0df6144948083a3074452f411392ae044a157c465214d044e4b282d7129d03961da80e501ce133c8ef880681cb) (ReplayFast.packedGroup 6 0x50946ec81170236072c031801d0026317443f833108ce1c1c38b8f630dae209c4d5801902021f2c55c40eb81d60b3a2bec667053a008a2bdca9506022a122b2c1c9038e25922b0c3cd077d15768a7812f022e046c00e80651b0221b45c1430f86220c3c22e4555818229d21f8c4cd07e10df61be815c81930c6c064407380e60222047cc01011d14de2e690f684d309a40c74525807a2092280c5c5272d13e62bf889081f706c407d40c3836a030a223c5ed088d13d62af8264866f15f42c6404f866e013a1a7c345069d139e0b78b7089bb0074548448f854a3cba242cd2b0ff511c600e8d7688d71bf44c7442194ca44c20efc1df1ed90e4647a8b6081f7069c07d40c38352030a164c27105910db614d840708462b2219ec5d105db0db4176833c853716541c882010535101e0408407040207ec6c844079b4607cc6d7436d828a0bb41b682ad0576509417c8c5d21a23e6c9c483b707760a542b08715140d0bb61298063003a0db41768465080e0f7c1d2841b852a2642203c57b0b0a106a176c407028a0bb4040836d055a4e24112858b0a863e6c7278f2b244e3d7a176c591027e051c2038ad10b16164c2c08709003a354c125824d05da2ee220dc5d51ee9101e1b6802a873717e4312436d828a13fc1b686710d6a1c3a1b6c0e7003a055409f814506da13fc2e8839b0cd600942aa83df080e16cc37081b909c218b429083d5124a324c15944078b261ee21cdc0e7028e051427f870f0b2642a4a4a436786ce14921b6c4ff00c6101c1b6839b0ce219ac2e88bc28737101c031836d00b213fc1cd4407883613fc02c8407030e018c5ad858b1371106e02c84ff0b260e6a203c1df09aa0fc40f8436d80b21ac435a8bab06da007427f8c5d0e1a0fc626d85eb17d90e6e3148d550c490e466068e8a86fb192434543638492088c34a81b885df46dc0c78d8284db14e47e7425983a64cca114c875046635ca10bc13f028e091c49284b117ca132c2b1842083cb0074055418d800a106404040ab816e02ac48c81cb02fe28f40c640f5910e326a078c3bb07721b02075d0e50c8a1d02065c489090e06bc812409f9b0e08a4778404d86ca453c1af8ba8805f007400d90311bf100a61a182110485001e01485d523be19d43378007013e1fd437e80e70db20f7c0268705005e3b1204fc0e700521b6433a85d507be001c0268679005e1c1437e86d5074612b4247906723120c7204ac41b0009024ea148759198a17c2026c679035606b44d583a30fd60f5a003c02f0baa039c014866f0cea1c1437e86d70efa40c400d91df003a01040a08471000e411406e83a320c226140b188f2805f1754073802907be19bc33a87050dfa1b6436a86d70efa40c400d91df003a00bc0a084711aee047400380dd00b20e8c1cb898502e21f044e0402f81ce175401483df0cde19d438286fd0db21b548ef81ab0cf200bca2284dd0fd60f5c1d181ad20ce46bc7b3402f81ce00a42ea866f0efa40c400d801d214e178402d8c328053039c014802f0baa006c026862125a22174a1480930356004c1328251056608440ce40938baa1df4073801b0052013431093a3003a3df4449861f04da40c40a084711aee41cc17785cb0d4501360738029005e40c400d801d119e2f543409123009a050423882b503624984128404d857600a62ea80e707be00bc3be8f7d2062006c8ef801d005213ec13685e710ae4b4442e93a30d621a6403b886b285204c42f083bf284a16bc0b883d10c2636ac112804d1116378c10b90ed18a60d8c27880eb080501363ac8c4b13e226f417d89cc805300a402685d501ce0f7c0178f7d003600740d580f1119e2f5433d84c909f21a04483946707ae0e2c1d18397035a323c13981e5128a2ac455789a3156a06fc37b944a805301342ea80e707be00bc3be8007119e2f5433d83a5072e0b4c3409425198a3b8c014404d81ce1754017877d0036477c0268007111a0e8c4c2404d91523e52017c5d501ce0f7c2d980e70baa15cc01784650fd60f7c06880e7124a007c1778de8805f15cc07384650fd617541ef877d0ce63df401786a301a210ac00f86c2805f039c3f585ca8057051415d40298eb217c2003c041208a05140268b410cc5000e31e853717310006049802900622e5c014802b000235040178c7e800300ac1e080290062001c01780011a6e176c1d083b11a6a34ec20380028003001c7f8802f0056024c1e08029012a00c4000809f0cee311c69c8be91a7e0ec469d93c50826096204fc3b307421c4c69f8d351a66152c04f400780560f04014803118d613d41d983a1076231f463b8c79000e1a9c80787c710ea4052015c02b005200d465480930782025465284e700622fa41d88ca719461a9c1d08c9d1ae63fea04ad1fb0061000e001800108d60fc43cc8390806300c46318c99005634c2014c7f906fa039c065809501ea024c09d839b119e279c33e80290baa28848ef8a792782172c21589851ee61f8a1cdc09300520074436861302820df404a8501172e04843cb81651dc61f8a1bec0930052025407a839b0baa1df46d5824304220df428085e6873700a40658095012619f42808121019619f4a128093027602540148cef0116478c79d8f21053a2d92065c145012502560498145003a024c065890b012a01646bb40cb803a16ac014839a812b))) (q (q (ReplayFast.packedGroup 6 0x11fc0a38925085a1db412584850b5e201a013c07100761ce408580e90016043c20684190b161d2c3958107020239c47398e4902aa39d40f181fb1c2a01640b4822522f234dc01f80ad004d05a619e8e77048a38a4117917908ba32fc69b410182a6040419e81551e9608047dc4101975a08942f583451f5a378c90792430a6e3ebc100800480e300ec39c810b01d20024005810f0846162c3a5872b020e0d1420b8071067a05a4080902902a708d45d641018846105c19e8169032e054c82f8423067a05a41158225236a17d401d80e7065e11fc0808d890e4e2e9a197c3f708720cf40b48761007e0b7c2df4153a36a11a41fb84390bea108c19e8169068a054c5d28e6b08f639bc9f4900f0ede51241b88e8b055e50c20cbd1b5082e108c5d69179174a350423f803f0ec101c63a58739021e105c01d810b00161034211834500e22eb46548ba51cf211ec1fb91b51cde10e421d846908fa2d7472981f9040a387c74585150bba4d2c2e28e8c80e31d2c39c810f082e00ec0858009081a108c3908345044a065c6548ba51cf217d41fb91b5087210ec23e847f16ba01c40698e5303f2081470f8e8b0bba0994125824d0d760cbc0dc41978e961ce40878417081a108c2c581971a1207fc7a641978846078c08383450bea0fdc8da843b0b822e14674847d26ea080c7af85dd032e091461b8f608b8308040f981ff1a2e344c65c847d0bba065c68c822b048a331a0cbc19720e9105e20c84231d022eb41128079084610647408005068a041c5d682250832108c10081f31bfa3afc2e082451bfe08ac20b45c595964fa22dfc3f7085213bc6bc8d8d06e214242db835a8b5f08e48bc45ab81c21c9a2cac595199a33522cac37306fe3c322c6c35b0ef21dbca24458b883e043a2c2c019115915fe1d383d68af71744613457182ca129c14b456384223e9a0d6c01903591576587831913c1156e0e5801921a6154a29dc46116910f262ce86f7079112c621c93f123d101d627d80750e6a20ea251ca0310fa45f4502414b8032052a21ac5631acd0f6e90e879c86ab00640318668836f1c146b4416986aa3a3207ec1b701fa05a21aacf6106aa080416f8fcc86ab1db402c8ec703e63d8216fc5d506c50b66640842319510a066368280834b0a24408419b8a2643d20b7c955040207fc63d412181ee006409040df80c609940b78a5b14aa037c22e845700c624dca128a670c664a8c3d987af0f4a1ea40cd84a714c206942558a68834b0f8c22b849d0349066ea128a67003229540b78a5b11020a5c51381650336298206fc2d914d2295462e8173146e037ca1342d980c624dc0df8a5502de296c251845722e21ecc3da87a50fca1cb416f8a670c66180c6fb82d92046068c3fe42df8632509451b42d982de296c52a880b14c2115c3198435061a0f842738a2682df05bc52a82d908ba127c1aa83db146e1fbc2588a67267e0b7c17f8a17141a4b5451344b1889211945ef8a1705a228321edcc5d02dd0d5624f816f0c9618fc50b8a67267e317451b42d982de52342d1416f94d20b641aa82d908ba0c6451b831f141a05bca128a1705b6299a1aac45d14d229540318937038e291422f800508ca299c18f8cf9141a05bc50b42d9839600640318937038e04bc0a690b314aa115423280692532299c522805d0f6a025c39680db01762064513830710060f6c50b416f888a09c41868a2681bf28dc1878a0d1386037c22e816f146e4a4c16b8a1682df28dc37d8a45036205bc530849728821fbc3d987af0f4a1ea416c8a5b14aa117c303847504ba0d4c1c58a1725aa1b8c1aa83d714950b669508a1705b2299c257c6fd0c3e22a21edca0d14aa2e847b781cb2566112446f881914ce05940808a2714c2066c52d91c7148a0d4c46b433f85c614c419f832d0da2197a17ec165052f0064439421380322e420cbc82f0ae506161f0944483030fe4810417f90fa4c2443e931916710476981857a823712c449541178bd643aa033c7012075006600c825300ce095c00c406780ce157400c8117023604740e5801d0e0e05fc1268245030a04f4095857082ff019c2ae8063049a007a033c06700c6246c03380190ba21ba2033c197172e045c0e5801902360f6c0b294570302084c0bf8257047a007442581af042a1c1c17e811d077e4464033814506c6113432d81db159206cc208807711e5065e00c811b022e06040e583db02ca08f40d782fd023a1b0c2579115032e2ecc14b44af8396045c00c811b07b60604109817f02ca08f43618257003a212c0d782150e0e0bf408e83bf2232019c0cb8bb31dc6196c1b1c0070a8506061db8181023a045c8f880190236072c1ed824285fb00640b18117023604740e58707263a443446f869d22e9006608b811b1bb216fc00c409f91de027c11582371a9d065e8d490a2803337640e581170236006438381b68033046c0e5801d1096065c19886d700320bbe0f590a28033006408e8197284a18a443f816502fe06042ad8dd9022e046c8d38fd510fa3b8c1778c270c1e363c65a8657281e12bc7e442ef94321e9a0cbc2fd0033156c6ec811d022e046c0e58063003a523413287070e2e16a417786ff036e21448e6801902ca1b0c349819700ee20e41b1853b184e01645128c6685fb047417e455b8afe376408b811b0ab632d22bfc063292a) (ReplayFast.packedGroup 6 0x1dbc3bc84fb10ba32ac53688e90a7e19cc0ee8513000a336c44f85ff19be10a4241947880a70e8c66e85d509f6217465581d919b202443b7900f00fe4fa492c854b0ee241243bb872b0ef213bc01b8335171629b447480750a7e077403c85070a261a0c11287bd19b60fb492f8d0f1fda0f141e180530bfe055c0df86eb0e16049431b90be81db03b41a3425589ee14a2049c25501250a9e00e82bd03b909a626a84db099a25cc917421b854e31745b7821b13d609a418f8ab0854f09a4558821b13d60c44591426984d20a9c161426995ba0c9410d89eb02462bec134830d16dd0c961348b6f043627da134c2a704d20b0e5b6806312ea200c5a242a7854e509459142a7843627aca3084af16c62d144a982d704d30a9c56e421b80c625d41928b23038a086c5b786ef0586124425d87bb0ed60c5c52a826920590c9610d8b6f0032094c06f832511320c2c57d432584362dbc37682c30922018c4ba801d012e44740c480bb10550b0e00c82c31646094c440821b01be2bec1858b6e8587086c00c8b6f062e241452a421b89560064482821a854f018c62e8b230b460b0c1538b6d22fa2d12176c01921650b0e13489eb05c60b5c5b68add00c60c645b782a78c3e024c192426984a62c8c00e82e305ae2db456e82130ab650a419e810189c6234a003c00701a7018c4ae40078baa2c8c37b80d30a460f7c1328269139a001c80185cb07162c849c688690d9e4a3a003c5430b6603440038b0700de3df43be8b23038e22fc1a985132386040422a8459029e2c7ca22888d21861bf461c8f66800f001c01f8a210afd09a62ea8265016e0b7c00c8870849f03042ce86eb14ed08fe36386cf0b7908ae4d18493134d089e00c8c8a840b016c42d41fd818e1a643c141f5907e4afa0f1d1170f6a1cb40e3906b040a2e8a0eac849053a2d741538d9b06e63662049c1b1032e279c3618699119e12443be825307720d8c21583b10882144c2588243048a00945fc809308ca41841b540939326024a0d8cc5d0b0d065e00e815502d25234132821305da156a0b4c4ab0a9d055603b85d12831054e3ad8d0c821f006449e41019c1219bc89d40e983624402061d20920fe003204fc62f229e3b7c81040719062007a013c4f7046e417c201874900161ca48bc400980761ce408792410216108c20c840d01d200243ff802700e23c3c90e809f1c760014222820122463c5a04fc739021e00ec9208009083201c474a8e3b03e60012038c0270e72043c211803b248200243ff810b01d210342c5810702aa027c0388155067a48746db84290076030c20081f304023a62061c3451cbe38fc7078e3706e216dc2ff409f82aa03a404f85e9243a515c061843b020238f478d820111d9040623e847f028e24941278b3b09921b4a04fc15500e33c4c71c82011df9009e39c810f084600ec92080090ffe042c074840d0832162c04f80271e1e333c0388c411e26080c71c4071999e3a4c0fe8f130ce62652013c74b00761ce4920858b021e1064206810b01d2002421187ff013e17a401380710202483c24c936702a63252080c673192101c639c810f0076042c0748423248200243ff84190b16103404f945708fa009c0838071049a17e2038c5e928ae11f40138db7243a10ec0388595018611fc2528c25020243f45d889aa820327844f190fd1fce26cc5628cf719f101c603887ac804f33440138e3a813f3c546698f110bd24874a2b843b1c7a080c0fa8f1b1d2e1eb427d867321ba1a5c67e40718ce613ec67e90dc801300ec39c810b01d201c404f8107021e162c2068009020205a424c8c6682d30d1468290ab03fe0752080c09f00e217ac01d8739021603a4080921d28ae10ec23e816900ea1eb427d8cfc82d31d2c39c803b021603a40388009013e04040b49457020e12940cb90650bd6030c6db834503c63f9c4e38559175a199a0f1c0c325f5065ea2b85eb04e21294157862882d3515c4478245032d040604f800900e217ac39c810f081a1d2c0838101032e078c5d681690dba1b8c6438245046a18520f1c5eb193e39241028e7500ea1eb4339826904b626c20cbc1971921040608081970dea0ff20cbcfcf00e904062f582c702d2327c7248205020239d20b4c16919be08040808d0682d3080c0ff8f49020301d43d686b30bb9027e0048107029d009e0ff8004801301c401d8739021603a4004800b021e10642c5874b0e56041c1a2802728ae027c0808b5f175a05a411a82271f7e3bac11f83af0d9505a61198d7e8203515c90e85eb08fa04040cb816911fa18fc9074197975a45e469c416991fa31cc27f86b90b86315a080d21d007e040402c8a210585040690e8169285a515c23485eb020239b470b8e7d0a16065c8d193f32496223a0cbc4290c7e110c9078e6311f239fc275835a82d3038401f84fb144231148d188dd0c8e111c0d580871da206248d6410181c200fc90e8bad044a288462288dd234606ac39384470311027e39c80710076042c07480270bd6162c3a5815502022eb4112809f02d20384271843d18221c9a0b4c155067a05a4242905f100d05a619e8245184d027e19e865b09c6091404f410180e205541a2833d1cbe00ec39c810b01d2009c6db921d085200242c581011cca3a0c28483710b19040639c803b021603a4038802702aa0cf4a2b800b0e56)) (q (ReplayFast.packedGroup 6 0x2bca164c0630116065c579830116ad09ae04882e316a90996158862305990606562818100c602442a18265192207ac0f682451f4e04b417692b3003a21542ac8243016a02b41dc918f10590606031801d01222b140349031059207ac2718471030209ac00b833d11a60992135c063012209ac5878959161a2c141b6912084d72b1421494b508290606068806320622b1416481eb08e2133c0f692b30122007420c92a1030209ac7ce8b0f12b22c3473d8423a78617dc15d426b885e108c13582ff0851108e4928165084d060656292b3059207b403184cf08324a8432585b301a240c40f5847109c6007404885e3030209ac22a8439087e150c7ce8b0f12b22c345838d712785060656292a100c6006c81892b302e224940c044198b66034403180910a86007456285a12006106400f83991f3a2c3c4ac92df161a13848f093c285932b14959812d00c602442a190a30592167c371826507be03446868bc109ea08f4215924f276e1562048cac522ae108c048924b0c964a8421d8ef30b52138c21fc2e322ae10bc18093b725f2160c5ac443b88462b148ab80912542109a20ac2ff085d0246048806918920f742118415036610ec62183d9167910ee17184228123108c562812d22ae0bb499a82e3012215749498b58885f0b8c57a442985c62782211cb0f158a31241ec8365160a108c22a8c4525bd108e1ee89590182071c09684bd18861ed4034872d05da0364529842184ae28b220cc3d9158a04b421080632062455c20c82c900b211c4a5a4419958a1064031842b0846109e17180908847018c00c890504c910860318ac522ae10641ec9133003a07ac2d980d109b235dc4db441986ca16848a783d91d811056171896c881301a422a805c87ef006426243f380324ab21b6c1bf038a2722149ccf125b60dfc21742778032207a102c1b9087e0812135c073130d05264a38bbb01bd04166ca808105520a4c71940af801a050c057400d87620ecc1d0800d00322e5c057846515b647ec0a284cd13ba11ac9488bd0815f2e5c024845a801b0fcc03183a107be0034057810523c61022082c465019e453c0a484411921033e03183df0742400a057c46507620074470804306a2478c8ef8105099a0db2006c0af003201247f991fb15b651c423280f7099a0abc13b89dd255e13241d8806307420f7c2138487229e0034a148414815f0fcc1d88063003a11941fb83df0742033c700866b0ce2140c2f591e30292404413588310832070405791508833432c2444415a7264542067c0cf00c60f7c20483a108ca05248658415215a14041eb441580c60f7c095886107ae0dac26a82bb04d510261d0846506a2477c43084c907ae198c1b540cf80c60f7c06781b510b205221f9c14f23be22da1b6c9dd07e50b660f68fd8846f0ee436542338366119c00241f9846e1aaa073cb8903f20be407341f9846640a2073cb8126ad025604a836d0f3650c47e783dd0e06006c45485c7177902561b6879b082a02540fc80e708120b640f98cad0846320a16cc2d91931039e3be80e70036105c853863f2346293c1b1440983f2102475941f983fe07e462c440985b2100e0f98cb8812b0db43cd84150efa020404a84090806105e00d82ae882b150c1b644098102039c201cd590846433a200c6391c890ff6122878487a3163c99e43c580461e146f543c3906a2b321d7c0490acd06c603181b087570124090439ba0ee0e6a166c2cd17ea4ffc8c7923485eb0bd41a1435b80fa1c6c6284349a27a1e4488b43479ebe33a41018e52866b12b41d18b9c865f36ec70143259c263cd2161c33d19b23e4450e901a857b0edc79442a79b5a13fc6f8416f82de449213ec1410082051400e890b07a2307213cc06318ba09942c9835500c60104822805904fa050436d93a90036006495f8279117509f6031804127520d540a0801b208a016400c827718ba099415386b3216a172c13e42a78c3e150c311861b003a061c45d823d042a463c2908dee84fb006c36d903102e109a61cc83d683bb4dcc8644131a40218942f2844e824b2b6416b8b1a8113018c70084fb024a02240a781ab0cf200fc27186db11d2074c2ea84f48113049403184fb008a175442e943101124114474827d00aa157a044c4fb0baa2174092853f1c020224287855f00f104962ea84fb2746380409282df029d049615e82df00322e5c00e8e0109f601e44748a6d044a162462e82690bc20a9c0ee84211566143434c813102490af616f8e0109f601e415e825710b90af6700814f0baa21eca148fe10cde41fc27d80790a7e443426381d980c6172a092c765119503b635b862881ab1024040402d805a3662048cb0f15ea0bfc4f04075858e0aca029d18f075500ce03a83b719ce049401980d518e202440294075824a00140198cd901aa31c401b80ed044a338c208807519ce0e940488cdd069231943bb4075824a00cc06a8c710ad201d41df412589f637d2019c3b10742338c66e8e010065035666c83bb07720e9c6738ce319ba13bc64b80d501db380403c40d5847632ec1d686ad1b4e0c9c04080d5199100ce0028b97076a0ecc0408c7119ce1054019817700fe01e4112920701da1c8c66f900f27d24454234801528ad02463a88e5480eb13ec1d080751caa144ca1c8fcf0a7d01d62ea8075074a339a03accd90122) (q (ReplayFast.packedGroup 6 0x2544e4806312b22c14560809d012a10820aace7b23290386381940a812b04b40708155264e1fbc24880950ba2463c22a81bb09221bfc2e8933b03721a5c0cb878a837717548494155812a0cac04881550baa19040e08b951195025604a81ab825a038600b82ec812b0254195809100c21fba04ac32b00c61bec04a831901c20b7487f899f04e215620a5c019002e21c2070c0570fde12440a580e10fdd025604a896e82970fcc030409587b206ac195801d029606ec16e82d7154a2b5c2248ff70ab2025410941bb969a4c9c22b8b4882972cfc2f0812f08ca2d246c0942915ae0b5c06687ef00d2052c7bd41ab838a0cac0488b59065a1da43db853b23a1065e2308a7083130624a12819681bb074c232863f01b9065e0c481971619062610d8b550312277c0d58b0d08c20c5489682ff0622037c562880115e60df455041ab96aa06244ef81ab03762a8462e860516ad06ee5aa82e1035706ac62e8b5683572d5410d818913be070c3f8831f061a33e43188aa115e60574569418996aa086c0318019039625ac99981c708c206ec0c4948d03562d5c67c8ad283772d540dd82db15a506ee00c81cb266606ac1358b0c8357072c00c812d029a49ac1298a45048a0cf42718c2683134c9c58641838032431a0b4c33d002505862e8801e826700748a941258bf20aea070c8ff1685020e07080832359046e144835481c703840dd40398c561f7a00bc0170072004417c8257170100e60e58019002e05cc2e883dd0b6a004400d8125027e04cc07184ab094e060c1ec811b0e06175404583b10746058494b941d0072397c5b493ff0df2062c6de4161803650ac4308772823704fc1ee801b0396006400b8629046650ac8da898d0506046c26a85ef0f99038e099812507ba006c81881cb0032005c0b080e302c6039a0b0c3d9003203940e58017003a174443b83f3077e058c480903d073e136c142942b0bf24502099c0170022049422a82570265057e255890482674c9c17c8a02824b0f7400d9031003202040e58173003a174433c81ab029a001448c842d130e44746148043036612ac25387030baa022c33e8a7328ae3bd472f8ac9168e3c8426f88a281cf2a6c082401784ae0f74008809501ce16d443f873d002e00640e581250a8a245a092c011012a095c52b932681cf004404a825710fe039c6b180950396006400b924b08ce45ca073c09504ae004452b801710fe01a40b0932701ce1bcc2cf879f1886425c51740e79c6205849938803142503360e3872f20d5031609282db05c62b1a055d0fb28910256045870307ba006c12b8449003a17546a6819d0d5d005e12b801d0ba20164126824b1aaa005c09f8925086620640b28043012a1c0c22485d502d25174366839b03e102561ee887f04ae005c008845503d201a404a8deb264e24c451c853504124a8a04ac05904ae092c00b8011124a355443f8d6302ca057c23383f907b2263200bc1cb10fe095c00e80590f26053400b85d5287a14749368095019a358a04ac1cb04ae007402c8793029a1754a1e851d24da0914125898709c600142e88c0b0d91011e1d18be6804b05d48f24011810e03342ea804705f2004409680250b3e024405585d124d604ca008c2f9010e175402382250ba202540218041184e17242eb824700220e4c2f080c5028e24945c7843501f617e415c80e70eb103162e882f9044a52b4062867c8023021c2e88095184e0be411282470bae010402180110baa011c0488ad1031224940e88132812b0be404385d5008e17441ee80ab012a051412f8091275204ca12fc5d1010e051400c82f90baa0e4c1aa813313d225c204ac095010e17442e48c2701560be42ea822504be0a8c33c84350bf10a8e1ee93a90ba2089492d8761018b04cc131861f0189097e1ee93a90ba2021c61380ab05f217540238225012206243b0813283a30acc43783d916fd04ce47e860b06f60dd407a82391ed5025605582f9019a011c09982bb012a1d62099c5d50ba2021c305804705f203340a288fd0cfa02441bd8ac881570be404385d5044a17440558019028a2e5c1d888fd0cfa1b0c0e840ab810e174417c8225076206548f1825e810f0ed40558087019a17442ea82f9008e04b401280910b3e49ac3b18b64815708941ee80ab01d340c48d640ab8396089417c808707ba06ec04b804700d202ac074810500ae024416a887d08c60172074c40f02be4402055c1cb010e08941ee81bb05660aec2f580ab0dba46f407490ea8157089402382f90baa015c0c083dd03760aec15985d1010e35d41ee85d1031e072c11281bb007e00744558c2511ba02ac1bd8c23027e020c2338b4b0b4a04ca055c48d187a10347dc4087844a00fc1ee8577010e011c066801d01560be40dd8057059a49ac0c4cad101f60aca066c0590eda02e6122857a808f08942e8836d008e138c0668c16808f08941b683dd037600fc00e85d120621db42718a4f102a02e417c8c170aa601540c482a3124a014c26580470ba230b45b3823509090e4ea3383d924da119493b436d8ba2183a166c019003a1d8448c42a387ba006c3c4421785460e4a066c08704920f7400e85d3048e03347e7803f0e4e085c48c42c9803a20520ddc019037646b20cbc06306560b24550831113be022c0cb91fe85930cac16489df062a0bfc40080df2942) (ReplayFast.packedGroup 6 0x8f40d485910b660584026916e836f032c0b481a902c22ffc01841a9847a3432065c0310ba2032c27f87cf177d032e0b483bd0ba2032c018827b02d205848a780f3836e168a065c0cb02d20a54165813107660e942e883b7077600c413d8161132210e40b783c30989032e14a82cb02620ecc2e883b7077600c413d80cb052648a491b8982819705a41ea83d3052a09442e88f6307e200c48f582cb07660edc13d814301e6032c43e81a90a6a0f2a065c169074a43e4065827305410fc616583b3076e00c41f882ad035224ec23343f182c205a2165c131076e0eec1fb420587c6081213fc019039604c499941a99316281a010c021252d04ee14a8784806300c42e880a1918205841ef4031826201e409d83b30eaa19f405085d1044a094c11e824100623f5443e8f9b0cb2079c3a487750352164c70541a98cfa265c1bb805f088a2b440028f2b189e339209dc0130ba2168c2c984ff0ba2315c09d80a1088a13fc0d4858105962fd48a781b50c521744044934d003d06a605085d1177e3d8c1e39390814306a41f88283026209fc83f843b099a13542e88c57014110ee2c982d887e303dc098814e878f17442d181ed082906a61e385d105b216441f8885d121e492c0d781a9036a42b49018bd5003d0fc62c98591078e174433e83f108761c240f6824d115d10ee09887c887e316442c0843a878f04c42e884ff011217ac1e38c570c4e422c9a6868100f210540f6924b00be436a1e3c59300f10b66098807882d317441ef4131826217440b485a2826304c411e85d1027745bc1ef4131826204ec04485910b020cf4a1483f1013e28ac20a4131867a004c2c985910b02174438481310876093416c4131867a004c2c9823d00d204c400285d1022645bc5be8c43018904c60d9833d0b2604ec2c8812f02610d46288841882770edc2c88581047a0cf4009842909b20aec24682b51d0e0d4409d805900b610f4128843b089a0f1c5ea88ab046513663fc83b70b220cf41a885850fea0ab412085d106c6174419e83b7048206b40098593044a19f47cd887d27123e042318b8688d70e5c23544cfa2124f1a153c5d1054d12663fb81a1105510b61d290f8884f16042c8841504ea109a104c5d1085a08220b0c5b301a205820ddc70503750a7e25383f283eb07d4154829f1c9907d66d0829d010101c699d8498805b13cc292802c803b00740fa406380c601c20b0c06302c1132e031889c8993018c49a441780c6105a16cc01d05b105260318148866b007419a415380c6054a263c0630ac90876031821c87e300741f840fd803a03f2262c06312b512ee00e8dee8963018c4bb442b80c610aa257c0630bb112ae00e91f6803f018c00f4499803a33ea1fac06307e90cde00e833682d700740b5448d803a30ca243c06309e9120e031899888970074225447f80c62fea23dc06323150b2e00e82ca88d7007467a445b80c624a2223c01d10d9110e00e8fb68883018c5fe443f803a2f4a089c063022510ee00e9160886b018c852416d803a05b2219c0630b0d10be031891e885b018c493442980c640c2213c01d17d9108600e8918883300744494415803a2152206c01d1089101e00e883e8807007440b43df80c60f7a1fcc06310110f7603188048737018c4a2439580c624fa1bdc06312950de6031894086eb018c4a1436d80c624b21b5c06312610d560318938865b018c49742d580c62542169c06312b10b36031896e8573018c49942a380c6258a142c063128d09c6031891c84db018c4c0426b80c62532134c0631241097e031894e8427018c4be420980c625fa102c06312bd07f6031896483f7018c4b341dd80c625820e8c78303fa1b020e2c263280a15620e0ce5304063d7a0ddc0890cfd065e6488089032e33a42018ca8832f4dd40ee418f955a182a081cb9701c9002e3bb800b24cd01c600e81030bea21b4038417189a60dac134413f803a084a029c54b0ede1dc48079049072a3fb42349294808f107c916402f84ae01e2012c5d1004a453c0d9846704663f0c0fd8ebc804b0094233823300260242012c5d10366119c5e6401b804a006c31180790ba220dc14482f901d21bfc352801d0022295c8f180050baa06046b1802f03722ee4a378547179a03d48a28b64805f1b7439988168037009403c80170ba21bfc1ee88651b0640c400d8171005e0aea012c5d1106e1bfc01286c30d7a0b4c34a802b057637942ea86ff0ba20ec455c850504d9009622a85d1106e0be407486ff07ba188c7008047002e478c0a28467027e004400d82b308ba014c3598583040a192c15f8d631c62009420340538dfe00742e88e0500a6440c8b085391dbe48f2023c5d101d2011c61382451f9d05561ec8364808f0be400e85d10c46011c6b181551c0a014c427881682ab0be40238d630ba220dc6a58582808f186c7008623051205545cb8fcf048a011c7e780e90ba216d47028bf3004618347218d2f1ca2236c71040478ba21acc6df804682ab174470080e9056602040c7845d02ea05ba074c3b90ba21b0c12b85a900ae0f640748fcf1b02060c07480791f9e0f748d2911102aa1b7434b94571571055637f81b91a962eaa074c3dd002e03a2070c5951e163c241bc8cca812b06ac17c8095139233dc0cb872d0f6a0384624815481c3025432080e108aa4a7c583419787b2))))) (q (q (q (ReplayFast.packedGroup 6 0x325c10484ed1f9e0f041ef42218772087c6748c7118be1dc41d1904919ba152c173421f868a17dc1dc8209032d08661a28c97046a325c0408cd90432082491381968433325c66c808107721c94671420f99b201e40d48081083e0ee467142098ad231c410485b5041e09142a182430f71083e66c803709de08641a5876f201a314410742198a663392104cc7119b20824107c2451975082627790570f8e403462842059b02008a070c28d01c107be00e867c818f099436140c38186144c28d867e80ef024c54a8a8b018e0de403b899d037e07bc5458a8f00ee26740638093152a01c443e852f227d07be1278a98818f2a340f78093151601c454c8077133a031c8b887af20061ea40ec838b229a2a4a0f7ca8d06f201dc4ce81bf151621f40498a951f421b3c03b899d01a216cc0498a9515161bc406381d907ae2a4c1c58868836314c40c9d36525161b44409409381262a641bc847b00ee267454591710f6a1cb41ec91591519024e545837900e221f41ec8555151901de5458379012601bc03b40938032072c22a8c3511cd01de049837900ee11ec25e87b50e5a035c04b8a950032470c1a9842b0329024e00c801707b2053c54684550125059e038887c818f2a542998379152a0d4c37b847b00de460c3c0409380ee310c1bc40778de61bb443e8a9900e300742bc81b1003a279ca1285a313ba024c00ec089284a007403b83de803b007c00e81670c2e187437e8407040a17e40638193048a01c20c9cbf31921031e10284070bf2007c03b861d0b46090c0688d0d17e615fa046c6fd21161b0203bc1670ba21bf4360869905f2187c03b8257018d00760b382090cd6478c0f785f906ae007407483d9195e02341df401da84a082430f814503de17e434b86990cd60d5c22a81930dfa1ee4232810128522104082801d0905082604482058c3e00c40b386170c3a463c53d41b9840a07720b3c6170c3a061ca12861d0d661bf40dc840d0d02185c30f82090c3e1acc37e81b90c7e059c03b8a810d0212440c98457041e1294537420f803a064a0b3c61d0d661bf40dc863f0bf21a040c9861f00ee059c18782fb0622083c4df89af05a208820b3c6b30dfa06e431e86810c2e187430f821902ce041430f86b30bf201dc0c986fd0d02187410c820f037218f430b81670c7e273c1d890af043e088622b8004843f0a741458e3b1c6a0ffc71c42198c3a1acc37e81b9081a1a0430b861f00ee031c104c21f01fd064e30e861f00ee1bf4a128209043207bc0c989cd23de0c6c10786008327064c107830e84330824a1286170c3a187c03b86fd13462a3c18a82ff140e29fc0c3820f8d0206e4644821908190826a12861f04122a3c03b89a30d32350a104c699284a187c03b91ef03270bec18889bc803b4c9c16e801d0656187c03b932705ba064c54081c9041105b637e816c8413266c5cf89a7003e079637e869702db1294360401d8656187c0b6807703262a043d187af0f520bfc00e86830d2e169c541401d80ee187c0b6832b03262a040f282ff0f461ed439685f7003e1bf43608209020e05d406b8ac100d229f40a7801d0bf1082617f849f0f461ecc3d0842507c6129454141e584e20bfc1ca419382da185c30e861f00ee072419586fd0c7e07940dc859703264b7456a852308ca38b20f2c16d0f461ebc3d4861f00ee1a0c34b81e5133608ac4d3818514b9079617f8a83030a1eaa0b6c61d0c3e01dc37e845508ae0794097816d0dbe1a54201843f09a107961958a8082db115430e86fd0c7e05b42d681b882731b7c09c40b3816607920c8c019032106d600c842081db19c407641a9803228ea0b5c01924b505a6144803080cf007c033402980521e0a0b0c2891ffd04e636e8220826f107c191413199d61502079ca79245d0286117820e813f13c482f84c32289018e2eb8948803f1744050809f0ba20f7c09881b1052a0eec1d983b700c6007c165816904f60184139923708720d841de846a813f007c031822503620a9c2e8827b01e6018c1128131013e0964478409f8ba20f7c13d809f06c2058204fc01f028617441ef81690232047c22389fb013e09ec0978063044a06c41538f6301fa05ac09b8711003e11542b49328826f018c0d883b3076e089416583cb026e14bc4dd4137859606c4581409f803e018c11281b1054e17441ef813107760a543c283b3076e0b2c0b4827b04360624149843906c20f54452868719da0f2c4fd811f06fe05ac7c582090cae2e4a031c3b30262174404f8c9107be09ec2c085910886090409881690ba210b42138139088a147c22983bd00c5027e00f827b08ca0b2c22e81c303620b2c24085d101be15a404f8a3f148e29243018400813f007c0d882cb090211542e8856901be14cc994401f84f6174404f813905b208f42c08591003e02240d488c10895007e098827b013e04e409b81b50ba232440f8851f0a32007a04fc27b013e4f9c2288643082a0b6204fc131066e01e42c08591013d0cde19b819b0262324219bc5d1066e230433e41a9836223740d4433784f618fc09881690112186433f8705192236041e3842c82d309ec0b4804d07ee1c040b0835f07a60cda1fbc43300990fc626b8852877b047c025427b8ba20e9420d83de836f509423341a9856a0132065d42514610136065825302d2032c0db85d10e12) (ReplayFast.packedGroup 6 0x319c2148d4700b20efc44d8f36805f172401580710e0612b4017808d89ce010e12b8d9e805f11f46f28124801700b400283a30015000e2ea8c91000600ac2ea85c90e061fe42329429177a3a1431d8071005e139c57f402f895a286a001c02b0b9217541ec8703005a174400e85f90cd632441c9843708521fe40a2800328521fb42fc801d0e0600b4350869f033a106418e402b805e175433e85d50b9200ac1d187f900d21c0c00e90b7211600440028681057e3aec0218bbd22ba156422f8f6680870074256402b805617542e4870321161a0415f865a8057010c015802d0ba2175438185c90b6a422c0088681057e12140ed8807159200dc20886ad097d010e2e885d5092202341ec80431b023f3a021c5d500560ddc030402b8baa172438181ef0cfa422c5cb8681005e1fe4015867925de0bd2015c5d5008629648b6802a826f00b40a5410d803200b40ca4109831a00d202bc0bf01b500b6016842900ae095ca4c4057802e00b602b802c81d317440119105021500b6016887f04ae0ed47e785d5005a174412280e90122042c0849104821706ac6b141099f9e042401640e984ae01e41da8fcf048a1754016845501d2008c084c1df0c5d03a62e88df2805b095c074802d04b60ed42ea83d904c608147e740b191d601bc257402d84b6095c03c8a3b0ba216d41da85d507b23f3c01680911b0209140538a9d16f2085c33340a985da02a405882c88207375c04940f984520e0447e40e5874e08da06ac0710f0502ae23e8062814b30e42d140879b024b5c128405b82ea1cdc3948f9f021500ee1d283a70c1e00cc01a83a1074a397c1d183a70076021c1cb80a500b6201c09b8081003209e4475405b806600d402d834b0eee1d2c02c827d010204dc54f8d2e814b00cc4fe865b175e01040fa408787be00ee019803507420e9472f83a3074e0f64005865b100e04dc0408041074600d41d383d90016196c019805b07420e9472f90450b6a01641a5877120921efc2424009814a00d41a28033001201040a28a211e4100260528047001600d41a285d11cbe00cc3fc808100760d3c3bb80e5001100ee0408345031a2e1406a841f1b6e0c92004c08100661fe401a804700b602940048289007630141c9836509aa0a0c459942a80771cac39c83250652107c0869178801700d41a285d11cbe00cc02d80591b024114020808100760c941948177083e0d3c005826e807700cc02c9045008202042e88429006a025405581f10eee134c1cf803b22ca23dc004403b8512122c082400587b200cc2e88047014a00d41a283bf0922001402c8d81208a0104040803b04b6095c9c7403b868a174472f85b500b60ca45b380f9020649bc0c5854b02123eca002c033006a011c02d80a5068a00ec0408041028a05045108f210009016e01b8c4c800b001401a83450ba2397c019808706960ffc3b88db9209205a47a5403b8ba2011c0528035020e00ec043805b027602ac3b89049090a05a61a285d11cbe16d482e81f680b700d4019805b1eee0e4c1b4851b068a063454b93570b06309209dc03b068a174472f85b506522d9c04380f90206062c08481f882072a1c7ae40f99e820dc479840878ba216d4242926f03ed011e0528035006600fc51080f90b6a17441d383b909c6021c08181450102121401d865b03ee152c0234103868a001479084850cb607dc2088d5a81f30e9c019803f1442400c1ef40a580660b7c019807d89c61db452780550baa0f7c2a183a70afe50a41249150806b00cc04f803500fa095c0eb407d9c86007c12a8f2d03ae089407c8362806b027c01980351aae138c5644035813e04ec79681031c86504401a8169048a3b2c3ec854d00fa083480687c70ea61ca4052831f247d028604f803302763cb40818e432822028407c8d5702f605d4040417b806601045d78169813e2b2207cc23b1d960e9c1dc8f231e520eb4356808117c6369c19388891e4a3bdc172846901f247f42fa817b24960fea050c09f006605a46ab83b904763b2c09d8f2d1c863ca40508ef7159205ee01f8059074e02b47918431075a02020b4c09f02d2091456441699c8600d409d8f2d02063b2c2a68cbc8277040c7218f2b07760a546ab8ecb006a01f4161816917e21d2439480a50776355c0bd82bc8207040c1dd813a8207390c11a8f2c81cb0dbc403409f806603940a280330412477c07283b5076200146a381030cfa0e840218429036a1fe414d88070cb61a9c20981f7115a0a2404f865909620e720fbce9f1c8e07dc7a0420f85124bba104c0332712477c6a38484806700cc66c803980720ecc6734039992e15a40198cd920fa082463880350072083c04083af07620e846648ce319ba0a4490d420f80663364107803319b20eb41d08cdc841f0ec4671403980722124674820918e200d42b4907d006633641d883a11942482c66e4039806633640248ce923f600e4672820918e215a483e8bf10e8a41240198cd909e21aa41d0901519b9082601983b519b100e61448121026100ce019801f19cd00ce1a28033043e338c2b48c97183208246ed81968067087c6718c97210208d4356803300722f1465d82ab048a065a019c219192e08d4022821f19c60d1420e8411080a083c674800519be00cc6e180f9004602dc8059164843f0ee411083a319ba0d1410f8ce918e2)) (q (ReplayFast.packedGroup 6 0xe2c58d8349093e2c920b4cc39147105862988d3c82bb01a40234039804a027401c40098c9a01c41a194250011055e112801a825b02a42b7815482471f5414c8ef8818701bc1bd40b3842a1982054c0a913c601840ab8b5301662e1c2ac816110f22b5a059d425024502a609193cd024602cc2328b4d16920b340aa81c701162bdc5cf8b5302ca0ccc14b816b0152124404b8069075102ce09182cd02aa057403480b30752025c096808b0186156c19940c38396037438280c3028206b2096c2cd02ba01a40aa80b3075204b456b89e3013a05a452440b380c2124405981ac82bb05742488061003225ea0aec12d15ae048ca128160825b048c320812d029a05d45c3815d0ab105d632081bb11f5048e5ac853b059a05545ac81c703620b340aa8b5925461eec3b5853105c2505c9e18aa5162217dc1298a4902ea048c97c89e282eb12441668061003206540c18013012e1022091c2cd013a055c5a9817302aa1bdc29e882b0f6637844b8831b03461d74a018aa504ce048c56b942516b20b6c160415782e6055437b82cd092e51043d887b50e761cb40ab809d02fa0ea44b8810700d2509412c415782ae125c0aa86f7059a071c0bb817508f105de0aa86f728821ed43e888e511c61b3c3468689047e16ec27285270e3105d6524815528460f840ba81550dee51043dd876b288a2d64a0b8253162105d61c58a4902e605d480180c682eb017c12982110ab105a612981618aea2c420a6c1cb00320532052cc5d0035000e00180a4819f000c067415580060622057c003015d0036001800c8293000c0a441538006086a0a5c00302a50476001811c81bf000c06f4141800610aa09dc00303b104560018114801f000c00741378006121a092c003209d044e00187e0821b000c388410b80063e72081c003118903fe001904081f3000c7cd40f580061df2074c0030e7d03360018b2a818f000c1ef40c580061c22055c003135102560018b008127000c553409180062c62047c00305450236001828480eb000c4e9406380062b3a02cc0031669010e0018aea8077000c59740398006084a016c003157d00ae0018ae0804b000c4fc402180062cda00dc0030b45005e187845d14720c1418f8a2924a629aa008ca6b230e09b2005c00304f100264e2887c800b13bc82687de800717540048003001600840348011002e006c00240178042005c034800b092200241308cf7004a000c8a48113096e0f643da872d20d60312012c021002201a4005800587460012010c00b04b6095c03c84550012000c01685d1192218bc12282311ac60ec41e2400b80060084012810d00160024016825b1ac6044c4d8809d02dd0096010800b0012000c13088ab0012000c08689b1093e319a010c2570022002c004800300370be46b1400b8056095c001810d004200cc005849500361202010c02d07fa3f3a004c2570072009400181ab004208cc325926b005a09140aa85e300c61e1404a800923761a5c2404039804205540018039046500ae0088008804b0084001823307b23232010c0030076119c015800305f202441ec836500760084008802500161a9414485d10366010c6a391e321ae428a021c02d0ba216d45b280f50ca62f32012c6a500160a24001802d0b6a0ec4233802516ca194c07a40218076000c17c83d906ca0244010802b0076000c233812d00161744063814e807700ac1ec83650c96018c34b85e2805706ac17c808d00761684015800301220ec40218ac908ce2d946a28eba80870234214800b00b211c403a800b02ba010a046c155000600ac01d808d0122000c010c3b100410236001826122d500ee01581550073192c2f180ab238d00ae00580390022095c22e802b2542096c047402b8072004412b80030b4200ac04a86c90902119c79c402b8022351c015403998ce095c648802d0ba209141188480801301a401a8345005a17441ec83bf001200ea010c46706ed002e1ec825700420044046800b012a095c010802d0ba2175430590a30c96000c23380f880430be4046809500062e040108a4d14720d5403780cc8043118c8be84350aaa28ba005c08d00060f640058039058e018c0748629005a1a640108cae807300e400585f705f2023404a800310fa118c049813721fa33dc3188103247103a600185c90bae2f5c005403980160f646c0808d012a175401c8105172e03a201cc5c90bae002c37083d91b02023404a85d500060b1c162806312d200e4554857c807300b42e884290ff2351c8128fc680170f646c0808d012a175401c83b100160ab4074c7570af9002e1ec8d8100720be400583b1011a02542ea80030206008a005c3d90baa000c03480110206002a01cc3d91b02023404a85c90bae175409282c700c603fc25985d10d86000c01682a1034a0bac3a78243184e1324894806f176a005c074810b007104967ea80ff85f2000c43e808d012a024c064c2e322f902e600c8194811b1754046800305f22b4437f802d0ba2183c2d482570946058409b86e108ba02e412280ff019102e601685d10c1e386c00283a303a1023612b82f9026e1e0a017c48118cd000e17c80028057120432d4003826e000c12b80d48007000c015802d017100ae01785d50b9200ac0388703024a0234372841718ce095c240412580e2000c2ea87030b920f6401685d104e6) (q (ReplayFast.packedGroup 6 0x87415d80b10bd60a1c08ac10124d5027604782d308c6055c1b5801f19ee4a2c3d987af0fca1ea404e826b0ac610bc08e865d0bee1b0c2528491022a077208ec6d11f410456959815706d6007c1be82d523720e2c27c84dd214607b425d8eed0d860ec41e8411183fa0b4c0ab836b011e50c400482e1022207f400482e1011e00640af81fb0c520582088ccf70605041e3c38bc481f7510c00d40f18fb23b62072c8d326dd021600180428023089400d80110c9a50c4042801301ca023464840e5848e051449281af034e089404680b101f60b3c36b83310035038e65b848f1d4d03562b080c68023089400d94250021030e27e8adb00b9021e686808680230894008801a810b023405c4039856a3f540044011811a0894008948d003200b413b84290ff2031c68690970446167c26d8287246a0212008d431011a31746489431003e02341128429090a526440380390ade0042016c02d113103060a8801a81733434063408d811a091400f8c26811b091404684e30112007c60b8af9185d02c6159810500110236112806700b9021615b942b0011020e41088a480ef0e5c0634067803228ec0718078805b019c0d4800f801e0ee4440400f82a200b4033808301ca0ee41dd800f2252319a007c077048a4d9c9b7812d046a003c0588533194901de61780b10d8901ae2d980d10afd019e0338163010a52640d381af08824212033c19100f216ac0e994a705ed017615682bb001100b634c870101e10026004839b00ce01dc016806b09220174004808d134601c405c408d8012007c18c8497156a0794557402d80ee01ac0e3887d011a00b424886f7003e1b0c2fb833e8173043c771408d90fa00b403b806b038e1bdc2988dd7067e1f748be86a7015101ae01691170f761dac03380770f8a375c033807700d60024046808b068102ae8458089119d023600488f280d70174129800900ee17c40388dd680cf094c02ec00900ba281a004c02d00ba019c004836d222e1eec3b5806b00ee2e043e2406b80ba00241b6802d284a21f42308531278631742ab4009801221f4129807700ce0442004c00904a601dc038806b06f60c04045839480d7019c016825300ee0724836800900e21ed4396808b003204fc2ad806908aa3cec06b91c3012e0d4c0a08194801301ac129807700ce00b413881c920da1eec3b587c51bae01c44d687af0f5200241088c3905e6269ca2289a503c6181c1f189a106a6438c239406780ce094c033808d09261274035802d003e01dc0558271135a269c3f4869702da375a055c02d003e02ac1bd8ee3016e041c1c5839707922aaa055c01902bd019e249849d00d6017422e8a111416019c00d408d88c221f422f849d00e202a2035c1c3005a127c83687bb0ed601ac055902d00ed01ae03580ab00ee02e403b808d10fa070c016849f20da1ebc3d4817300ba0c6406a800905fe084461c82f3157612b4a228ab708ea0f8c0f187e71dcd02e618c837a8157094c035808d10fa070c016849f20da1ebc3d487b30f4a017450880dd089228244ff84571fa6456c50580a586a604ea035c08d02cd015e0358056811b029424f81110119029623081c3005a127c83687b50fa201741b68847108614c48cb871f2786166c2cc86030bf5027631a82db0a621992049c5490d0a1a2438c402d80ba037c016808d84a601da016c02d10fa206c43e87a308c2054a016c32b00e200b418c811d011602aa02ec22500360274046805d01260304a12887d14ea055202ec5df0c9a02740468225003e0554a18846300de235c02e8353012e052411c822d2006033c0a09247039e0e648e0409d813a0894052409d8172027411281150472030c22f8ab481870dec9e387b50e5a030c06b40f987c6067a05cc0b90922007c0b480710d8605ac07c83750bee21f49e1846117ed05ae038887d0a5e118c2dc87db0f6e4a2c3d181bd215201da0b4c09d06f602a40b4887d0a5e118c7154169844a509400d40b9813a02e4a0d816900e214cc0544169817203e4a0d40b9813a0dec038887d02d602741bd8071270e21f204ec3210d4a0274138837502d202e422f839a817315bc05c9329039214bc2ef807682d3124417e84ca817315bc94587b50fa24d3a04ec56f013a071c05c84910772100418b830b00ee073c00c942522164a9453f40b9813a02e40b480c7078215bc0e3801f012e0ed41d3817515464baa0bac56f0dee071c696941b1f5620ac1d48f890b3202f49a98bee82d315c404e4107894e05940b48194813b02744d68107093a262a083c9ad0ade506c299899e813b027419081071576125c1d480c30151041e0ba8321013a1bdc112839706122a248ae86cb2806124438e83a909321e0c0348107287505d6190809d0dee2aac060882b093e2ad20b5c461073505a62448227077d0536097814c82a35094a1840e181c2199a06cc0d902a2294406c8b3902a22754190816882a3036459c81fd00b2129c592849d222e1ed43e8816b0b3a2f740a8416b81b22ce42538b1b22862bb418581519472043e05b83f281b3131c0fe8059094a05444ea916909522c6c1c580c1079244f422a87950e620364835809700d2043a0a8c1fd00b205ac25281fd00b2007c3618b25093e445c3da872d02a201a400580d7021650c404b832e82a306bc0d381511c02319a0b5c76718c2) (ReplayFast.packedGroup 6 0x2c9c22f80a8800f003403180e9000200140ab800708be28b404e8b0a800f00843da87d10e5a1ecc3bf81c7003e032c59089cd160e116403780910a6652949a78b1f012e026458985e1072e0d4c1c2834518be0efc3b78053201a31441868ae50422001c7724021a22e45c424e89cc801b0004169845f01a50006031800d01d2000467b8083179612e43d787a90f1e00140ab80370042236446a89d716662c9c01d8b2d288a17841f091b506a6297487f8bcf15de18bc0a58b1c80771ed439680570fa21ebc3d485a708ea03e411f86890aa214ac293853300b20d6201bc001010612b40748cf7179612e43da872d000a003402b87d10f661e9400f8157006e00ec4e88a35118e2324590804f00ea0f342f08b291616033c048934f0a66026c947830d0da22ba41f2821102960d6c0808af080eb020c0008cf7001a00ec8018353161601b603791c2809f020c000803b001a03a467b8b17294a2c2a01bc00d01d200040418bcb02ae00dc67b84b900ea1ed439689c900da024201bc00d01d2000467b8083179612e43da872d0f5e1ea43c7800502ae453424d838b07c25114066807b1fa60c7c1f48a331186002401b8b15009e0c34573404f9fee013a03dc00119ee03a40418bcb097200343d787a9093600141f09445019a45343da87d10e5a2c7c1f5807b00de2c1a03dc8bd00ae41ac1d4809b06724d3c583404f8422454201bcac118862e8c5e7838f0136013a006c0e9000233dc0418bcb09721ebc3d4800503f60774134849b07c2034ca2281b8800300040b9808302ae003407f847f12f24f1c299806f0f661ed4267877f0e5a1f4405e8389012236c49a7400d800205cc04180e902ae12d43d987b50efe1e9439687d1001a00ec59981dd118e2324299807f038e01bca52805701222b5426791c307121b442cd80bd006e09bc8bc92850e460f941ae400d81d212d43d787a90f661dfc0008005003e055c03d8199037a071c006808f06d607ec0428533016e452c034838b070e0efc049c353028101ee07484b50f6a1cb40008173000a055c03d809106d607ec05b809300d20212049c08f0a66470c1a9814118f235fc1fa8d84812301bc06b407b81d212d43da872d0f5e1ea43d9877f02ae01ec047802100de1a1483580db012202ec0d080bd08f211dc1c585b307ae0d4c1c383830a5a35ec137840b1c8901ee07484b50f6a1f443d787a902ae14cc9a78ad50b3a01b41fc83dd03f6028c03f8723201e2dec92c847307ce034a036c53315aa16642ce84b50f6a1f4411f87b30efe01bc2678389034202f423c91792032488a000c173010603a4002801f02ae0b4c0aa88b1116a071c51680a920722c2c34280b7018e0f0403d80930ad600041698155278e1ebc3d481c707e2068488f83e1011651145718b07173e2c22000c3c1278e1ed4396805700da11e4911878d0e560004903406d8342056c0ac84cf00da4a12049c15505a64f1c3da87d100fe031c1e08157145a02dc0e3801f26464ca420085990b36148c04980a5120a3efc0a280e4814b22d445883a307622c1c7b885fd22f6488a049cd6f0762361a03fc52b0ada16e203dc2d302aa4f1c3da87d100f613a427785b880f70b4c0aa93c70f5e1ea434281c702e601ec1f883a9034202f43eb8479223e1dbc1a68019201e4954693407b87da01ec03f84788107055c041809300de28b405280bf894e043a052c06f0139024e0418069000a055c1b581fb010a09a461c830d05a90216045813305aa0c1c004408381d2024c62181c7010a12f43da872d01b602ec05289c900ea272c8e185b306a6020a052c09301d2071c25e87b50e5a035c04b829e81270214134816502ae0dac05b84a7211d021607481c3010a023c1698533014a1e02042c0e91886070c0428021163a0e5c80180a906a614cc3c04085812605cc0ab80850a6628b404ecc390ab102161868084812712840748c4302ae024c06381c3097a1ed439680db01761d7c1a98781145a30e48e240938b2e4a242d9809081071d7c063407791a63242031c071000901661f18493222e1ed439680570fa21ebc3d486f720d62b041a491cb00da01fc04985a708ee0564942404382ae3bcc0998d62800b001404e81c700860024170810b00b2071c170846306064a8c3d992cb02a501660a48154800b2c3c0ab810b013a010c00481c700b21bdca52806f163616cc06880050396006451c80b702be442c0bf40059636036459880590dee23444ea909d2882219c1d4928f28361ecc05f809b0d9e16643bf942310d20e2c19c83d707d20d4c18f80050709010e04e810b022233dc021805901b2234458789d50dee5294598909d00de2c6ca20886707524a3ca0d85b301a21ecc05f80bd01361b3c3bf942310d20e2c19c925507ae0fa480783530ede1f7c1c24043822233dc04e810b008639ec0aa81810325010e04e86f30036044446b880306a601dc0318075018e158c09d9003008600ec1c5869080ef50c446b835308c601bc95187b30efe45541a280c719ee0a24085801f02ae133c7d093c30176165c2fb83d700ee0e8c36180c51796344479c87f9028a020c81541118036044409641499cf6064a096c1cb003204cc3fc821d057604769d980b08223072c00c801f1de604548b9409d821650c400f815706d607f4088809d0032072c099855b0ff2)))) (q (q (ReplayFast.packedGroup 6 0x234c00d404f8ef6033a024c18f22c9010e0ae807d0eda138c02a829d0012010c00d8137016616c4023841910c1011e0028180808701f4271829d002250941da800522ca2b2201bc0090c22005402e402d8002018463340278112030a011c0af0009000e0449431284a001c00f90bd05ba002497c8319003e42f416e800905ae1a944da8ff71ecd0006000800500e2008c00d8027011219b407a8019095a000c00f801518da0bbc85188d3008a02b441640278046006c00f8145077201da011c001000a03740db40018002115462e94250152094c00bc1550022291c08182b9005a28fa000c491002a115400d8001002e01c40c0864e802f006404e84ac802b005400c90610046005c28b851f0a26009c1ea8366804f119c1af80c6802b006483080231812009c01189fb0032418400f801501da04e46f340158286006461d89fb027a005400482431faa0ba41228036804f009c0118015003e035406383d5016e050c61d40278046031c1ea8026807708ec255840f01de0bba011c023002a00ec021802f008a048401c4043803e005400c90610d3619ac00e941d03e243fc09a8be1008a242412589fa80770054011801920c200ec31488b308ce07c45f58a0f261900ee00c803901ee3f440118015005f007c4694023805e008ca1880f5285244e201bc0eb234d00be004802301123f52011c1451921005e1ea92d6802b008c00a8017229e11940024017802a0064830814500120044017801708ca479c648401780320514648819b0112005a017c0230c9a0012011c015003205140048023002205541a9845508ba0ae451f81bf005e291c23284491482049c50a402f857205543048c910a464f0a011c015003241840a2808d229e00bc51f8465148e00dc0244015803241840a28009004602340178043147e005402381310076291c30482e10381011e0048037148e00ee87f803b142900de00c845d00121934188862918ba28b200ac023011a010c51f801920c200bc01b8015028a011c00d804918ba18a2024c009011a291c30482e1068d011e22492630505010e00c9061004600bc01b8049028a15f4004402fa7aa1124a184023806e01240a280090086011c01180890262038c1b9802f054a048a023c2f10086001401b8049002a06a40a280190012007c2248fe10506469c91485f30ae6031c1e7801b077e457462e84ac808700640a28009002211748998311284a28b201dc01908ba0ae40df8a3f02aa11542328a410dee12f43d987a504ba19441828a4307c2139c50f40378286006432a80d1018d008e0708022805f2d748b1828f1c6d009e00c81430d1d00363338391000a11945114005800a00340648006801b009c00680050022094c06f845d03860c0a013c013000a0b84004803b023e046462e802703a60034a18801108ce00dc959926b06621b5436c80c7088e010c8f5806504a60cd401740438ebe178a01dcc5d004e50ec01bc253000a0b6c00685352862004422e832d071a01bc46b84a101263442016c6032785009e013802b828a004a013c0132862001429a800d05c23174008845504a611740e180df0de601a48ca8ad523861ecc36883530efe19748aa8345027605048948c032055009608e805c801b0034a188005004a094c00880df003214d400f8463004e0b8416d80090056108c196402b80262ed436c86d708c6073c77990a321fa0bbc122824b09c611b467f8165092206dc2f191370fa5009e1298019005a05cc29a80330ff200ac1448f5d010200d40238e4f004e3582015c0e70011009600c8069103d003600285352862006c0068173003e072c00c8f5d016e442c6b0881f010201a40508e4f0676009c7a4828920ca401a002c005004a11540a681b2804b009400d800508aa06cc0978afd04220bcc227925121721b8c3238086804b0014008825314ad0016008800501be094c00393271bae0b5c006802b004a158c17f8094800b004401b803b000a010c12980b9000e0b5c6eb82dd001a007c0f4853328624a2c3d987b50e9a1cb43e88101269e013c12f8fa708b5013e0378091040e1f6466140438a6600441aa86f715aa4a2c036806f294a1b3c3d987af0f6a0d4c2678a4d0efe1ea439687d1200604ec0d080bd071202449a7838b14c613bc2378479092609ba01dc011006e007c122803b018e013c1298355251601b43d783530085013e1228249048e50c407d8ebb192205140a3805d016249ac08b4037806e094c263403b848a007c008803b04a60d5437b928b00da52943d78353149a010e3d490030276425c0a0838b074e41bc8c0888280774c9c0034037838e0d52002c533264e001412983550dee4a2c03794a50f6629343a691931a1900863f9901a801b006c2ad800705ba002413f8043022a04b2003c00108aa018c074800d038e008401b8007139a2c1c22c94a50032072c58f8b130cf201cc8024007801a00140318007038e00dc59391d30f5e1ea424d83e10076511458f403b800200dc22c8b06806f0034002800100c6001c010845f0926115c88b87af0f5200dc05489c91612061424d4037801a001400080070042124c88b87af0f52115c22f808b006e2974571403787c2511458440078002001c010c15308be0552003c00502ae001c01080cb017e2c82010c001000e117c58580bf0035001e0318001000e) (ReplayFast.packedGroup 5 0x65c8b2800505122eb43a1900d001e002c0e6862f0b2a2a7410580a68067003c004803b007900c6007800b0072090c044908c8057002c0b78031005600ca01dc04303fe00ea021c00b0402080c019403d80160a74019403b85223c0a007c00f0bd600ec01e400f8076003c1d5803b07de002201ec00f285e0074554403b80760ed4007403b801e007c1448027001632440b78245006200ac04f4031801608040ff8cc30fb23452015c00b02de080c7ae87d91d9d003e00794310062003ca12801b00e200ac02688d3048a0024044800b006a0174055804501e641ec0d2907f104500c6015800900160aac0cb402b801e002c015807920fe00c4012c089004a50c2018c00f0112002c01580790576007c08f943128520734017c0ad11a500ae00780890576002c5a8811f028604f44fd8151286203d4014801b08ca0a04649821100be15cc1268cd680530544a18801b0cea50a41268245039a1afc0154025815603cc8d78280801f0044005802f00f2003c00a8028801f00bc00d8031056217ac0058b511fce074ca1d812902560cc401286d5001e012c40e40318512007c72f800b00f20aec033800118c6079c3a4872900421bd4633816f048a01448b280d5014d00be129802f005203dc00a8031007a2f84108824300763f4201ec009000e002c16e803305560702017c00b005e0ac40a7800b007a423437a862f003e031c0358242807b00bc144800b00421bd4125824d03d607b48b28005018e11940b88418805f00f433e8005051200ba01ec03d057600040058043211a23741e1404385760004144800b00421bd46338bad157a18bc3a380051a021f0c32684c0807b09d415d8001001600f45a8811f027a050c37a83c303d603f201ec289178a008201ac4551c0200da017d165004100ae37382428053002414e81e080430084005c04305be00bc01e8069006a00ac0ab800b051200a40848bc48053002c1448069005e00d4015801b02ae010400291648017007c01580430092006400580288093002401781e0807b00bc0a28081007a0aa4004403d867a00ac00d80430512234c034802f006a00ac0ab8bad0e920514040803d0086016c403402f8ff200ac00d800702ae013c021820103e60b740048047008200bc19e846500920f6c0838043005600bc19e8052805f00ac00d800705ba002402380410ff2010c0558679235e00bc02ad429004901060208145119a1d5c510867d01660d42024c057159100ae015804903c20a74024c049003e013c021806900aa00d410082df00af09147c680f11ad90156a128005009202348b24049803e013c0219425000a0b7c0248ac880a7)) (q (ReplayFast.packedGroup 4 0x2bc018803d01ea1c1c01c802308aa050c09e82af13f600040048c93009a15cc86c815280470094001c0030016003a001c0230112007403880a9001e02bc01e80f5005a0004157804d000500b601180258112003c018801d0072007c83f8025285200bc0284023803a01c40078019003e01848468dd518cd002e011800a803b003c00c8005286200740098c5d028a00b200ed431000e011c0198113284e0432007c05d011201040078211048a01543fc908c801f017405885eb008200ec0c3801f0486003c3fc8101007e22ea007c00f003e090c1da8041284a119402f805d003a0224024804300c207142568c66801f0104a12801f009e053c33c87f90202003c02a404184a601740448007008e00cc040812508aa1fbc2ad8179022500a61078104801300a40044035851200d2006c0410011002e005800c802b0a2400a4037851200da023c0470011014e14480e680a30734004404f9d0e0022026c00b1f0d012e1449156809304cc00440458016458a021c00b0ccd00f608c80088077188400440338016393a018c11f001100ae0058e7c80430b74003400f8036084417b86df01f5002e00f800f0016008403c80b10072019c00a85f701120a240cb824500550086112800f001600c411d80ad016a02c401c85f701122e5c01982890042) (q (ReplayFast.packedGroup 3 0x302005c001002d00260008102800f000452b4003803600060019425000e00240018001027e01c4189400980060004003800b002a119401a908d0011002e0018007000202ac83f814f235e002c07a80890349002602f800d004e0224004400d819e010a003c0030002007c3fc81012852001c22a80150019001e00080030ff202ac0038679235e014a003c11b0001000ea188001000e1154001400d805200da003c00528620004009855b0096001c0198311022500260ea80448007094c010812500650006007803d00620074a128001028a2ebc006808905be2f5438381368003000c0448523001e006400e942519ee) (ReplayFast.packedGroup 1 0x440008003001a0024003802a8007000c62e800d000a115400580a8801b509400140018002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32319 : (runProg 6 (evenMask 217) (s32319,get4 s32319 0) p32319).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [44] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4549 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h30 h48 h76 h82 h84 h87 h88 h92 h94 h100 h102 h104 h106 h112
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s32319 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3980,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u20 Z985 20),Z5328,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2139,Z6412,Z2139,Z2139⟩,⟨Z2976,Z7166,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z213 1),Z4418,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1283,Z5526,Z1283,Z1283⟩,⟨Z2331,(R Z6731 u82 82),Z2331,Z2331⟩,⟨(R Z3123 u92 92),(R Z7286 u82 82),(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4668 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u30 Z1504 30),Z5705,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u113 Z2573 113),Z6855,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3294 127),(R Z7574 u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z704,Z4903,Z704,Z704⟩,⟨Z1838,(R Z5886 u82 82),Z1838,Z1838⟩,⟨(R u102 Z2789 102),Z7028,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3656,Z7760,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4138,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u87 Z1065 87),Z5355,(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨Z2155,Z6540,Z2155,Z2155⟩,⟨Z3006,(R (R Z7190 u82 82) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R Z270 u38 38),(R Z4488 u106 106),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u30 Z1301 30),(R Z5548 u100 100),(R u30 Z1301 30),(R u30 Z1301 30)⟩,⟨(R u48 Z2364 48),(R Z6759 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3166 127),(R Z7337 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4757,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u30 Z1520 30),(R Z5733 u106 106),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2645,Z6895,Z2645,Z2645⟩,⟨Z3359,(R Z7643 u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z732 15),Z5107,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6052,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u63 Z2823 63),(R Z7049 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3710,Z7791,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4188,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1118 88),(R Z5376 u100 100),(R u88 Z1118 88),(R u88 Z1118 88)⟩,⟨Z2224,Z6612,Z2224,Z2224⟩,⟨(R u127 Z3051 127),(R Z7226 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4528 u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1364,Z5586,Z1364,Z1364⟩,⟨(R u49 Z2511 49),Z6789,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3227 u94 94),Z7392,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u76 Z602 76),Z4815,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5768 u100 100) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6916 u82 82),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3467,(R Z7664 u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z761 15),Z5133,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,Z6148,Z1977,Z1977⟩,⟨Z2886,Z7102,Z2886,Z2886⟩,⟨Z3771,Z7845,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4304,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1223 88),Z5409,(R u88 Z1223 88),(R u88 Z1223 88)⟩,⟨(R u48 Z2254 48),Z6700,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3094,(R Z7256 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z391 88),(R Z4584 u100 100),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1409 20),Z5650,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R u113 Z2540 113),(R Z6824 u92 92),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z7459,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4854,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1809,(R Z5838 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2743 113),(R Z6979 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3602,(R Z7687 u92 92),Z3602,Z3602⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5155 u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2083,(R Z6224 u82 82),Z2083,Z2083⟩,⟨(R u49 Z2930 49),Z7134,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4007,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R u20 Z995 20) u24 24),Z5334,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2143,Z6444,Z2143,Z2143⟩,⟨Z2981,Z7171,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z227 65),(R Z4432 u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1288,Z5531,Z1288,Z1288⟩,⟨Z2343,Z6739,Z2343,Z2343⟩,⟨(R u63 Z3136 63),(R Z7290 u82 82),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z478,Z4688,Z478,Z478⟩,⟨(R u30 Z1508 30),(R Z5711 u100 100),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨(R u49 Z2597 49),Z6873,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R Z3316 u112 112),Z7588,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨Z712,Z5077,Z712,Z712⟩,⟨(R Z1844 u40 40),Z5968,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2794,Z7033,Z2794,Z2794⟩,⟨Z3666,Z7764,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z35,Z4146,Z35,Z35⟩,⟨Z1082,Z5361,Z1082,Z1082⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,⟨(R Z3014 u106 106),(R Z7196 u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z281,Z4504,Z281,Z281⟩,⟨(R u30 Z1305 30),Z5564,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2384,(R Z6763 u82 82),Z2384,Z2384⟩,⟨(R u30 Z3195 30),(R Z7341 u92 92),(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4766,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5738,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2658,Z6900,Z2658,Z2658⟩,⟨Z3378,(R Z7648 u92 92),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z743 79),Z5112,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1955 102),Z6080,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u127 (R u87 Z2841 87) 127),(R Z7056 u92 92),(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,⟨Z3733,Z7812,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4260,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 (R u87 Z1159 87) 88),(R Z5381 u100 100),(R u88 (R u87 Z1159 87) 88),(R u88 (R u87 Z1159 87) 88)⟩,⟨Z2235,Z6628,Z2235,Z2235⟩,⟨(R u127 Z3062 127),(R (R Z7232 u82 82) u92 92),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4535,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨(R (R Z1388 u92 92) u95 95),(R Z5601 u106 106),(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R u113 Z2525 113),(R Z6806 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3233 63),Z7422,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4824,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R Z1734 u38 38),(R (R Z5773 u100 100) u106 106),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6934 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3495,(R Z7675 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z5138 u100 100),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R (R Z2001 u40 40) u47 47),Z6164,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7110 u92 92),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩,⟨Z3813,Z7849,Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z141,Z4312,Z141,Z141⟩,⟨Z1236,Z5416,Z1236,Z1236⟩,⟨Z2295,Z6713,Z2295,Z2295⟩,⟨Z3099,(R Z7263 u82 82),Z3099,Z3099⟩⟩,⟨⟨Z406,(R Z4624 u106 106),Z406,Z406⟩,⟨Z1490,Z5658,Z1490,Z1490⟩,⟨(R u49 Z2544 49),(R Z6828 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3265 63),Z7477,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4861 u100 100) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1814 u100 100),(R Z5845 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2753,Z6996,Z2753,Z2753⟩,⟨Z3618,Z7738,Z3618,Z3618⟩⟩,⟨⟨Z917,(R Z5173 u106 106),Z917,Z917⟩,⟨Z2090,Z6256,Z2090,Z2090⟩,⟨(R u113 Z2946 113),Z7141,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4024 u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1051 87),Z5339,(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2147,(R Z6464 u92 92),Z2147,Z2147⟩,⟨Z2989,(R (R Z7176 u82 82) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z238 65),Z4458,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u30 Z1293 30),Z5536,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2348,(R Z6748 u82 82),Z2348,Z2348⟩,⟨(R u63 Z3140 63),(R Z7320 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z483 u12 12),Z4708,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u30 Z1512 30),(R Z5716 u100 100),(R u30 Z1512 30),(R u30 Z1512 30)⟩,⟨(R u113 Z2622 113),Z6878,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,Z7619,Z3320,Z3320⟩⟩,⟨⟨(R Z720 u94 94),Z5082,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1893 u38 38),Z6000,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u102 Z2798 102),(R Z7037 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3684,Z7768,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4162 u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1086,(R Z5366 u106 106),Z1086,Z1086⟩,⟨(R Z2210 u47 47),Z6572,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3018,(R Z7200 u82 82),Z3018,Z3018⟩⟩,⟨⟨Z290,(R Z4513 u100 100),Z290,Z290⟩,⟨Z1324,(R Z5569 u106 106),Z1324,Z1324⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6774,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,Z7359,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z550 79),Z4788,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u95 95),Z5745,(R (R (R Z1655 u92 92) u94 94) u95 95),(R (R (R Z1655 u92 92) u94 94) u95 95)⟩,⟨(R u20 Z2665 20),(R Z6907 u82 82),(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3399,(R Z7652 u92 92),Z3399,Z3399⟩⟩,⟨⟨(R u79 Z748 79),Z5116,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6104 u82 82),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7067,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3759,Z7835,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4270,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5397 u106 106),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2240,Z6668,Z2240,Z2240⟩,⟨Z3080,(R (R Z7236 u82 82) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4545,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1395,Z5606,Z1395,Z1395⟩,⟨(R u113 Z2529 113),Z6813,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),(R Z7432 u92 92),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4838,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5781 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2717 49),Z6943,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3521,(R Z7679 u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5143,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u104 Z2007 104),(R Z6184 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z7115 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,Z3823⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4376,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1262,(R Z5514 u106 106),Z1262,Z1262⟩,⟨Z2313,(R Z6719 u92 92),Z2313,Z2313⟩,⟨Z3109,(R Z7278 u82 82),Z3109,Z3109⟩⟩,⟨⟨(R u1 Z426 1),Z4648,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5665 u100 100) u106 106),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u49 Z2548 49),Z6844,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3269 63),Z7484,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z669,(R Z4883 u106 106),Z669,Z669⟩,⟨Z1821,(R Z5852 u106 106),Z1821,Z1821⟩,⟨(R Z2776 u38 38),Z7000,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3635,Z7746,Z3635,Z3635⟩⟩,⟨⟨(R Z967 u84 84),Z5178,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2108,Z6284,Z2108,Z2108⟩,⟨(R u113 Z2955 113),Z7158,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4048,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1058,Z5350,Z1058,Z1058⟩,⟨Z2151,(R Z6484 u92 92),Z2151,Z2151⟩,⟨Z2995,(R Z7184 u82 82),Z2995,Z2995⟩⟩,⟨⟨Z249,Z4470,Z249,Z249⟩,⟨Z1297,Z5541,Z1297,Z1297⟩,⟨Z2355,(R Z6754 u82 82),Z2355,Z2355⟩,⟨(R u127 Z3154 127),Z7329,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u76 Z488 76),Z4732,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u30 Z1516 30),Z5729,(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u113 Z2633 113),Z6883,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z7626,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z726 15),Z5087,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1900 102),Z6024,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u63 Z2808 63),(R Z7043 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3701,Z7787,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4172,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1096 30),Z5371,(R u30 Z1096 30),(R u30 Z1096 30)⟩,⟨Z2217,Z6592,Z2217,Z2217⟩,⟨(R u63 Z3037 63),(R Z7221 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z294,Z4522,Z294,Z294⟩,⟨(R (R Z1339 u82 82) u94 94),Z5579,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z6778,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3220,Z7387,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z557 79),Z4797,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5752,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2684,(R Z6912 u82 82),Z2684,Z2684⟩,⟨Z3420,(R Z7658 u92 92),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z755 79),Z5127,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6124 u92 92),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z7081,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3763,Z7840,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4288 u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R u87 Z1216 87) 88),(R Z5402 u106 106),(R u88 (R u87 Z1216 87) 88),(R u88 (R u87 Z1216 87) 88)⟩,⟨(R u48 Z2247 48),Z6684,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3087,(R Z7252 u82 82),Z3087,Z3087⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4551,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1401,Z5630,Z1401,Z1401⟩,⟨(R u113 Z2533 113),(R Z6819 u92 92),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3250 127),Z7450,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4849 u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1788,(R Z5788 u100 100),Z1788,Z1788⟩,⟨(R u113 Z2732 113),(R Z6973 u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3559,(R Z7683 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5150 u100 100) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6204 u82 82),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2912,Z7129,Z2912,Z2912⟩,Z3830⟩⟩,⟨⟨⟨Z194,(R Z4384 u100 100),Z194,Z194⟩,⟨Z1268,Z5521,Z1268,Z1268⟩,⟨(R Z2319 u47 47),Z6727,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3119 u92 92),(R Z7282 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4654 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1499 u95 95),(R Z5687 u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u113 Z2568 113),Z6851,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3273 63),(R Z7569 u92 92),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u30 Z690 30),(R Z4888 u106 106),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨Z1828,Z5867,Z1828,Z1828⟩,⟨Z2781,Z7008,Z2781,Z2781⟩,⟨Z3642,Z7756,Z3642,Z3642⟩⟩,⟨⟨(R u20 Z978 20),Z5190,(R u20 Z978 20),(R u20 Z978 20)⟩,⟨(R Z2134 u106 106),Z6312,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2966,Z7162,Z2966,Z2966⟩,(R Z3946 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4000,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z986 20),Z5329,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2140,Z6420,Z2140,Z2140⟩,⟨Z2977,Z7167,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z221 65),Z4420,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1285,Z5527,Z1285,Z1285⟩,⟨Z2338,Z6732,Z2338,Z2338⟩,⟨Z3124,(R Z7287 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R Z4672 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u30 Z1505 30),Z5707,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u113 Z2575 113),Z6860,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3295 127),(R Z7575 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z706,Z5074,Z706,Z706⟩,⟨(R Z1840 u40 40),Z5956,(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2790,Z7029,Z2790,Z2790⟩,⟨Z3661,Z7761,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4140,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1074,(R Z5356 u106 106),Z1074,Z1074⟩,⟨Z2156,Z6548,Z2156,Z2156⟩,⟨Z3009,(R Z7192 u82 82),Z3009,Z3009⟩⟩,⟨⟨(R Z271 u38 38),Z4492,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1302,(R Z5549 u100 100),Z1302,Z1302⟩,⟨Z2367,(R Z6760 u82 82),Z2367,Z2367⟩,⟨Z3175,(R Z7338 u92 92),Z3175,Z3175⟩⟩,⟨⟨Z512,(R Z4758 u100 100),Z512,Z512⟩,⟨(R u30 Z1525 30),(R Z5735 u106 106),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2647,Z6896,Z2647,Z2647⟩,⟨Z3372,(R Z7644 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z735 15),(R Z5108 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6056 u92 92),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u127 Z2834 127),(R Z7050 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3718,Z7793,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4257,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R Z5377 u100 100),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2229,Z6616,Z2229,Z2229⟩,⟨(R u127 Z3056 127),(R (R Z7228 u82 82) u92 92),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4529,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1366,Z5587,Z1366,Z1366⟩,⟨(R u49 Z2518 49),Z6790,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3228 u94 94),Z7395,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u76 Z604 76),(R Z4816 u100 100),(R u76 Z604 76),(R u76 Z604 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5769 u100 100) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6920 u92 92),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3488,(R Z7665 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),Z5135,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1989,Z6152,Z1989,Z1989⟩,⟨(R u88 Z2889 88),Z7106,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3773,Z7846,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4306,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1224 88),Z5410,(R u88 Z1224 88),(R u88 Z1224 88)⟩,⟨(R u48 Z2259 48),Z6704,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3095,(R Z7260 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u104 Z392 104),(R Z4585 u100 100),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u20 Z1412 20),(R Z5653 u100 100),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2541,(R Z6825 u92 92),Z2541,Z2541⟩,⟨(R u127 Z3257 127),Z7464,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4856,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1811,(R Z5840 u106 106),Z1811,Z1811⟩,⟨(R u113 Z2744 113),(R Z6980 u92 92),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3613,Z7735,Z3613,Z3613⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5156 u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2084,(R Z6228 u82 82),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z7135,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4008,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1045 u23 23),Z5335,(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2144,Z6448,Z2144,Z2144⟩,⟨Z2984,Z7172,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z232 65),Z4440,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1289 30),(R Z5532 u100 100),(R u30 Z1289 30),(R u30 Z1289 30)⟩,⟨Z2344,Z6742,Z2344,Z2344⟩,⟨(R u63 Z3137 63),(R Z7291 u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z480 u12 12),Z4692,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u30 Z1509 30),(R Z5712 u100 100),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R u49 Z2598 49),Z6874,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3317,Z7594,Z3317,Z3317⟩⟩,⟨⟨Z715,(R Z5078 u100 100),Z715,Z715⟩,⟨Z1871,(R Z5981 u92 92),Z1871,Z1871⟩,⟨(R u102 Z2795 102),Z7034,(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3668,Z7765,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4148,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1083,Z5362,Z1083,Z1083⟩,⟨Z2191,Z6560,Z2191,Z2191⟩,⟨(R Z3015 u106 106),(R Z7197 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u102 Z282 102),Z4508,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u30 Z1306 30),Z5565,(R u30 Z1306 30),(R u30 Z1306 30)⟩,⟨(R u102 Z2394 102),(R Z6767 u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u30 Z3196 30),(R Z7342 u92 92),(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4767,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1606,Z5740,Z1606,Z1606⟩,⟨(R u20 Z2660 20),(R Z6901 u82 82),(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3380,(R Z7649 u92 92),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),Z5113,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1956 102),Z6084,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2846 127),Z7058,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3735,Z7813,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4264,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 (R u87 Z1161 87) 88),Z5394,(R u88 (R u87 Z1161 87) 88),(R u88 (R u87 Z1161 87) 88)⟩,⟨Z2236,Z6656,Z2236,Z2236⟩,⟨(R u127 Z3063 127),(R (R Z7233 u82 82) u92 92),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4536,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5602,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R u113 Z2526 113),Z6808,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3234 63),(R Z7424 u92 92),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z613 76),Z4825,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R Z1735 u38 38),(R Z5777 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2706 49),Z6937,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R Z7676 u92 92),Z3496,Z3496⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5140,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R (R Z2002 u40 40) u47 47),Z6168,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u104 Z2897 104),(R Z7112 u92 92),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3814,Z7850,Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z4370,(R u20 Z147 20),(R u20 Z147 20)⟩,⟨Z1254,Z5417,Z1254,Z1254⟩,⟨Z2300,(R Z6714 u82 82),Z2300,Z2300⟩,⟨Z3100,(R Z7264 u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u1 Z414 1),Z4628,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1491,Z5660,Z1491,Z1491⟩,⟨(R u49 Z2545 49),Z6839,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3266 63),Z7479,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4865 u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1815 u100 100),(R Z5846 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2755,Z6997,Z2755,Z2755⟩,⟨Z3619,Z7739,Z3619,Z3619⟩⟩,⟨⟨(R u87 Z960 87),(R Z5175 u106 106),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z2096,Z6264,Z2096,Z2096⟩,⟨(R u113 Z2947 113),Z7142,(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4028,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1052 87),Z5341,(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2148,(R Z6472 u92 92),Z2148,Z2148⟩,⟨Z2990,(R Z7178 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z239 65),Z4460,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1294 30),Z5537,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R u48 Z2349 48),(R Z6749 u82 82),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3151 127),Z7326,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z484,Z4724,Z484,Z484⟩,⟨(R u30 Z1513 30),(R Z5725 u106 106),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u113 Z2623 113),Z6880,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3321,Z7620,Z3321,Z3321⟩⟩,⟨⟨(R Z721 u94 94),Z5083,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1894 u38 38),Z6008,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2799 102),(R Z7038 u82 82),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3686,Z7782,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4164 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1093 30),Z5367,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2211 u47 47),Z6580,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u63 Z3024 63),(R (R Z7215 u82 82) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4514 u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R Z5570 u106 106),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6775,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,Z7361,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z551 79),(R Z4789 u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1659,Z5746,Z1659,Z1659⟩,⟨(R u20 Z2666 20),(R Z6908 u82 82),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3412,(R Z7655 u92 92),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z750 79),(R Z5117 u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6108,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7070 u92 92),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3760,Z7836,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4272,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 (R u87 Z1210 87) 88),(R Z5398 u106 106),(R u88 (R u87 Z1210 87) 88),(R u88 (R u87 Z1210 87) 88)⟩,⟨Z2241,Z6672,Z2241,Z2241⟩,⟨Z3082,(R (R Z7237 u82 82) u92 92),Z3082,Z3082⟩⟩,⟨⟨Z353,Z4546,Z353,Z353⟩,⟨(R u20 Z1396 20),(R Z5614 u100 100),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u113 Z2530 113),Z6814,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7433 u92 92),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4846,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1765,(R Z5782 u100 100),Z1765,Z1765⟩,⟨(R u49 Z2719 49),Z6944,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,(R Z7680 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5145,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u104 Z2009 104),(R (R Z6188 u82 82) u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2903 88),(R Z7116 u92 92),(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3826⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4378,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1264,Z5515,Z1264,Z1264⟩,⟨(R Z2316 u47 47),Z6721,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3111,(R Z7279 u82 82),Z3111,Z3111⟩⟩,⟨⟨(R u65 Z434 65),(R Z4650 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5669 u100 100),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u49 Z2549 49),Z6845,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7485,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z671,(R Z4884 u106 106),Z671,Z671⟩,⟨Z1822,Z5855,Z1822,Z1822⟩,⟨(R Z2777 u38 38),Z7004,(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3637,Z7747,Z3637,Z3637⟩⟩,⟨⟨(R u20 Z972 20),Z5184,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2130 u106 106),Z6288,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z7159,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4126,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1059,Z5351,Z1059,Z1059⟩,⟨Z2152,(R Z6488 u92 92),Z2152,Z2152⟩,⟨Z2998,(R Z7185 u82 82),Z2998,Z2998⟩⟩,⟨⟨Z258,(R Z4474 u100 100),Z258,Z258⟩,⟨Z1298,(R (R Z5544 u100 100) u106 106),Z1298,Z1298⟩,⟨Z2358,(R Z6755 u82 82),Z2358,Z2358⟩,⟨(R u127 Z3162 127),Z7331,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z496 76),Z4752,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u30 Z1517 30),Z5730,(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R u113 Z2634 113),(R Z6884 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z7627,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z727 15),Z5103,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u102 Z1901 102),Z6028,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u63 Z2811 63),(R Z7044 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3703,Z7788,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4178,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1105 88),Z5372,(R u88 Z1105 88),(R u88 Z1105 88)⟩,⟨Z2218,Z6596,Z2218,Z2218⟩,⟨(R u127 Z3045 127),(R Z7222 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z300,Z4524,Z300,Z300⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z5580,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6781 u92 92),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3224,Z7389,Z3224,Z3224⟩⟩,⟨⟨(R u76 Z593 76),Z4798,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5761 u100 100) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2694 u100 100),(R Z6913 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3452,(R Z7659 u92 92),Z3452,Z3452⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5128 u100 100),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6132,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7095 u92 92),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3764,Z7841,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4292,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u87 Z1217 87) 88),Z5405,(R u88 (R u87 Z1217 87) 88),(R u88 (R u87 Z1217 87) 88)⟩,⟨(R u48 Z2248 48),Z6688,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3091,(R Z7253 u82 82),Z3091,Z3091⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4552,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1403 20),(R Z5633 u106 106),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u113 Z2534 113),(R Z6820 u92 92),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3251 127),Z7451,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z633 15),Z4851,(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1789,(R Z5817 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2733 113),(R Z6976 u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3560,(R Z7684 u92 92),Z3560,Z3560⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5151 u100 100),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6212 u82 82),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u49 Z2920 49),Z7131,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3831⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4396 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1273,(R Z5522 u100 100),Z1273,Z1273⟩,⟨Z2326,Z6728,Z2326,Z2326⟩,⟨(R Z3120 u92 92),(R Z7283 u82 82),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4656 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1501 30),(R Z5690 u106 106),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨(R u113 Z2569 113),Z6852,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7570 u92 92),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u30 Z691 30),Z4897,(R u30 Z691 30),(R u30 Z691 30)⟩,⟨Z1832,Z5868,Z1832,Z1832⟩,⟨Z2783,Z7023,Z2783,Z2783⟩,⟨Z3644,Z7757,Z3644,Z3644⟩⟩,⟨⟨(R u20 Z979 20),Z5191,(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2135,Z6328,Z2135,Z2135⟩,⟨Z2968,Z7163,Z2968,Z2968⟩,Z3954⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4005,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z990 20),(R Z5330 u100 100),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2141,Z6436,Z2141,Z2141⟩,⟨Z2978,Z7169,Z2978,Z2978⟩⟩,⟨⟨(R u65 Z225 65),Z4422,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1286,Z5529,Z1286,Z1286⟩,⟨Z2341,(R Z6736 u92 92),Z2341,Z2341⟩,⟨(R u63 Z3127 63),(R Z7288 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,Z4676,Z455,Z455⟩,⟨(R u30 Z1506 30),(R Z5709 u100 100),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨(R Z2593 u82 82),Z6870,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u127 Z3297 127),(R Z7576 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z708,Z5075,Z708,Z708⟩,⟨(R Z1841 u40 40),Z5960,(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨Z2792,Z7031,Z2792,Z2792⟩,⟨Z3663,Z7762,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4142,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,Z5358,Z1076,Z1076⟩,⟨Z2159,Z6552,Z2159,Z2159⟩,⟨(R Z3012 u106 106),(R Z7193 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z272 u38 38),Z4496,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1303,(R Z5550 u100 100),Z1303,Z1303⟩,⟨(R u102 Z2382 102),(R Z6761 u82 82),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3177,(R Z7339 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z525 15),Z4763,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5736 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2652,Z6897,Z2652,Z2652⟩,⟨Z3375,(R Z7646 u92 92),Z3375,Z3375⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z5109,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6064,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u127 Z2837 127),(R Z7051 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3719,Z7794,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4258,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u88 (R u87 Z1156 87) 88),(R Z5379 u100 100),(R u88 (R u87 Z1156 87) 88),(R u88 (R u87 Z1156 87) 88)⟩,⟨Z2230,Z6620,Z2230,Z2230⟩,⟨(R u127 Z3057 127),(R (R Z7229 u82 82) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4532,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1381,(R Z5598 u100 100),Z1381,Z1381⟩,⟨(R u49 Z2521 49),Z6791,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R Z3229 u94 94),Z7396,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4819 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1712,(R (R Z5771 u100 100) u106 106),Z1712,Z1712⟩,⟨(R (R Z2699 u84 84) u100 100),Z6929,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3491,(R Z7673 u92 92),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z766 15),Z5136,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1990,Z6156,Z1990,Z1990⟩,⟨(R u104 Z2891 104),(R Z7108 u92 92),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3774,Z7847,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4308,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u88 (R Z1234 u84 84) 88),Z5411,(R u88 (R Z1234 u84 84) 88),(R u88 (R Z1234 u84 84) 88)⟩,⟨(R u76 Z2278 76),Z6708,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3096,(R Z7261 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4587 u100 100),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1447,(R Z5656 u106 106),Z1447,Z1447⟩,⟨(R u49 Z2542 49),(R Z6826 u92 92),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3258 127),Z7465,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4857,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1812 u100 100),(R Z5841 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2745 113),Z6992,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7736,Z3616,Z3616⟩⟩,⟨⟨(R u20 Z875 20),Z5166,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z2087,(R Z6232 u82 82),Z2087,Z2087⟩,⟨(R u113 Z2940 113),Z7136,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4012 u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u23 23),Z5337,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2145,(R Z6456 u92 92),Z2145,Z2145⟩,⟨Z2986,(R Z7173 u82 82),Z2986,Z2986⟩⟩,⟨⟨(R u65 Z233 65),(R Z4444 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1290,Z5534,Z1290,Z1290⟩,⟨Z2345,Z6745,Z2345,Z2345⟩,⟨(R u63 Z3138 63),(R Z7292 u82 82),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R Z481 u12 12),Z4700,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u30 Z1510 30),(R Z5714 u100 100),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u49 Z2610 49),Z6875,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,Z7602,Z3318,Z3318⟩⟩,⟨⟨(R Z718 u94 94),Z5080,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1885,(R Z5984 u92 92),Z1885,Z1885⟩,⟨(R u102 Z2796 102),Z7035,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3670,Z7766,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4152 u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1084 30),(R Z5363 u100 100),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z2193,Z6564,Z2193,Z2193⟩,⟨(R Z3016 u106 106),(R Z7198 u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u102 Z283 102),Z4510,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u30 Z1307 30),(R Z5566 u106 106),(R u30 Z1307 30),(R u30 Z1307 30)⟩,⟨(R (R Z2397 u106 106) u112 112),Z6769,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u30 Z3197 30),Z7353,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4785,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1631 u24 24),Z5742,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u20 Z2663 20),(R Z6902 u82 82),(R u20 Z2663 20),(R u20 Z2663 20)⟩,⟨Z3395,(R Z7650 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z746 79),Z5114,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1958 102),Z6092,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7062,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3756,Z7833,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z88,Z4266,Z88,Z88⟩,⟨(R u88 (R u87 Z1162 87) 88),Z5395,(R u88 (R u87 Z1162 87) 88),(R u88 (R u87 Z1162 87) 88)⟩,⟨Z2237,Z6660,Z2237,Z2237⟩,⟨Z3071,(R (R Z7234 u82 82) u92 92),Z3071,Z3071⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4542,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5603,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u113 Z2527 113),Z6809,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),(R Z7429 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4827,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1736,(R Z5778 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2707 49),Z6941,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3510,(R Z7677 u92 92),Z3510,Z3510⟩⟩,⟨⟨(R u79 Z786 79),(R Z5141 u106 106),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 Z2004 104),(R Z6172 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u88 Z2898 88),(R Z7113 u92 92),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3816,Z7852,Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z4372,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨Z1259,Z5509,Z1259,Z1259⟩,⟨Z2303,Z6715,Z2303,Z2303⟩,⟨Z3105,(R Z7267 u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u1 Z415 1),Z4632,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1492,Z5661,Z1492,Z1492⟩,⟨(R u49 Z2546 49),Z6842,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7481,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4866 u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1817,(R Z5850 u106 106),Z1817,Z1817⟩,⟨Z2764,Z6998,Z2764,Z2764⟩,⟨Z3620,Z7740,Z3620,Z3620⟩⟩,⟨⟨(R u87 Z961 87),(R Z5176 u106 106),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z2102,Z6272,Z2102,Z2102⟩,⟨(R u113 Z2952 113),Z7144,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4032,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1053 87),(R Z5342 u100 100),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2149,(R Z6476 u92 92),Z2149,Z2149⟩,⟨Z2991,(R Z7182 u82 82),Z2991,Z2991⟩⟩,⟨⟨Z244,Z4464,Z244,Z244⟩,⟨(R u30 Z1295 30),Z5539,(R u30 Z1295 30),(R u30 Z1295 30)⟩,⟨(R u48 Z2351 48),(R Z6751 u82 82),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3152 127),Z7327,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4726,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u30 Z1514 30),Z5726,(R u30 Z1514 30),(R u30 Z1514 30)⟩,⟨(R u113 Z2624 113),Z6881,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,Z7623,Z3322,Z3322⟩⟩,⟨⟨(R Z722 u94 94),Z5085,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1896 u38 38),Z6016,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2801,(R Z7040 u82 82),Z2801,Z2801⟩,⟨Z3688,Z7783,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4168,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u30 Z1094 30),Z5368,(R u30 Z1094 30),(R u30 Z1094 30)⟩,⟨(R Z2212 u47 47),Z6584,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u63 Z3025 63),(R Z7217 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4515 u100 100),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R Z5571 u106 106),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u48 (R (R Z2475 u40 40) u47 47) 48),Z6776,(R u48 (R (R Z2475 u40 40) u47 47) 48),(R u48 (R (R Z2475 u40 40) u47 47) 48)⟩,⟨Z3214,Z7367,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),Z4794,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5750,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u20 Z2667 20),(R Z6909 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3417,(R Z7656 u92 92),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z751 79),(R Z5120 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6112,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2859,Z7077,Z2859,Z2859⟩,⟨Z3761,Z7837,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4274 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 (R u87 Z1211 87) 88),(R Z5400 u106 106),(R u88 (R u87 Z1211 87) 88),(R u88 (R u87 Z1211 87) 88)⟩,⟨Z2242,Z6676,Z2242,Z2242⟩,⟨Z3085,(R Z7248 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R Z375 u40 40),Z4549,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1398,(R Z5615 u100 100),Z1398,Z1398⟩,⟨(R u113 Z2531 113),Z6815,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3248 127),Z7444,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z618,Z4847,Z618,Z618⟩,⟨Z1770,(R Z5786 u100 100),Z1770,Z1770⟩,⟨(R u113 Z2727 113),Z6970,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3525,(R Z7681 u92 92),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z792 79),Z5146,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u104 Z2010 104),(R Z6196 u82 82),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7117 u92 92),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩,Z3828⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4380,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1265,Z5516,Z1265,Z1265⟩,⟨(R Z2317 u47 47),Z6722,(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨Z3114,(R Z7280 u82 82),Z3114,Z3114⟩⟩,⟨⟨(R u65 Z437 65),(R Z4651 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5670 u100 100),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u49 Z2550 49),Z6846,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3271 63),Z7486,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u30 Z688 30),(R Z4886 u106 106),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1826,Z5856,Z1826,Z1826⟩,⟨(R Z2778 u38 38),Z7006,(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3639,Z7754,Z3639,Z3639⟩⟩,⟨⟨(R u20 Z973 20),Z5185,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2131 u106 106),Z6292,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z7160,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4128,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z1063 87),Z5352,(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2153,(R Z6492 u92 92),Z2153,Z2153⟩,⟨Z3002,(R Z7186 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z261,(R Z4476 u100 100),Z261,Z261⟩,⟨(R u30 Z1299 30),(R Z5545 u100 100),(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u48 Z2360 48),(R Z6756 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3163 127),(R Z7333 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z497 76),Z4754,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u30 Z1518 30),Z5731,(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u113 Z2635 113),(R Z6889 u92 92),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,Z7631,Z3326,Z3326⟩⟩,⟨⟨(R u15 Z728 15),Z5104,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1906 102),Z6032,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),(R Z7047 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,Z7789,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4180,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u88 Z1106 88),(R Z5374 u100 100),(R u88 Z1106 88),(R u88 Z1106 88)⟩,⟨Z2219,Z6600,Z2219,Z2219⟩,⟨(R u127 Z3049 127),(R Z7223 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4525 u106 106),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1341,Z5584,Z1341,Z1341⟩,⟨(R u48 (R (R Z2479 u40 40) u47 47) 48),Z6783,(R u48 (R (R Z2479 u40 40) u47 47) 48),(R u48 (R (R Z2479 u40 40) u47 47) 48)⟩,⟨(R Z3225 u94 94),Z7390,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u76 Z595 76),Z4813,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5766 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2695 u84 84),(R Z6914 u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3464,(R Z7662 u92 92),Z3464,Z3464⟩⟩,⟨⟨Z758,(R Z5131 u106 106),Z758,Z758⟩,⟨(R u102 Z1968 102),Z6136,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z7097,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3765,Z7843,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4296,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u87 Z1218 87) 88),Z5406,(R u88 (R u87 Z1218 87) 88),(R u88 (R u87 Z1218 87) 88)⟩,⟨Z2250,Z6692,Z2250,Z2250⟩,⟨Z3092,(R Z7254 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4564 u100 100) u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u20 Z1405 20),(R Z5635 u106 106),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u113 Z2535 113),(R Z6821 u92 92),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3253 127),Z7457,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4852 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1791,(R Z5821 u106 106),Z1791,Z1791⟩,⟨(R u113 Z2738 113),(R Z6977 u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3575,(R Z7685 u92 92),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5152 u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6216 u82 82),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u49 Z2921 49),Z7132,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4414,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1280,Z5524,Z1280,Z1280⟩,⟨Z2327,Z6729,Z2327,Z2327⟩,⟨(R Z3121 u92 92),(R Z7284 u82 82),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4664 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u30 Z1502 30),(R Z5691 u106 106),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u113 Z2570 113),Z6853,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3291 127),(R Z7572 u92 92),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,Z4901,Z693,Z693⟩,⟨Z1833,Z5872,Z1833,Z1833⟩,⟨(R u102 Z2787 102),Z7026,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3649,Z7758,Z3649,Z3649⟩⟩,⟨⟨(R u20 Z980 20),Z5192,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2137,Z6344,Z2137,Z2137⟩,⟨Z2971,Z7164,Z2971,Z2971⟩,Z3966⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4006,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u20 Z993 20) u24 24),(R Z5333 u106 106),(R (R u20 Z993 20) u24 24),(R (R u20 Z993 20) u24 24)⟩,⟨Z2142,Z6440,Z2142,Z2142⟩,⟨Z2979,Z7170,Z2979,Z2979⟩⟩,⟨⟨(R u65 Z226 65),Z4424,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1287,Z5530,Z1287,Z1287⟩,⟨Z2342,Z6738,Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z7289 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,Z4684,Z459,Z459⟩,⟨(R u30 Z1507 30),(R (R Z5710 u100 100) u106 106),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2594,Z6871,Z2594,Z2594⟩,⟨(R u127 Z3299 127),(R Z7577 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z710,Z5076,Z710,Z710⟩,⟨(R Z1843 u40 40),(R Z5964 u82 82),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u102 Z2793 102),Z7032,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3665,Z7763,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4144,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1081 30),Z5360,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2162,Z6553,Z2162,Z2162⟩,⟨Z3013,(R Z7194 u82 82),Z3013,Z3013⟩⟩,⟨⟨(R Z273 u38 38),Z4502,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1304,Z5563,Z1304,Z1304⟩,⟨(R u102 Z2383 102),(R Z6762 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,(R Z7340 u92 92),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z531 15),Z4765,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5737 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u20 Z2654 20),Z6899,(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3376,(R Z7647 u92 92),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z742 79),Z5110,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6068,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u127 Z2840 127),(R Z7052 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3722,Z7795,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4259,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 (R u87 Z1158 87) 88),(R Z5380 u100 100),(R u88 (R u87 Z1158 87) 88),(R u88 (R u87 Z1158 87) 88)⟩,⟨Z2231,Z6624,Z2231,Z2231⟩,⟨(R u127 Z3061 127),(R (R Z7230 u82 82) u92 92),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z4533,(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨Z1382,Z5600,Z1382,Z1382⟩,⟨(R u49 Z2524 49),Z6792,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),Z7397,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z609 76),Z4823,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1733 u38 38),(R (R Z5772 u100 100) u106 106),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2700,Z6930,Z2700,Z2700⟩,⟨Z3493,(R Z7674 u92 92),Z3493,Z3493⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z5137,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R (R Z1999 u40 40) u47 47),Z6160,(R (R Z1999 u40 40) u47 47),(R (R Z1999 u40 40) u47 47)⟩,⟨(R u88 Z2892 88),(R Z7109 u92 92),(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3810,Z7848,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z139,Z4310,Z139,Z139⟩,⟨Z1235,Z5415,Z1235,Z1235⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z6712,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3097,(R Z7262 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4588 u100 100),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u30 Z1452 30),Z5657,(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨(R u49 Z2543 49),(R Z6827 u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7475,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4858,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1813 u100 100),(R Z5842 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2750,Z6995,Z2750,Z2750⟩,⟨Z3617,Z7737,Z3617,Z3617⟩⟩,⟨⟨Z889,(R Z5172 u106 106),Z889,Z889⟩,⟨Z2089,(R Z6248 u92 92),Z2089,Z2089⟩,⟨(R u113 Z2943 113),Z7139,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4020,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1048,Z5338,Z1048,Z1048⟩,⟨Z2146,(R Z6460 u92 92),Z2146,Z2146⟩,⟨Z2988,(R Z7175 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z237 65),Z4452,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1292,(R Z5535 u106 106),Z1292,Z1292⟩,⟨Z2347,Z6747,Z2347,Z2347⟩,⟨(R u63 Z3139 63),Z7304,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R Z482 u12 12),Z4704,(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u30 Z1511 30),(R Z5715 u100 100),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u113 Z2621 113),Z6877,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,Z7618,Z3319,Z3319⟩⟩,⟨⟨Z719,(R Z5081 u106 106),Z719,Z719⟩,⟨Z1886,Z5992,Z1886,Z1886⟩,⟨Z2797,Z7036,Z2797,Z2797⟩,⟨Z3680,Z7767,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4160,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1085 30),Z5365,(R u30 Z1085 30),(R u30 Z1085 30)⟩,⟨Z2199,Z6568,Z2199,Z2199⟩,⟨(R Z3017 u106 106),(R Z7199 u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u102 Z288 102),Z4512,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1308,(R Z5567 u106 106),Z1308,Z1308⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6773,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3198,Z7356,Z3198,Z3198⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4786,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u88 Z1652 88),Z5744,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨Z2664,(R (R Z6905 u82 82) u92 92),Z2664,Z2664⟩,⟨Z3397,(R Z7651 u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z747 79),Z5115,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1960 102),Z6100,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2849 127),Z7065,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,Z7834,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4268,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1174 87),Z5396,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2238,Z6664,Z2238,Z2238⟩,⟨Z3073,(R (R Z7235 u82 82) u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z344 79),Z4544,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5605,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u113 Z2528 113),Z6812,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),(R Z7431 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4836,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1737 u38 38),(R Z5780 u100 100),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2712 49),Z6942,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3517,(R Z7678 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z787 79),Z5142,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z2006 104),(R Z6176 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2900 88),(R Z7114 u92 92),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3817⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4374,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1260,Z5510,Z1260,Z1260⟩,⟨Z2312,Z6716,Z2312,Z2312⟩,⟨Z3108,(R Z7271 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z424 1),Z4644,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1493,Z5662,Z1493,Z1493⟩,⟨(R u49 Z2547 49),Z6843,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3268 63),Z7482,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4867 u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1820,(R Z5851 u106 106),Z1820,Z1820⟩,⟨Z2768,Z6999,Z2768,Z2768⟩,⟨Z3632,Z7744,Z3632,Z3632⟩⟩,⟨⟨(R u87 Z962 87),(R Z5177 u106 106),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨Z2107,Z6280,Z2107,Z2107⟩,⟨(R u113 Z2953 113),Z7151,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4044,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1057,Z5349,Z1057,Z1057⟩,⟨Z2150,(R Z6480 u92 92),Z2150,Z2150⟩,⟨Z2992,(R Z7183 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z247,Z4468,Z247,Z247⟩,⟨Z1296,Z5540,Z1296,Z1296⟩,⟨(R u48 Z2352 48),(R (R Z6752 u82 82) u92 92),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3153 127),Z7328,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4728,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u30 Z1515 30),Z5727,(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u113 Z2632 113),Z6882,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,Z7624,Z3323,Z3323⟩⟩,⟨⟨(R Z723 u94 94),Z5086,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u102 Z1899 102),Z6020,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2806,(R (R Z7041 u82 82) u92 92),Z2806,Z2806⟩,⟨Z3697,Z7786,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4170,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1095,Z5370,Z1095,Z1095⟩,⟨(R Z2214 u47 47),Z6588,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u63 Z3030 63),(R Z7218 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4516 u100 100),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5576,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R u48 (R (R Z2476 u40 40) u47 47) 48),Z6777,(R u48 (R (R Z2476 u40 40) u47 47) 48),(R u48 (R (R Z2476 u40 40) u47 47) 48)⟩,⟨Z3215,Z7385,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),Z4796,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5751,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2678,(R Z6911 u82 82),Z2678,Z2678⟩,⟨Z3418,(R Z7657 u92 92),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z753 79),Z5125,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6120,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R Z2880 u40 40),Z7080,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3762,Z7839,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4276 u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R u87 Z1212 87) 88),(R Z5401 u106 106),(R u88 (R u87 Z1212 87) 88),(R u88 (R u87 Z1212 87) 88)⟩,⟨(R u48 Z2243 48),Z6680,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3086,(R Z7251 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4550,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u20 Z1399 20),(R Z5616 u100 100),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R u113 Z2532 113),Z6817,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3249 127),Z7449,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4848,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1771,(R Z5787 u100 100),Z1771,Z1771⟩,⟨(R u113 Z2731 113),(R Z6972 u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3553,(R Z7682 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5147,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2029,(R Z6200 u82 82),Z2029,Z2029⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7128,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4382 u100 100),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1267,Z5519,Z1267,Z1267⟩,⟨(R Z2318 u47 47),Z6723,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3118,(R Z7281 u82 82),Z3118,Z3118⟩⟩,⟨⟨(R u65 Z440 65),(R Z4652 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5671 u100 100),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R u49 Z2551 49),Z6847,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R Z7568 u92 92),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z689,(R Z4887 u106 106),Z689,Z689⟩,⟨Z1827,Z5862,Z1827,Z1827⟩,⟨(R Z2779 u38 38),Z7007,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3641,Z7755,Z3641,Z3641⟩⟩,⟨⟨(R u20 Z974 20),Z5186,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2133 u106 106),(R Z6304 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,Z7161,Z2965,Z2965⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4136,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z1064 87),(R Z5353 u100 100),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2154,Z6536,Z2154,Z2154⟩,⟨Z3004,(R Z7187 u82 82),Z3004,Z3004⟩⟩,⟨⟨(R Z269 u38 38),Z4484,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u30 Z1300 30),(R Z5546 u100 100),(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u48 Z2361 48),(R Z6758 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3164 127),(R Z7335 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 Z499 76),Z4756,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u30 Z1519 30),(R Z5732 u106 106),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u113 Z2636 113),Z6891,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z7632,Z3327,Z3327⟩⟩,⟨⟨(R u15 Z731 15),(R Z5105 u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R Z6036 u82 82),Z1923,Z1923⟩,⟨(R u63 Z2820 63),(R Z7048 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3708,Z7790,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4184,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1112,(R (R Z5375 u100 100) u106 106),Z1112,Z1112⟩,⟨Z2223,Z6608,Z2223,Z2223⟩,⟨(R u127 Z3050 127),(R Z7224 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4526 u106 106),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1343,Z5585,Z1343,Z1343⟩,⟨(R u49 Z2510 49),Z6784,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R Z3226 u94 94),Z7391,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u76 Z600 76),Z4814,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5767 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6915 u82 82),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3465,(R Z7663 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z760 15),Z5132,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1975 102),Z6140,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z7101,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3769,Z7844,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4302,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1222 88),Z5407,(R u88 Z1222 88),(R u88 Z1222 88)⟩,⟨(R u48 Z2253 48),Z6696,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3093,(R Z7255 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R Z4568 u100 100),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1407,(R Z5636 u106 106),Z1407,Z1407⟩,⟨(R u113 Z2537 113),(R Z6823 u92 92),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3254 127),Z7458,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4853,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1808,Z5831,Z1808,Z1808⟩,⟨(R u113 Z2739 113),(R Z6978 u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3598,(R Z7686 u92 92),Z3598,Z3598⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5154 u100 100),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z6220 u82 82),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2927 49),Z7133,(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4416,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1282,(R Z5525 u106 106),Z1282,Z1282⟩,⟨Z2328,Z6730,Z2328,Z2328⟩,⟨(R Z3122 u92 92),(R Z7285 u82 82),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4665 u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1503 30),(R Z5692 u106 106),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨(R u113 Z2572 113),Z6854,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3292 127),(R Z7573 u92 92),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,Z4902,Z702,Z702⟩,⟨Z1834,Z5882,Z1834,Z1834⟩,⟨Z2788,Z7027,Z2788,Z2788⟩,⟨Z3654,Z7759,Z3654,Z3654⟩⟩,⟨⟨(R u20 Z984 20),Z5327,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2138,(R Z6404 u92 92),Z2138,Z2138⟩,⟨Z2972,Z7165,Z2972,Z2972⟩,Z3970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32319 ok32319)
