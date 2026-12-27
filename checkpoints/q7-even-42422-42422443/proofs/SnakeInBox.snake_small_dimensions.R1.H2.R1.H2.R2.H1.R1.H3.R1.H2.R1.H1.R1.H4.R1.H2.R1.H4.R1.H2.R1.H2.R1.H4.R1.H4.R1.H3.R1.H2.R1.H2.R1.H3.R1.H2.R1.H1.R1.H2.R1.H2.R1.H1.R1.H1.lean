import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s37227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 9003074032256896827400) (lf 57349)) (node (lf 778263) (lf 981891933633462330) (lf 1098997064119550000) (lf 778263)) (node (lf 178125514752004) (lf 12215189558) (lf 178125514752004) (lf 178125514752004)) (node (lf 15772246187) (lf 1004406082137194534) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731907719) (lf 3195211) (lf 7969741118750436147220) (lf 9731907719)) (node (lf 12550791339) (lf 837748699420622864) (lf 972878680488017976) (lf 12550791339)) (node (lf 61028331806795) (lf 138550143057966) (lf 61028331806795) (lf 61028331806795)) (node (lf 16443662547) (lf 122607492530226) (lf 16443662547) (lf 16443662547))) (node (node (lf 44531361898509) (lf 3195253) (lf 990873288056635412) (lf 44531361898509)) (node (lf 499769) (lf 9664462864) (lf 9002983996548232970314) (lf 499769)) (node (lf 53332287348761) (lf 981897974907617358) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615731) (lf 108864469598278) (lf 8389615731) (lf 8389615731))) (node (node (lf 48932092846101) (lf 107213659275292) (lf 8707746001783609655338) (lf 48932092846101)) (node (lf 138001394393259) (lf 16643981336) (lf 138001394393259) (lf 138001394393259)) (node (lf 1990885) (lf 1062954524547579912) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 1099008066416705644) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1204363) (lf 3326247) (lf 7231889365801174908940) (lf 1204363)) (node (lf 8191210140627507527822) (lf 1080969474624847936) (lf 7969840214434912895026) (lf 8191210140627507527822)) (node (lf 15503909063) (lf 105564391342144) (lf 15503909063) (lf 15503909063)) (node (lf 16175177957) (lf 860288695306485802) (lf 16175177957) (lf 16175177957))) (node (node (lf 9597722763) (lf 3162451) (lf 81369229557780) (lf 9597722763)) (node (lf 15839232140) (lf 8043483056850111528976) (lf 8707746011679214305340) (lf 15839232140)) (node (lf 8781650092016033906830) (lf 113261912113206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 138555110105330) (lf 1004423675531460664) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 79724123619464) (lf 3359103) (lf 972868784883105830) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 783712100156669976) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357895706) (lf 138553095848026) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2072701) (lf 972888583004946506) (lf 2072701) (lf 2072701))) (node (node (lf 6107127819) (lf 1080953531236483100) (lf 882806686598234160) (lf 6107127819)) (node (lf 8389140541) (lf 1080956280015552540) (lf 8389140541) (lf 8389140541)) (node (lf 860261) (lf 891817738975625228) (lf 860261) (lf 860261)) (node (lf 8657969249) (lf 7453151213295266594824) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 8707664920497642422284) (lf 9463472261)) (node (lf 1368227) (lf 1335392) (lf 945853783786258482) (lf 1368227)) (node (lf 50033081278475) (lf 1080981569588297814) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 107758515421232) (lf 16040943823) (lf 16040943823))) (node (node (lf 1206980094170578948) (lf 3342685) (lf 7231952420594004721684) (lf 1206980094170578948)) (node (lf 1071961176664227982) (lf 6715398548333900709904) (lf 8707836083671761879100) (lf 1071961176664227982)) (node (lf 12470512453668770955282) (lf 927843784262795322) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577880279) (lf 1004423675799896124) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 864780748316999696) (lf 882796791798988838) (lf 14161436819)) (node (lf 4362543159) (lf 138549740404760) (lf 4362543159) (lf 4362543159)) (node (lf 1567320846489067548) (lf 1117024657037197408) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 139105067180221) (lf 122610311200848) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51129237020685) (lf 119858043052122) (lf 1062952873400696880) (lf 51129237020685)) (node (lf 516151) (lf 105563585773596) (lf 516151) (lf 516151)) (node (lf 7986798663) (lf 860278798225293332) (lf 7986798663) (lf 7986798663)) (node (lf 3260675) (lf 1062924286098276360) (lf 3260675) (lf 3260675)))) (node (node (node (lf 10134560903) (lf 3506497) (lf 882782499758440460) (lf 10134560903)) (node (lf 6715398561535624495238) (lf 131952334995552) (lf 8117414170323392626744) (lf 6715398561535624495238)) (node (lf 13624713357) (lf 837765194645454894) (lf 13624713357) (lf 13624713357)) (node (lf 111225898279995991730552880) (lf 134153237332016) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 3154239499) (lf 3228009) (lf 846758100785922068) (lf 3154239499)) (node (lf 133603213631667) (lf 837748701971038224) (lf 972885278631592004) (lf 133603213631667)) (node (lf 47834326425623) (lf 131954281152576) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643749955258445145505848) (lf 972885278027612228) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1677910035) (lf 105564055535640) (lf 801734195516145706) (lf 1677910035)) (node (lf 136352328261814) (lf 12482723864) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332555735073) (lf 860288693024784392) (lf 53332555735073) (lf 53332555735073)) (node (lf 1056891) (lf 990910678095855704) (lf 1056891) (lf 1056891))) (node (node (lf 121506572181645) (lf 927848737836482614) (lf 972888576092618800) (lf 121506572181645)) (node (lf 141300197695649) (lf 8855419025868775440412) (lf 141300197695649) (lf 141300197695649)) (node (lf 7449976939) (lf 1004418175557320724) (lf 7449976939) (lf 7449976939)) (node (lf 3375377) (lf 7231970428395444469768) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 155655) (lf 3473695) (lf 6789068428839538032652) (lf 155655)) (node (lf 1319055) (lf 1080971125435793466) (lf 129749620686896) (lf 1319055)) (node (lf 1876165) (lf 1116992774421282870) (lf 1876165) (lf 1876165)) (node (lf 68727060930661) (lf 1004413778718703654) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 11342585993) (lf 3342667) (lf 6936741465019331723284) (lf 11342585993)) (node (lf 15772115115) (lf 963849490866044944) (lf 1098979471933440056) (lf 15772115115)) (node (lf 100948774286038799349235726) (lf 981880382721572910) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846315731) (lf 1004423675128807474) (lf 16846315731) (lf 16846315731))) (node (node (lf 26939175837705) (lf 3424633) (lf 8117540251321749930004) (lf 26939175837705)) (node (lf 499733) (lf 963849491537641488) (lf 120953259130960) (lf 499733)) (node (lf 1549291054346977304) (lf 1117005965339394126) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8255266907) (lf 972886383981690950) (lf 8255266907) (lf 8255266907))) (node (node (lf 84628054252200188107210772) (lf 878304192388087836) (lf 828760191729549360) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 119853210615832) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990887) (lf 1004384090159480844) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 6936606350433440595976) (lf 1958111) (lf 1958111)))) (node (node (node (lf 7158066364012550996100) (lf 3309867) (lf 882782497342357516) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 13826023502) (lf 9002857882564526833714) (lf 4362346525)) (node (lf 14564253893) (lf 13825802318) (lf 14564253893) (lf 14564253893)) (node (lf 16980484325) (lf 1004411579963850794) (lf 16980484325) (lf 16980484325))) (node (node (lf 11476787339) (lf 3293523) (lf 1062930883168043028) (lf 11476787339)) (node (lf 61026184060967) (lf 9297861653864642740240) (lf 9002902924058358759484) (lf 61026184060967)) (node (lf 62128917192721) (lf 12214599734) (lf 62128917192721) (lf 62128917192721)) (node (lf 2023543) (lf 1098983324787834936) (lf 2023543) (lf 2023543))) (node (node (lf 3422724115) (lf 3473791) (lf 6936777503711955402790) (lf 3422724115)) (node (lf 101717107957927) (lf 1080949679992307736) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 136355548954736) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 122609103339594) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 972878680487821360) (lf 12550643867)) (node (lf 106115557187741) (lf 95667980976156) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564549) (lf 105012756348940) (lf 7852564549) (lf 7852564549)) (node (lf 17249050865) (lf 8117233999950018412552) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 13221601413) (lf 3506487) (lf 7969822179145682452492) (lf 13221601413)) (node (lf 1368103) (lf 16107044931) (lf 1062947375842721842) (lf 1368103)) (node (lf 12175328519691862294538) (lf 136350717116512) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 111063492804656) (lf 16040714415) (lf 16040714415))) (node (node (lf 10537246859) (lf 3440993) (lf 7969822183543728963604) (lf 10537246859)) (node (lf 62125695688721) (lf 783705506442493968) (lf 1062952873401057340) (lf 62125695688721)) (node (lf 133605361344659) (lf 131953878499386) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 891820491177246788) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946329107) (lf 981874338628845584) (lf 891803991053746214) (lf 1946329107)) (node (lf 66524816023607) (lf 11677319192) (lf 66524816023607) (lf 66524816023607)) (node (lf 138553297944732) (lf 122606687084582) (lf 138553297944732) (lf 138553297944732)) (node (lf 141304224653533) (lf 129755190755408) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85837127537679366701088780) (lf 131952670957680) (lf 107757508788272) (lf 85837127537679366701088780)) (node (lf 1564855) (lf 113260167282716) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 122605479002132) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 7453286321284087955464) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355835527) (lf 3195205) (lf 990868890010124300) (lf 13355835527)) (node (lf 101716168335497) (lf 138549404860512) (lf 7969876246530466807864) (lf 101716168335497)) (node (lf 15906611397) (lf 105564793733166) (lf 15906611397) (lf 15906611397)) (node (lf 140753663541484) (lf 1004403883919212594) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 9731956875) (lf 3195245) (lf 882786896194338836) (lf 9731956875)) (node (lf 1089973376620322978) (lf 7896071233846752313360) (lf 8707854102468317904964) (lf 1089973376620322978)) (node (lf 119311441748119) (lf 981890278326222912) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775325369) (lf 107759119401023) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3691175955) (lf 117658683621400) (lf 972870983906361386) (lf 3691175955)) (node (lf 1531963) (lf 1080969471201902616) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537184) (lf 1004411577682149384) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 1062968272133914712) (lf 1007735) (lf 1007735))) (node (node (lf 8117288054694580748428) (lf 981891933365026870) (lf 1098989367538040880) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 819750800967778350) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7449960523) (lf 122605479460884) (lf 7449960523) (lf 7449960523)) (node (lf 3522833) (lf 846751503716155400) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 666609716033650700) (lf 1138821)) (node (lf 1269903) (lf 1135014320964337722) (lf 828760193340211250) (lf 1269903)) (node (lf 47834057990151) (lf 981886984623177786) (lf 47834057990151) (lf 47834057990151)) (node (lf 1639378441600868458) (lf 1004423674323501094) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1812045835) (lf 3490127) (lf 765693307493105684) (lf 1812045835)) (node (lf 15906349227) (lf 1134986279256260624) (lf 9002983986652628320312) (lf 15906349227)) (node (lf 131405532717255) (lf 9150666020136072118318) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 1099000916571226162) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398537) (lf 3187075) (lf 9003001981259928535060) (lf 44533509398537)) (node (lf 11363716799950966112276) (lf 9298140877041540218896) (lf 1099008059235991632) (lf 11363716799950966112276)) (node (lf 51133398278219) (lf 119861129461846) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 122608834904134) (lf 16980599003) (lf 16980599003))) (node (node (lf 1269787) (lf 10940022812) (lf 909824986230177840) (lf 1269787)) (node (lf 1548349) (lf 1135039055815114776) (lf 1548349) (lf 1548349)) (node (lf 1925315) (lf 105012756086796) (lf 1925315) (lf 1925315)) (node (lf 2105473) (lf 9002641686692668473352) (lf 2105473) (lf 2105473)))) (node (node (node (lf 73733) (lf 3506479) (lf 76972793659404) (lf 73733)) (node (lf 6509830169) (lf 1080977171206242382) (lf 882803390479368242) (lf 6509830169)) (node (lf 14497136836) (lf 1135020367070330958) (lf 14497136836) (lf 14497136836)) (node (lf 7584211023) (lf 1004423674591936554) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 3227993) (lf 7305712375291212873748) (lf 7453250302387237781643)) (node (lf 91277957943849737030778894) (lf 864783497096069136) (lf 9002920938456868274236) (lf 91277957943849737030778894)) (node (lf 1513271053890756624) (lf 8855401025763917086774) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 8121147447) (lf 1004410481660166204) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 113260637044803) (lf 9002812839971183280166) (lf 5570453523)) (node (lf 100617327796375) (lf 105564391079960) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 1080981565830070358) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658419772) (lf 115461539381328) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12550627467) (lf 102265857007674) (lf 1098979471933243440) (lf 12550627467)) (node (lf 139100906021021) (lf 9150368772665060474908) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906676933) (lf 972882532268441612) (lf 15906676933) (lf 15906676933)) (node (lf 17248952513) (lf 801715503818473480) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1543577607) (lf 3440955) (lf 846753701128798220) (lf 1543577607)) (node (lf 10847144912193109417990) (lf 16912769148) (lf 9002983983354093436978) (lf 10847144912193109417990)) (node (lf 13893197963) (lf 1135043456814514296) (lf 13893197963) (lf 13893197963)) (node (lf 62129856913457) (lf 115461539381296) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10537279629) (lf 3539297) (lf 9002839851673342902292) (lf 10537279629)) (node (lf 1369155862660497424) (lf 7084369458605781860368) (lf 9002902928456405270596) (lf 1369155862660497424)) (node (lf 1089990970752647314) (lf 9150666026733141884986) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122665) (lf 909834883244310596) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10182728842672787832836) (lf 1134996725959720976) (lf 990883183661285414) (lf 10182728842672787832836)) (node (lf 8120639513) (lf 1116988373152940056) (lf 8120639513) (lf 8120639513)) (node (lf 778327) (lf 14966128703) (lf 778327) (lf 778327)) (node (lf 139104664395965) (lf 134148203995216) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736230924) (lf 138551552704636) (lf 1062957271447273520) (lf 85837127663781805736230924)) (node (lf 70922862534705) (lf 119857237147676) (lf 70922862534705) (lf 70922862534705)) (node (lf 1108016365720617126) (lf 882810540257738772) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3227913) (lf 801715507442368520) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3342661) (lf 972854492306014220) (lf 1122313)) (node (lf 101166412513416) (lf 1135039058432458864) (lf 891813886658396216) (lf 101166412513416)) (node (lf 129757137682628) (lf 9298023799943902789678) (lf 129757137682628) (lf 129757137682628)) (node (lf 7852679251) (lf 882803389875388466) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 3342701) (lf 9002893894868871446548) (lf 11745222795)) (node (lf 466995) (lf 9298023783451228373008) (lf 9003074065242245660740) (lf 466995)) (node (lf 118211661586583) (lf 117661569302606) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956054201) (lf 1062957277017636932) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 12282159239) (lf 13087014936) (lf 6936777505910978658346) (lf 12282159239)) (node (lf 67623924883483) (lf 963883575726948376) (lf 67623924883483) (lf 67623924883483)) (node (lf 876645) (lf 74773166686216) (lf 876645) (lf 876645)) (node (lf 2105595) (lf 122610311299164) (lf 2105595) (lf 2105595))) (node (node (lf 8117414157133615890572) (lf 1080971125167358006) (lf 6979977264) (lf 8117414157133615890572)) (node (lf 614467) (lf 11678318638) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 1099000914557960212) (lf 16040960235) (lf 16040960235)) (node (lf 3408153) (lf 9002893888271801679880) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 8707529812508821061644) (lf 1138823)) (node (lf 1564823) (lf 13087801408) (lf 8707691962986127622194) (lf 1564823)) (node (lf 12027736546106338197510) (lf 1135009371954053178) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16980484331) (lf 1098983323579875366) (lf 16980484331) (lf 16980484331))) (node (node (lf 5033287691) (lf 3244369) (lf 846758097833033748) (lf 5033287691)) (node (lf 15839232170) (lf 6862891436130552741904) (lf 882808886426894396) (lf 15839232170)) (node (lf 1071978770998051014) (lf 105565330604086) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 139104933028083) (lf 1004411580903374904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 82209907429036952849072140) (lf 3416479) (lf 828753594659766310) (lf 82209907429036952849072140)) (node (lf 65424767508519) (lf 9150666003643397701648) (lf 9003074076237361938520) (lf 65424767508519)) (node (lf 51133398212635) (lf 138552827412566) (lf 51133398212635) (lf 51133398212635)) (node (lf 16846250203) (lf 111063492853834) (lf 16846250203) (lf 16846250203))) (node (node (lf 6107144219) (lf 981874339434151964) (lf 97863514603568) (lf 6107144219)) (node (lf 4094124061) (lf 864783497901375516) (lf 4094124061) (lf 4094124061)) (node (lf 1876069) (lf 1004406080392364044) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 6789068426640514777096) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 4630618117) (lf 3326257) (lf 7231925394598193938444) (lf 4630618117)) (node (lf 10805813393) (lf 14362632278) (lf 8707755013380910923826) (lf 10805813393)) (node (lf 14497136776) (lf 16107503728) (lf 14497136776) (lf 14497136776)) (node (lf 16175194347) (lf 105015306240048) (lf 16175194347) (lf 16175194347))) (node (node (lf 9887580933094851559428) (lf 3539291) (lf 801722104512135188) (lf 9887580933094851559428)) (node (lf 131403384938639) (lf 92368641196048) (lf 1062952873400860732) (lf 131403384938639)) (node (lf 63227757748243) (lf 9150666024534118629430) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130803) (lf 122608163618876) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 7231970444888118886438) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 119858042454040) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057693) (lf 1080983764853325914) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 118753631862864) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1286173) (lf 113262785265742) (lf 103359462211632) (lf 1286173)) (node (lf 16980091037) (lf 7084387479601361141788) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 122604942589964) (lf 7449944167) (lf 7449944167)) (node (lf 3195139) (lf 74772159791112) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617434119) (lf 3375425) (lf 7305793435686459179020) (lf 2617434119)) (node (lf 100616656707719) (lf 119859854442586) (lf 1098976173398753330) (lf 100616656707719)) (node (lf 129207314800843) (lf 8855256906177794457646) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129722499121) (lf 12818645040) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1286285) (lf 3309923) (lf 846758099175309332) (lf 1286285)) (node (lf 3959840787) (lf 9150404794865009737744) (lf 990899676335702084) (lf 3959840787)) (node (lf 65426915254355) (lf 8855365002464456196160) (lf 65426915254355) (lf 65426915254355)) (node (lf 70926621024345) (lf 107758515519556) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 10000416900) (lf 13087604760) (lf 972868785957175334) (lf 10000416900)) (node (lf 136901614297257) (lf 981884780365135896) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827023) (lf 860280996443275272) (lf 1827023) (lf 1827023)) (node (lf 9445872513900345000124) (lf 1004423677276291154) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 103914654638229) (lf 107214061436974) (lf 108858631045168) (lf 103914654638229)) (node (lf 96718788228421268288176160) (lf 138548935098396) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1621361843598311524) (lf 1004413777510744084) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3195149) (lf 828737103596027912) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188959098322862084) (lf 3260743) (lf 747678905225494548) (lf 1188959098322862084)) (node (lf 32438747488267) (lf 702640708586242064) (lf 7969903268128231079992) (lf 32438747488267)) (node (lf 1062970471896088716) (lf 119858445107246) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 8255332435) (lf 909832140035276850) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892968591) (lf 3482023) (lf 909808495569223700) (lf 13892968591)) (node (lf 7852236851) (lf 9150512881256066826256) (lf 9002983994349209714758) (lf 7852236851)) (node (lf 9076798002144061472918) (lf 136353267253326) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1121531563521802424) (lf 1098986069003329604) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945346069) (lf 136352529055768) (lf 9002857878166480322602) (lf 48929945346069)) (node (lf 94905178124558541550600218) (lf 14362001432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 1004421473286946824) (lf 942187) (lf 942187)) (node (lf 2105535) (lf 129757338239080) (lf 2105535) (lf 2105535))) (node (node (lf 221207) (lf 864793393975787578) (lf 1062964968028782640) (lf 221207)) (node (lf 1663171) (lf 1116988376374771758) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 860285396503117862) (lf 16040943819) (lf 16040943819)) (node (lf 3375389) (lf 1062924286098538504) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 6124985642184786214924) (lf 90117)) (node (lf 86441664369572614215221262) (lf 102265520914490) (lf 120953259130928) (lf 86441664369572614215221262)) (node (lf 1459221259480481796) (lf 963870387090407478) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 1004410480183771174) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11342520455) (lf 3244363) (lf 8707610881700160389140) (lf 11342520455)) (node (lf 11745452171) (lf 864770297587499024) (lf 990893079265935416) (lf 11745452171)) (node (lf 61028331806791) (lf 963865984212058158) (lf 61028331806791) (lf 61028331806791)) (node (lf 16443662515) (lf 1004418177570586674) (lf 16443662515) (lf 16443662515))) (node (node (lf 26939175854089) (lf 3277173) (lf 81370840432660) (lf 26939175854089)) (node (lf 466965) (lf 131951059927056) (lf 118754235842640) (lf 466965)) (node (lf 66526426882073) (lf 8855419053356566134862) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615707) (lf 108858027147334) (lf 8389615707) (lf 8389615707))) (node (node (lf 48932092846089) (lf 819744752848519196) (lf 972870983906623530) (lf 48932092846089)) (node (lf 102816351084699) (lf 16912449560) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 1062972116733624328) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 5460866824533992112136) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1335435) (lf 3162411) (lf 801717702841729036) (lf 1335435)) (node (lf 1318945) (lf 1116998271643877440) (lf 8117414167024857743410) (lf 1318945)) (node (lf 14430036103) (lf 1080969474960392256) (lf 14430036103) (lf 14430036103)) (node (lf 16980517101) (lf 882810541734133802) (lf 16980517101) (lf 16980517101))) (node (node (lf 10403029131) (lf 3195219) (lf 972858889278455828) (lf 10403029131)) (node (lf 1433647) (lf 702640713149677584) (lf 9002893916859104002108) (lf 1433647)) (node (lf 62128917192783) (lf 8855364996966898057270) (lf 62128917192783) (lf 62128917192783)) (node (lf 136355885498596) (lf 105015709335608) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 87970662170764) (lf 3383707) (lf 91266444820518) (lf 87970662170764)) (node (lf 93696104730989123407855654) (lf 864776894657298456) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510733439179) (lf 16107044960) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727732019293) (lf 1004421477716131914) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 891813885987192880) (lf 6107389979)) (node (lf 68723839311901) (lf 1116985077034582044) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 1004411577950584844) (lf 7852630117) (lf 7852630117)) (node (lf 8657969217) (lf 666607517010395144) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 10000343173) (lf 3359031) (lf 9002812825677532119052) (lf 10000343173)) (node (lf 1400995) (lf 786499) (lf 972875381953134642) (lf 1400995)) (node (lf 12175328519692063694914) (lf 119858042503258) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 122608700391472) (lf 16040943791) (lf 16040943791))) (node (node (lf 1206980094371930116) (lf 3318163) (lf 7305739396888977145876) (lf 1206980094371930116)) (node (lf 8781505959233624260750) (lf 7084333429808762830864) (lf 9002983988851651575868) (lf 8781505959233624260750)) (node (lf 133605361377491) (lf 8855364999165921312826) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880247) (lf 122608163815484) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 927831143100301328) (lf 882796793409601574) (lf 7748434236364146507923)) (node (lf 3825655833) (lf 819750793317302296) (lf 3825655833) (lf 3825655833)) (node (lf 16980353243) (lf 1135039055815114848) (lf 16980353243) (lf 16980353243)) (node (lf 141304224719085) (lf 12818645072) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 51131384569877) (lf 11275624544) (lf 1098981670956531760) (lf 51131384569877)) (node (lf 516143) (lf 864776896805077020) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 1004393986301149204) (lf 7986798631) (lf 7986798631)) (node (lf 3285391) (lf 1098953083654111240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208302727) (lf 3522881) (lf 8707745985290935238668) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 131954482479200) (lf 846777891995222072) (lf 8486285992611741450374)) (node (lf 15906611403) (lf 8855274920576303972398) (lf 15906611403) (lf 15906611403)) (node (lf 140753663541484) (lf 134148203995184) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723147) (lf 3309929) (lf 8707709960891962720276) (lf 5301723147)) (node (lf 133602945163411) (lf 9150422809263519252496) (lf 8707836088069808390212) (lf 133602945163411)) (node (lf 103366625961301253300994070) (lf 136352327729216) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955257345633878072) (lf 1004421477313478724) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1677910023) (lf 113262784528408) (lf 828755793683021866) (lf 1677910023)) (node (lf 136351858475176) (lf 1080966172666970136) (lf 136351858475176) (lf 136351858475176)) (node (lf 53332287299617) (lf 1004406080123928584) (lf 53332287299617) (lf 53332287299617)) (node (lf 1056887) (lf 1004423677678944344) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730837) (lf 13087719478) (lf 990902974870536240) (lf 121508719730837)) (node (lf 869299194305118368) (lf 1080949679992864796) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8255283307) (lf 972882532805312532) (lf 8255283307) (lf 8255283307)) (node (lf 3408145) (lf 7453331357280361742344) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155659) (lf 3490079) (lf 6936642381429482881036) (lf 155659)) (node (lf 1564833) (lf 1116994973108994106) (lf 134148204068912) (lf 1564833)) (node (lf 1613957) (lf 864793394311331898) (lf 1613957) (lf 1613957)) (node (lf 13429788193594314408036) (lf 122606687223846) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 756683911430455428) (lf 3359055) (lf 7231889370199221420052) (lf 756683911430455428)) (node (lf 102816082649227) (lf 79171279847440) (lf 8117540271112959230008) (lf 102816082649227)) (node (lf 100949364644900102929465358) (lf 1080959575597514798) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846315699) (lf 105015306682418) (lf 16846315699) (lf 16846315699))) (node (node (lf 44531361882121) (lf 3449251) (lf 972858890352525332) (lf 44531361882121)) (node (lf 958525) (lf 8855401004873196158992) (lf 1062970465587003472) (lf 958525)) (node (lf 16711885015) (lf 1135020364117311566) (lf 16711885015) (lf 16711885015)) (node (lf 8255135803) (lf 1004421477447696454) (lf 8255135803) (lf 8255135803))) (node (node (lf 84628054252196339615170568) (lf 864780749122306076) (lf 846774590507466800) (lf 84628054252196339615170568)) (node (lf 9224227824150620029082) (lf 131948912312344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892547) (lf 860278797688422412) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 7231754255613330292744) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1089541) (lf 3326251) (lf 76971183046668) (lf 1089541)) (node (lf 6509830173) (lf 981897979403911246) (lf 882803388868755506) (lf 6509830173)) (node (lf 13356277897) (lf 113260972736590) (lf 13356277897) (lf 13356277897)) (node (lf 1941733) (lf 105014769614890) (lf 1941733) (lf 1941733))) (node (node (lf 11476885643) (lf 3359063) (lf 1098959680723877908) (lf 11476885643)) (node (lf 25841409253391) (lf 783718703803252752) (lf 7969903270327254335548) (lf 25841409253391)) (node (lf 1513271053890756686) (lf 131953610063926) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8121147507) (lf 1099000916973879352) (lf 8121147507) (lf 8121147507))) (node (node (lf 5570207763) (lf 3506559) (lf 7231925408891845099558) (lf 5570207763)) (node (lf 135802102669491) (lf 95668786282520) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675162) (lf 138554572243056) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 1062972121162809418) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 990893079265738800) (lf 14698127515)) (node (lf 139101174472891) (lf 8043564128240474112028) (lf 139101174472891) (lf 139101174472891)) (node (lf 958565) (lf 76972189941772) (lf 958565) (lf 958565)) (node (lf 17249050817) (lf 666607518621007880) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13221666949) (lf 3522871) (lf 8707691942095406694412) (lf 13221666949)) (node (lf 56628003266567) (lf 16107724912) (lf 1098976173398556722) (lf 56628003266567)) (node (lf 99740291233317385788735498) (lf 138549740404832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 122609103093808) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10537246859) (lf 3473761) (lf 8117396136133673811988) (lf 10537246859)) (node (lf 62126769446929) (lf 8855220860888101011472) (lf 891820483728162884) (lf 62126769446929)) (node (lf 1089990970954113218) (lf 138550948364346) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2039929) (lf 891820484734795844) (lf 2039929) (lf 2039929))) (node (node (lf 1946361877) (lf 89619862126608) (lf 7969885243834116915238) (lf 1946361877)) (node (lf 66524279136281) (lf 963865983540641816) (lf 66524279136281) (lf 66524279136281)) (node (lf 1826911) (lf 122608834625599) (lf 1826911) (lf 1826911)) (node (lf 141304224653501) (lf 129749620613200) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85837127663781805736280084) (lf 136352529449080) (lf 972885277557686320) (lf 85837127663781805736280084)) (node (lf 1564847) (lf 927827291588378652) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1004400583371014164) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 801715505831755784) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3227973) (lf 76972793921548) (lf 11208417415)) (node (lf 101166412513416) (lf 138551552344160) (lf 882806689014251576) (lf 101166412513416)) (node (lf 14832672909) (lf 7896071250339426730030) (lf 14832672909) (lf 14832672909)) (node (lf 17181843694) (lf 860290894866645042) (lf 17181843694) (lf 17181843694))) (node (node (lf 9731956871) (lf 3244397) (lf 7969876226739257507860) (lf 9731956871)) (node (lf 1089971177395601554) (lf 864770299735310352) (lf 9003002007648207601732) (lf 1089971177395601554)) (node (lf 135804250415303) (lf 1080969471202164800) (lf 135804250415303) (lf 135804250415303)) (node (lf 141303956283609) (lf 107764958167108) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838921751) (lf 117660831105048) (lf 990885382684278826) (lf 5838921751)) (node (lf 33539064487979) (lf 1116998268757737496) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095471648) (lf 909832137216704520) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 1062972122102333528) (lf 1007711) (lf 1007711))) (node (node (lf 8117414157133615939732) (lf 100066497658934) (lf 115454224498736) (lf 8117414157133615939732)) (node (lf 1153027620231119008) (lf 837765199477293102) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7449960491) (lf 1062954525352886292) (lf 7449960491) (lf 7449960491)) (node (lf 3293461) (lf 8707709954294892953608) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 7748299120674179547148) (lf 1204357)) (node (lf 1564827) (lf 927847087293972544) (lf 7969822200036403380274) (lf 1564827)) (node (lf 56630687883271) (lf 102265856458810) (lf 56630687883271) (lf 56630687883271)) (node (lf 1639378441399517284) (lf 105014501376038) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 2885787659) (lf 3539279) (lf 8707628896098669903892) (lf 2885787659)) (node (lf 15906201741) (lf 756690508969115664) (lf 1062950674377801784) (lf 15906201741)) (node (lf 113813078204559) (lf 9298239972726016966702) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 1004406083345154104) (lf 8389599349) (lf 8389599349))) (node (node (lf 44533509529617) (lf 3219847) (lf 1062930883168501780) (lf 44533509529617)) (node (lf 1499191) (lf 1080943082923098128) (lf 9003074072938827055186) (lf 1499191)) (node (lf 67626206978131) (lf 14362083414) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980598971) (lf 1062958376529264710) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946378259) (lf 10469531676) (lf 97861903990832) (lf 1946378259)) (node (lf 4362575931) (lf 783718704608559132) (lf 4362575931) (lf 4362575931)) (node (lf 1990851) (lf 860285394758287372) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 6272559592575707807752) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4630585349) (lf 3522863) (lf 1062926485121531916) (lf 4630585349)) (node (lf 4362346513) (lf 1080977173353726030) (lf 8707746006181656166450) (lf 4362346513)) (node (lf 118760544960648) (lf 14362673238) (lf 118760544960648) (lf 118760544960648)) (node (lf 7584210991) (lf 105014769811498) (lf 7584210991) (lf 7584210991))) (node (node (lf 1155085) (lf 3359067) (lf 7453286327881157722132) (lf 1155085)) (node (lf 96218744414351) (lf 927833891879370768) (lf 972880879511273532) (lf 96218744414351)) (node (lf 1728595) (lf 981884780768084022) (lf 1728595) (lf 1728595)) (node (lf 7986896983) (lf 1004411581171810364) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 10939531331) (lf 6936804525309719674918) (lf 10134659219)) (node (lf 135801968418983) (lf 113260972589080) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1135024762163822678) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658288700) (lf 115455096930384) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698111115) (lf 107214867333178) (lf 882808885621522480) (lf 14698111115)) (node (lf 12953559197) (lf 9297942725255005323292) (lf 12953559197) (lf 12953559197)) (node (lf 16443547845) (lf 1004421473555382284) (lf 16443547845) (lf 16443547845)) (node (lf 1157563659344281792) (lf 828737101985349640) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2617319431) (lf 3506491) (lf 7969840193544191967244) (lf 2617319431)) (node (lf 100617059377319) (lf 16913031292) (lf 990889781536456754) (lf 100617059377319)) (node (lf 15772377291) (lf 7084369475098456277038) (lf 15772377291) (lf 15772377291)) (node (lf 62129722695761) (lf 118760074313776) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1187981) (lf 3162467) (lf 7231970434992514236436) (lf 1187981)) (node (lf 1369155863667154960) (lf 100065222246416) (lf 909834883848290372) (lf 1369155863667154960)) (node (lf 8929206034056095482002) (lf 9298239979323086733370) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306077785) (lf 1004413780731969604) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 85771907383428) (lf 89620666875928) (lf 91266445082662) (lf 85771907383428)) (node (lf 66524816023577) (lf 1135002771930857496) (lf 66524816023577) (lf 66524816023577)) (node (lf 778319) (lf 1004379691844468744) (lf 778319) (lf 778319)) (node (lf 139104127525053) (lf 134155384815696) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 103914386186389) (lf 11678277678) (lf 1098986069003108400) (lf 103914386186389)) (node (lf 96716463925156082222497824) (lf 10469769244) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13282196226605860044900) (lf 882786897200971796) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293449) (lf 8707664918298619166728) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 990868890815528972) (lf 13745036271623)) (node (lf 101166412513416) (lf 1135039060579942512) (lf 7969885253729721565240) (lf 101166412513416)) (node (lf 120959836651660) (lf 113261375242286) (lf 120959836651660) (lf 120959836651660)) (node (lf 7852679219) (lf 1004410480989077554) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 3285391) (lf 891794095449096212) (lf 13892706443)) (node (lf 7852204083) (lf 113259361976336) (lf 972886377069412422) (lf 7852204083)) (node (lf 9076798002144061571270) (lf 119860592590926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153058410315284696) (lf 1062957271447494724) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14429642887) (lf 131952334995480) (lf 7231925411090868355114) (lf 14429642887)) (node (lf 94902964506261946789871642) (lf 113256140750872) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 122604673957896) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 1062972122370768988) (lf 2105591) (lf 2105591))) (node (node (lf 270363) (lf 1116999922186387510) (lf 129749620490288) (lf 270363)) (node (lf 680003) (lf 963865989043896366) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 860280998456541222) (lf 16846266603) (lf 16846266603)) (node (lf 3424537) (lf 972852292208951304) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 9002677717688710758412) (lf 1204359)) (node (lf 1826967) (lf 963875884313002048) (lf 9002839868166017318962) (lf 1826967)) (node (lf 12027736550504384708614) (lf 927847087629516864) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484331) (lf 1099000915765919782) (lf 16980484331) (lf 16980484331))) (node (node (lf 2885902347) (lf 3260753) (lf 882786895388868628) (lf 2885902347)) (node (lf 15839084684) (lf 7084252365015470014480) (lf 7969876248729490063420) (lf 15839084684)) (node (lf 999912930287337614) (lf 864791190456238134) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 139104933028069) (lf 122607895183416) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 82209907429036952849072136) (lf 3441021) (lf 846767993437683750) (lf 82209907429036952849072136)) (node (lf 30239992635415) (lf 9298239956233342550032) (lf 1062970465587101788) (lf 30239992635415)) (node (lf 67626072694859) (lf 14630518874) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846250171) (lf 111057050402890) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959644179) (lf 981891931620196380) (lf 1062947375842476080) (lf 3959644179)) (node (lf 8389107771) (lf 927833892684677148) (lf 8389107771) (lf 8389107771)) (node (lf 7315726437) (lf 882810539720867852) (lf 7315726437) (lf 7315726437)) (node (lf 8658034801) (lf 6936642379230459625480) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 172037) (lf 3162419) (lf 801717704855011340) (lf 172037)) (node (lf 12953329821) (lf 14362894422) (lf 9002902918560800620594) (lf 12953329821)) (node (lf 14497120392) (lf 16644374648) (lf 14497120392) (lf 14497120392)) (node (lf 16175194343) (lf 105015708942384) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887580933094851559428) (lf 3178845) (lf 8707664924895688933396) (lf 9887580933094851559428)) (node (lf 855780147877691534) (lf 1080956279210246160) (lf 1098981670956695612) (lf 855780147877691534)) (node (lf 12470512453668972421186) (lf 9298239977124063477814) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16712130791) (lf 1004418178241675324) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013723795) (lf 92369916657680) (lf 7969840207837843128358) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 11275075608) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1567320846489067610) (lf 1117012562409160794) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245805) (lf 122610042732624) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 51129237069837) (lf 1376419) (lf 972880879511109680) (lf 51129237069837)) (node (lf 1135012671898730652) (lf 102265050841116) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047274567) (lf 1062972117002059788) (lf 7047274567) (lf 7047274567)) (node (lf 3219847) (lf 972852292208689160) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764917767) (lf 3408193) (lf 7453367388276404027404) (lf 4764917767)) (node (lf 127005875314855) (lf 1080983768276009050) (lf 9003074055346641010738) (lf 127005875314855)) (node (lf 8634058124478159274122) (lf 9150404811357684154414) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084153393) (lf 14966128688) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1171471) (lf 3342691) (lf 7748479269057321205780) (lf 1171471)) (node (lf 7718002739) (lf 9297978747454954586128) (lf 107759119499332) (lf 7718002739)) (node (lf 65426915254343) (lf 117660629778496) (lf 65426915254343) (lf 65426915254343)) (node (lf 66527500640313) (lf 122608700489796) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 85771907383428) (lf 107214061027352) (lf 8707836071577133973542) (lf 85771907383428)) (node (lf 136902151184553) (lf 100062001020952) (lf 136902151184553) (lf 136902151184553)) (node (lf 53332555800657) (lf 105012487651336) (lf 53332555800657) (lf 53332555800657)) (node (lf 9445872513899808129212) (lf 122609640210514) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 121506840682645) (lf 878304194132918326) (lf 1062958370958917680) (lf 121506840682645)) (node (lf 96718788228421268019740704) (lf 963856088607408156) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361844068098150) (lf 105013293219860) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3244301) (lf 7969822176946659196936) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188963496369373188) (lf 3293511) (lf 6789149498030877360148) (lf 1188963496369373188)) (node (lf 58827831894059) (lf 92368640606224) (lf 8707773031077955321912) (lf 58827831894059)) (node (lf 129757137633420) (lf 11677728814) (lf 129757137633420) (lf 129757137633420)) (node (lf 7718199347) (lf 1004413779524010034) (lf 7718199347) (lf 7718199347))) (node (node (lf 7600842263877932630150) (lf 3506545) (lf 8707773011286746021908) (lf 7600842263877932630150)) (node (lf 417813) (lf 9298086833846011674640) (lf 1062958370959196230) (lf 417813)) (node (lf 9076798001593970114710) (lf 138552290541646) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315055288) (lf 1099000917779185732) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48930482233365) (lf 138549404860440) (lf 7453367404769078444074) (lf 48930482233365)) (node (lf 103916399648939) (lf 14630469656) (lf 103916399648939) (lf 103916399648939)) (node (lf 13060808272824844976194) (lf 1004423672310235144) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056439) (lf 134148204068959) (lf 2056439) (lf 2056439))) (node (node (lf 221199) (lf 927843788759089210) (lf 990910671452045360) (lf 221199)) (node (lf 1728707) (lf 1135002774884286510) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 1004400584578973734) (lf 16040943787) (lf 16040943787)) (node (lf 3391773) (lf 1098953083654373384) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 548869) (lf 3408159) (lf 666609713886167052) (lf 548869)) (node (lf 1319067) (lf 107214866743354) (lf 1062970465587003440) (lf 1319067)) (node (lf 1459221259480481796) (lf 100066833203254) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1941613) (lf 1004411579695415334) (lf 1941613) (lf 1941613))) (node (node (lf 9731907717) (lf 3260747) (lf 765693303735009300) (lf 9731907717)) (node (lf 15772016811) (lf 927820693310210064) (lf 101162049732664) (lf 15772016811)) (node (lf 44535523106831) (lf 8855401021365870575662) (lf 44535523106831) (lf 44535523106831)) (node (lf 16577880275) (lf 972882534818578482) (lf 16577880275) (lf 16577880275))) (node (node (lf 44533509398543) (lf 3252619) (lf 1062930883168305172) (lf 44533509398543)) (node (lf 958521) (lf 136349106503696) (lf 1062968266563715152) (lf 958521)) (node (lf 66526963769369) (lf 9298140911126400680014) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615675) (lf 122608834707526) (lf 8389615675) (lf 8389615675))) (node (node (lf 84626873552489231146975240) (lf 878301993364799516) (lf 9002983978956046925866) (lf 84626873552489231146975240)) (node (lf 138001260109995) (lf 117654187327512) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 1098983321566609416) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 6567671468958578475016) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1335443) (lf 3195179) (lf 828739301008605196) (lf 1335443)) (node (lf 2214830105) (lf 1135012670153392192) (lf 846774593460338738) (lf 2214830105)) (node (lf 127008023109831) (lf 1116998271979421760) (lf 127008023109831) (lf 127008023109831)) (node (lf 1974509) (lf 882798991828877354) (lf 1974509) (lf 1974509))) (node (node (lf 11476770955) (lf 3227987) (lf 990873288056373268) (lf 11476770955)) (node (lf 26941189349415) (lf 8855139796094808195088) (lf 7969885255928744820796) (lf 26941189349415)) (node (lf 53331750412305) (lf 117659958689846) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554908754148) (lf 122607895380024) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 87970662154376) (lf 3408255) (lf 1062940778772693030) (lf 87970662154376)) (node (lf 93696104730989123407855638) (lf 10469212184) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 16643981408) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926889558109) (lf 1004423676739420234) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537361555) (lf 1116982328255512604) (lf 909828284765110320) (lf 10537361555)) (node (lf 8389107741) (lf 1134999475544096796) (lf 8389107741) (lf 8389107741)) (node (lf 7315693637) (lf 909832137485139980) (lf 7315693637) (lf 7315693637)) (node (lf 8657838145) (lf 7748299118475156291592) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 7231952416195958210572) (lf 13221568645)) (node (lf 1466531) (lf 1597536) (lf 990889780731052082) (lf 1466531)) (node (lf 12175256455500754599946) (lf 1080983768611553370) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 108864469516336) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720907) (lf 3375457) (lf 7453313349478921994260) (lf 86321394720907)) (node (lf 35737416622097) (lf 95667175669776) (lf 990895279094595644) (lf 35737416622097)) (node (lf 120410953375891) (lf 119859250413626) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577781975) (lf 1062972120223285308) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 10939924496) (lf 8707745999584586399782) (lf 1220629)) (node (lf 8120639543) (lf 837765192095219736) (lf 8120639543) (lf 8120639543)) (node (lf 14832853149) (lf 9298276037806919712880) (lf 14832853149) (lf 14832853149)) (node (lf 141304224719069) (lf 6980100176) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 51131384569869) (lf 11275075651) (lf 891820483057057840) (lf 51131384569869)) (node (lf 1581247) (lf 8855301932278463594524) (lf 1581247) (lf 1581247)) (node (lf 6912794663) (lf 1004396185324437524) (lf 6912794663) (lf 6912794663)) (node (lf 3293443) (lf 7231925392399170682888) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355786375) (lf 3547567) (lf 9002893890470824935436) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 136350381572192) (lf 9002857885863061717048) (lf 8486322021408760414342)) (node (lf 14832722061) (lf 9150422825756193669166) (lf 14832722061) (lf 14832722061)) (node (lf 140753663541484) (lf 134155384815664) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723143) (lf 3342697) (lf 9002857866071852417044) (lf 5301723143)) (node (lf 133603213598867) (lf 7600923328666862616592) (lf 9002983993249698086980) (lf 133603213598867)) (node (lf 103367511432038939215052822) (lf 138551351017536) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554777) (lf 990899676537126980) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3691192343) (lf 1335320) (lf 882798990016774186) (lf 3691192343)) (node (lf 1116998273120780456) (lf 12885426200) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 106390194929471084095537232) (lf 1004410478170505224) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056863) (lf 118760074444888) (lf 1056863) (lf 1056863))) (node (node (lf 121508719730829) (lf 963870386754863158) (lf 111057654333488) (lf 121508719730829)) (node (lf 1153027620231151800) (lf 9150666010240467468316) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 1004421474092253204) (lf 7315742795) (lf 7315742795)) (node (lf 3457297) (lf 846751502105542664) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 9518817189505810874372) (lf 3522847) (lf 7231790286609372577804) (lf 9518817189505810874372)) (node (lf 1826977) (lf 1116999922454822970) (lf 1099008059235991600) (lf 1826977)) (node (lf 1630279) (lf 927843789094633530) (lf 1630279) (lf 1630279)) (node (lf 13429788193594314408036) (lf 1004418176765280294) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3408207) (lf 765693305882492948) (lf 1138699)) (node (lf 8633913991695749628042) (lf 1080943082922508304) (lf 972878681561825336) (lf 8633913991695749628042)) (node (lf 100949364644900102929432590) (lf 1116988373153349678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16309182643) (lf 122607492726834) (lf 16309182643) (lf 16309182643))) (node (node (lf 26940249612301) (lf 3506553) (lf 9002983966861419020308) (lf 26940249612301)) (node (lf 7852236821) (lf 9150548910053085855760) (lf 1098999263142838352) (lf 7852236821)) (node (lf 16644776150) (lf 9150666037728258162766) (lf 16644776150) (lf 16644776150)) (node (lf 16980599027) (lf 1004423676470984774) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054252200188107210760) (lf 927831143905607708) (lf 882803388063301680) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 138546787385368) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892515) (lf 1004393985764278284) (lf 1892515) (lf 1892515)) (node (lf 1827007) (lf 7969624018563054534664) (lf 1827007) (lf 1827007)))) (node (node (node (lf 872488965) (lf 3359023) (lf 972854491231944716) (lf 872488965)) (node (lf 2214797329) (lf 113260637192270) (lf 7969876243231931924530) (lf 2214797329)) (node (lf 14564253833) (lf 1080977171541786702) (lf 14564253833) (lf 14564253833)) (node (lf 2072813) (lf 93464864358442) (lf 2072813) (lf 2072813))) (node (node (lf 13624369291) (lf 3539287) (lf 6936777493816350752788) (lf 13624369291)) (node (lf 91277957943850287122169870) (lf 819747500822282256) (lf 8117477222917199183932) (lf 91277957943850287122169870)) (node (lf 1513262256791076880) (lf 138550679928886) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 8121147495) (lf 882810542942093372) (lf 8121147495) (lf 8121147495))) (node (node (lf 5570224147) (lf 3539327) (lf 7305712385186817523750) (lf 5570224147)) (node (lf 101717107859607) (lf 100066832859160) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 981902372954128470) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 1098989367538212938) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 12550627475) (lf 95668787241006) (lf 101162049536048) (lf 12550627475)) (node (lf 12685107357) (lf 783712103512260636) (lf 12685107357) (lf 12685107357)) (node (lf 827461) (lf 122604942393356) (lf 827461) (lf 827461)) (node (lf 17249018097) (lf 8707529810309797806088) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 882786900221427845) (lf 3359035) (lf 9002839847275296391180) (lf 882786900221427845)) (node (lf 1324114368627269638) (lf 16644333688) (lf 8117540267814424346674) (lf 1324114368627269638)) (node (lf 14698537163) (lf 1117024660258488432) (lf 14698537163) (lf 14698537163)) (node (lf 1974385) (lf 12818448432) (lf 1974385) (lf 1974385))) (node (node (lf 1155211) (lf 3490145) (lf 828743702276407316) (lf 1155211)) (node (lf 1369129474381430800) (lf 9150368766067990708240) (lf 8117459212916736180292) (lf 1369129474381430800)) (node (lf 981902380672499858) (lf 9150566947541339553850) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528440393833) (lf 1004411581708681284) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1677893637) (lf 1080953530431176720) (lf 945847186716491814) (lf 1677893637)) (node (lf 4362543129) (lf 95663954444312) (lf 4362543129) (lf 4362543129)) (node (lf 794719) (lf 122609103093823) (lf 794719) (lf 794719)) (node (lf 139104664527069) (lf 129757338239056) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85837127663781805736280076) (lf 138549740724348) (lf 990899676335603760) (lf 85837127663781805736280076)) (node (lf 1581121) (lf 8855364982673246896156) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 1004403881905946644) (lf 16577781927) (lf 16577781927)) (node (lf 3178761) (lf 7748434226463977652232) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355901063) (lf 3260741) (lf 1062926485121794060) (lf 13355901063)) (node (lf 12349415590) (lf 1117024659922944112) (lf 8707746009480191049784) (lf 12349415590)) (node (lf 15906414733) (lf 864786792409727022) (lf 15906414733) (lf 15906414733)) (node (lf 17181843692) (lf 1004406082942500914) (lf 17181843692) (lf 17181843692))) (node (node (lf 11745239183) (lf 3260781) (lf 882786897804951572) (lf 11745239183)) (node (lf 1089973376418857106) (lf 8855301925681393827856) (lf 1062957271447568452) (lf 1089973376418857106)) (node (lf 119311441649815) (lf 9150666030031676768320) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283577) (lf 107759119622212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12282159251) (lf 119859854393368) (lf 93465468076074) (lf 12282159251)) (node (lf 32439015923739) (lf 1135012667535654936) (lf 32439015923739) (lf 32439015923739)) (node (lf 106390194929471083827036192) (lf 1004413776705437704) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974943) (lf 1098997069152944216) (lf 974943) (lf 974943))) (node (node (lf 8117414157133615939724) (lf 107214598307894) (lf 118753162035248) (lf 8117414157133615939724)) (node (lf 565315) (lf 864786797241565230) (lf 565315) (lf 565315)) (node (lf 8255266891) (lf 1062972117538930708) (lf 8255266891) (lf 8255266891)) (node (lf 3326229) (lf 9002857859474782650376) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 7969660049559096819724) (lf 1335429)) (node (lf 1826971) (lf 12886237248) (lf 8117396152626348228658) (lf 1826971)) (node (lf 12027736550504854511682) (lf 1080966176425508922) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639378441600868452) (lf 122606687420454) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 5033271307) (lf 3178833) (lf 801722100888240148) (lf 5033271307)) (node (lf 15906349197) (lf 6420169578360718196752) (lf 9003074058645175894072) (lf 15906349197)) (node (lf 131405532717199) (lf 9298276001523035996206) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389566565) (lf 882810542673657912) (lf 8389566565) (lf 8389566565))) (node (node (lf 82208726765350394861289480) (lf 3375485) (lf 1098959680724336660) (lf 82208726765350394861289480)) (node (lf 31339772796967) (lf 1116971880478933008) (lf 1062968266563846232) (lf 31339772796967)) (node (lf 51133398278171) (lf 131955757547606) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846315739) (lf 1062972120894373958) (lf 16846315739) (lf 16846315739))) (node (node (lf 1946378251) (lf 13087506460) (lf 972875381952888880) (lf 1946378251)) (node (lf 35738222026781) (lf 819747501627588636) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990819) (lf 1004400582834143244) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 666607514862911496) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1098955282677366796) (lf 1409392645)) (node (lf 6509830161) (lf 1135020366734786638) (lf 9002893911361545863218) (lf 6509830161)) (node (lf 13289160840) (lf 14631108698) (lf 13289160840) (lf 13289160840)) (node (lf 7449960527) (lf 122606955855914) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944059559947) (lf 3391835) (lf 801722102901522452) (lf 15944059559947)) (node (lf 131403384971431) (lf 11275468816) (lf 990895278289190972) (lf 131403384971431)) (node (lf 63228026216531) (lf 1080963973644025910) (lf 63228026216531) (lf 63228026216531)) (node (lf 7986896951) (lf 105015977574460) (lf 7986896951) (lf 7986896951))) (node (node (lf 10403094675) (lf 89619861536784) (lf 828753596270444582) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 1376280) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555816989) (lf 9150666042126304673878) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672121417788) (lf 122609640030288) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698373275) (lf 105564391891008) (lf 891816085010481200) (lf 14698373275)) (node (lf 16980123837) (lf 100066027552796) (lf 16980123837) (lf 16980123837)) (node (lf 134156258156740) (lf 1004423672578670604) (lf 134156258156740) (lf 134156258156740)) (node (lf 3162371) (lf 846751500763267080) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4764803079) (lf 3522875) (lf 8117414146134136815628) (lf 4764803079)) (node (lf 96218610196615) (lf 1080981569252753494) (lf 9003001997752602951730) (lf 96218610196615)) (node (lf 14698504331) (lf 100067235512366) (lf 14698504331) (lf 14698504331)) (node (lf 62129722695729) (lf 120959097602096) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10537246853) (lf 3195235) (lf 7305757411287486660628) (lf 10537246853)) (node (lf 1466419) (lf 819734303461523472) (lf 9002920942854914785348) (lf 1466419)) (node (lf 1761367) (lf 113262583201856) (lf 1761367) (lf 1761367)) (node (lf 66528306077753) (lf 107757508788287) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 1062940778772955174) (lf 85771907383428)) (node (lf 106115288719529) (lf 864791188308672536) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827035) (lf 1004384089891045384) (lf 1827035) (lf 1827035)) (node (lf 9445872513900345131228) (lf 972892981051457618) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506572230805) (lf 13087653934) (lf 108857020432432) (lf 121506572230805)) (node (lf 96718788228421268288241712) (lf 131951865233436) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13282196226605860044900) (lf 1004410478975811604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3326217) (lf 9002812823478508863496) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13745036271621) (lf 3211591) (lf 1062926485121990668) (lf 13745036271621)) (node (lf 12349415560) (lf 1135043456478969976) (lf 8707755016679445807160) (lf 12349415560)) (node (lf 129755929673868) (lf 8855364992568851546158) (lf 129755929673868) (lf 129755929673868)) (node (lf 7986896979) (lf 891817741525762098) (lf 7986896979) (lf 7986896979))) (node (node (lf 11745222791) (lf 3375473) (lf 8707754996888236507156) (lf 11745222791)) (node (lf 499763) (lf 8043708236831480463376) (lf 1098987168514834502) (lf 499763)) (node (lf 8191327264458147414166) (lf 13825212494) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153058410315284664) (lf 1062972120760156228) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429905047) (lf 131954482479128) (lf 801734197529428010) (lf 14429905047)) (node (lf 94905178124558541550665770) (lf 1080977167783411736) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 1004418174752014344) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 1099000919389798492) (lf 2105583) (lf 2105583))) (node (node (lf 270359) (lf 1135007172595253302) (lf 134148203872304) (lf 270359)) (node (lf 1614019) (lf 95668786692142) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 1004396186532397094) (lf 15906726091) (lf 15906726091)) (node (lf 3490073) (lf 990866690986868744) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 7231871351402665394188) (lf 1335431)) (node (lf 1564815) (lf 981890282822516800) (lf 7231970451485188653106) (lf 1564815)) (node (lf 14430101703) (lf 12886278208) (lf 14430101703) (lf 14430101703)) (node (lf 1941739) (lf 105014769352746) (lf 1941739) (lf 1941739))) (node (node (lf 5033385995) (lf 3293521) (lf 891794094777827348) (lf 5033385995)) (node (lf 129754989936780) (lf 7600761199080276983824) (lf 8117450201319434911804) (lf 129754989936780)) (node (lf 1071978770998050958) (lf 8855301946572114755638) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1135043461982863588) (lf 1004418177973239864) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 88520417976457) (lf 3506557) (lf 882796790993518630) (lf 88520417976457)) (node (lf 65424633258023) (lf 9298275985030361579536) (lf 1098999263142936668) (lf 65424633258023)) (node (lf 50033349713947) (lf 131956025983066) (lf 50033349713947) (lf 50033349713947)) (node (lf 16846119099) (lf 122609103142986) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107127827) (lf 89620667432988) (lf 1098976173398310960) (lf 6107127827)) (node (lf 68723570860061) (lf 11275567132) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 882782499154460684) (lf 7852597349) (lf 7852597349)) (node (lf 8658034785) (lf 7231790284410349322248) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 7969795157547918180364) (lf 4630683653)) (node (lf 12953329809) (lf 14631067738) (lf 909824988243640370) (lf 12953329809)) (node (lf 1663051) (lf 16912810108) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 105015977410608) (lf 16175194319) (lf 16175194319))) (node (node (lf 1206973497100812292) (lf 3244381) (lf 9002812830075578630164) (lf 1206973497100812292)) (node (lf 1071961176664260774) (lf 1116985076229275664) (lf 7969939299124273365052) (lf 1071961176664260774)) (node (lf 12470404365078690807826) (lf 105565599039546) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130775) (lf 972882535489667132) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161207443) (lf 819744752043212816) (lf 9002857875967457067046) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 131952670539800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927516) (lf 9150666044325327929434) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 139105067245757) (lf 120959097602128) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 51129505521677) (lf 1376323) (lf 990895278289027120) (lf 51129505521677)) (node (lf 532543) (lf 8855274910680699322396) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1098955282677751820) (lf 7047274535) (lf 7047274535)) (node (lf 3227907) (lf 990866690986606600) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 882782498147827724) (lf 4765048839)) (node (lf 127004935774343) (lf 1117012567442522202) (lf 7231970454783723536440) (lf 127004935774343)) (node (lf 14832722117) (lf 7084387489496965791790) (lf 14832722117) (lf 14832722117)) (node (lf 62129454063665) (lf 129755190755376) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3154255887) (lf 3178857) (lf 7969840197942238478356) (lf 3154255887)) (node (lf 11289920815357227327506) (lf 7084387473004291375120) (lf 1062957271447371844) (lf 11289920815357227327506)) (node (lf 48934106488855) (lf 119859653066816) (lf 48934106488855) (lf 48934106488855)) (node (lf 113643749955258445950943288) (lf 945863680263340100) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10470203524) (lf 107214597963800) (lf 9002983976757023670310) (lf 10470203524)) (node (lf 105565532897448) (lf 1080963973643681816) (lf 105565532897448) (lf 105565532897448)) (node (lf 70925010313305) (lf 860285394489851912) (lf 70925010313305) (lf 70925010313305)) (node (lf 9335178535360133824700) (lf 1062972121699680338) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 121508719763613) (lf 864791194952532022) (lf 1098987168514752560) (lf 121508719763613)) (node (lf 106115557171361) (lf 8855401011470265925660) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361844068098148) (lf 81370236452884) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3293453) (lf 828737105206640648) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188963496839159814) (lf 3342663) (lf 6936723450620822208532) (lf 1188963496839159814)) (node (lf 1342130966160039946) (lf 783705503086870544) (lf 9002920936257845018680) (lf 1342130966160039946)) (node (lf 1695823) (lf 131953073193006) (lf 1695823) (lf 1695823)) (node (lf 16577896691) (lf 105015306485810) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187857) (lf 3539313) (lf 9002920916466635718676) (lf 1187857)) (node (lf 958515) (lf 117657408552976) (lf 9003074066341757288518) (lf 958515)) (node (lf 1777753) (lf 8043744299713359953998) (lf 1777753) (lf 1777753)) (node (lf 1153058410180837560) (lf 909835989198389318) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 31337759285257) (lf 138551552344088) (lf 882798990822244394) (lf 31337759285257)) (node (lf 103916399648923) (lf 786456) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 105012488110088) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 134155384815720) (lf 2056431) (lf 2056431))) (node (node (lf 778267) (lf 927848738104918074) (lf 118754235842608) (lf 778267)) (node (lf 1613893) (lf 864791195288076342) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 1004403883113906214) (lf 16846250187) (lf 16846250187)) (node (lf 3440925) (lf 1062924286098735112) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 6567707499954620760076) (lf 90119)) (node (lf 1319063) (lf 1080966176089964602) (lf 1098999263142838320) (lf 1319063)) (node (lf 1459221259480481796) (lf 1080963977402253366) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 68727060930667) (lf 909832139229970470) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 11342520453) (lf 3293515) (lf 6789167512429386874900) (lf 11342520453)) (node (lf 12550758539) (lf 9663873040) (lf 1062950674377605176) (lf 12550758539)) (node (lf 43435743043599) (lf 9150548926545760272430) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 1004421476105519154) (lf 16577880243) (lf 16577880243))) (node (node (lf 18143082815497) (lf 3375481) (lf 1098959680724140052) (lf 18143082815497)) (node (lf 7852204053) (lf 138548129792016) (lf 1098997064119550032) (lf 7852204053)) (node (lf 1549304248956297302) (lf 1080977167783559246) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255332443) (lf 1004418178912763974) (lf 8255332443) (lf 8255332443))) (node (node (lf 84628054144109948558278664) (lf 837759151358033948) (lf 990885383489945642) (lf 84628054144109948558278664)) (node (lf 7010609527555859234970) (lf 1080981565829988376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925351) (lf 1099000913752653832) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 6789032397843495747592) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1597587) (lf 3244331) (lf 846753699786522636) (lf 1597587)) (node (lf 2214830097) (lf 13825761358) (lf 8707709977384637136946) (lf 2214830097)) (node (lf 8486466157489704943750) (lf 1135012670488936512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 891817740988891178) (lf 16980484325) (lf 16980484325))) (node (node (lf 13624254603) (lf 3277139) (lf 81370840170516) (lf 13624254603)) (node (lf 26941189316623) (lf 9150287701274697891856) (lf 8117459208518689669180) (lf 26941189316623)) (node (lf 62127843434513) (lf 119858981978166) (lf 62127843434513) (lf 62127843434513)) (node (lf 138555110105316) (lf 1062972119954849848) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 1204243) (lf 3441023) (lf 1098969576328527910) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 85768349646872) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956933029675210) (lf 16912449632) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 111063493050442) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 101160438923312) (lf 10537361547)) (node (lf 12953559227) (lf 7084333436405832597532) (lf 12953559227) (lf 12953559227)) (node (lf 893029) (lf 1004413776973873164) (lf 893029) (lf 893029)) (node (lf 17249050873) (lf 7969660047360073564168) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 828739302619283468) (lf 10000375941)) (node (lf 19596607492) (lf 16107462768) (lf 97863514849330) (lf 19596607492)) (node (lf 12175328513094792527882) (lf 131952670539872) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 122608834625584) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731940491) (lf 3408225) (lf 828743700665794580) (lf 9731940491)) (node (lf 62126769446959) (lf 7895990169053459496976) (lf 9003002003250161090620) (lf 62126769446959)) (node (lf 133605092909203) (lf 12483035194) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781943) (lf 1099000917242314812) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893651) (lf 13087408144) (lf 9002893904764476096550) (lf 1677893651)) (node (lf 35737953558553) (lf 864786790262095896) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353181) (lf 122605479125012) (lf 16980353181) (lf 16980353181)) (node (lf 141304224719037) (lf 14966128720) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 85835946946058649289785356) (lf 13087604832) (lf 909834881834975280) (lf 85835946946058649289785356)) (node (lf 1564859) (lf 9298023790048298139676) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 105013292957716) (lf 16040911047) (lf 16040911047)) (node (lf 3318163) (lf 7305712368694143107080) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208351879) (lf 3178821) (lf 972854491232206860) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 136352529055840) (lf 882806687403638840) (lf 8486322024707295297670)) (node (lf 15906463885) (lf 9297996778346138517550) (lf 15906463885) (lf 15906463885)) (node (lf 16175186156) (lf 860288695843356722) (lf 16175186156) (lf 16175186156))) (node (node (lf 5301985295) (lf 3178861) (lf 7305793440084505690132) (lf 5301985295)) (node (lf 837769598262853778) (lf 105562780467216) (lf 990899677141106756) (lf 837769598262853778)) (node (lf 119311441748167) (lf 8855401031261475225664) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 1004423676336767044) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5838675991) (lf 1597464) (lf 93463857463338) (lf 5838675991)) (node (lf 136352328261800) (lf 105559559241752) (lf 136352328261800) (lf 136352328261800)) (node (lf 106389051217826615441096736) (lf 891817738707189768) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056831) (lf 122610042863704) (lf 1056831) (lf 1056831))) (node (node (lf 6936696433977169445004) (lf 963877534855512118) (lf 1062960569982206000) (lf 6936696433977169445004)) (node (lf 9445602264933595545760) (lf 9298239962830412316700) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 1004423673115541524) (lf 7315742763) (lf 7315742763)) (node (lf 3490065) (lf 8117414143935113560072) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 7305577262904345001996) (lf 1106053)) (node (lf 1269911) (lf 1135009371618508858) (lf 6936804531906789441586) (lf 1269911)) (node (lf 56630687948871) (lf 12483625018) (lf 56630687948871) (lf 56630687948871)) (node (lf 1639371844329750628) (lf 1004421475300212774) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1006739467) (lf 3457359) (lf 7969759133148945661972) (lf 1006739467)) (node (lf 12684976269) (lf 1116971880478343184) (lf 8707836081472738623544) (lf 12684976269)) (node (lf 100949364644899552838074382) (lf 1135002771931267118) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9224480056519836713138) (lf 1062954527366152242) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398541) (lf 3539321) (lf 990873288862040084) (lf 44533509398541)) (node (lf 958485) (lf 981863890047156240) (lf 134148204068944) (lf 958485)) (node (lf 1794139) (lf 9298239990318203011150) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 108864469794886) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107194376) (lf 927848736091652124) (lf 891810587452260400) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 1117024657037197336) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990891) (lf 860280996711710732) (lf 1990891) (lf 1990891)) (node (lf 9445859000902036996286) (lf 8117197971152999383048) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1409359877) (lf 3457327) (lf 990868890009862156) (lf 1409359877)) (node (lf 4362346521) (lf 113262784675918) (lf 8117450195821876772914) (lf 4362346521)) (node (lf 14564237449) (lf 1117005968560816206) (lf 14564237449) (lf 14564237449)) (node (lf 1957999) (lf 972882534281707562) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 3178841) (lf 7231925398996240449556) (lf 13624500363)) (node (lf 91277957943850287122137102) (lf 837761899331797008) (lf 909830485801779260) (lf 91277957943850287122137102)) (node (lf 1513271052884099088) (lf 963870382258569270) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121147479) (lf 882808887433527356) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 11275624515) (lf 801731998506172454) (lf 5570256915)) (node (lf 135802102669479) (lf 102265856147480) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 9150566962934502342742) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 1099000918181838922) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14698111123) (lf 100066833752118) (lf 1062950674377408560) (lf 14698111123)) (node (lf 16980091067) (lf 8855220867485170778140) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 1004418175020449804) (lf 16443613413) (lf 16443613413)) (node (lf 17249018049) (lf 9002677715489687502856) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1105927) (lf 3391803) (lf 7231970430594467725324) (lf 1105927)) (node (lf 1324114369164140550) (lf 16644595832) (lf 972875383026942002) (lf 1324114369164140550)) (node (lf 15772278987) (lf 1135039058768003184) (lf 15772278987) (lf 15772278987)) (node (lf 62129856946281) (lf 14965932080) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10537279629) (lf 3514795) (lf 8707691946493453205524) (lf 10537279629)) (node (lf 1369155863667154990) (lf 9297942718657935556624) (lf 8707755023276515573828) (lf 1369155863667154990)) (node (lf 1089988771729391762) (lf 1080966172667281466) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440295513) (lf 909834889686761540) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1946329093) (lf 1116982327450206224) (lf 972868784883367974) (lf 1946329093)) (node (lf 8120705081) (lf 1080959575597105176) (lf 8120705081) (lf 8120705081)) (node (lf 778331) (lf 14965932095) (lf 778331) (lf 778331)) (node (lf 139104664527037) (lf 134153237332048) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127663780156267462668) (lf 138549740404803) (lf 107759119401008) (lf 85837127663780156267462668)) (node (lf 35738222010417) (lf 117658213859356) (lf 35738222010417) (lf 35738222010417)) (node (lf 15503777959) (lf 1004406080929234964) (lf 15503777959) (lf 15503777959)) (node (lf 3211529) (lf 7969795155348894924808) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13356032135) (lf 3293509) (lf 1098955282677628940) (lf 13356032135)) (node (lf 11342758024) (lf 1117024662070427760) (lf 9002893914660080746552) (lf 11342758024)) (node (lf 15906611341) (lf 9150449847353957941294) (lf 15906611341) (lf 15906611341)) (node (lf 1990771) (lf 882810542271004722) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 3309933) (lf 8707745989688981749780) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 9150449830861283524624) (lf 1098986069003403332) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 9298239982621621616704) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905641107641) (lf 122608700686404) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14429642899) (lf 10939531288) (lf 1098971775351783466) (lf 14429642899)) (node (lf 67623924949035) (lf 13825064984) (lf 67623924949035) (lf 67623924949035)) (node (lf 843877) (lf 105012487913480) (lf 843877) (lf 843877)) (node (lf 115457138689183988937637950) (lf 1099000919121363032) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8117414155484147122316) (lf 1080963977066709046) (lf 120952453726256) (lf 8117414155484147122316)) (node (lf 581699) (lf 927837192024866862) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 1098959680724262932) (lf 7181262891) (lf 7181262891)) (node (lf 3375385) (lf 882780299124572168) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 666609717644263436) (lf 1597573)) (node (lf 1237135) (lf 12885450816) (lf 828760194950823986) (lf 1237135)) (node (lf 12027664488512300269574) (lf 1116994973444538426) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16175177963) (lf 1062972118746890278) (lf 16175177963) (lf 16175177963))) (node (node (lf 2885804043) (lf 3211601) (lf 828743699055116308) (lf 2885804043)) (node (lf 12617859212) (lf 6715317483540607893520) (lf 7305793462074738245692) (lf 12617859212)) (node (lf 131405532684431) (lf 102266795671606) (lf 131405532684431) (lf 131405532684431)) (node (lf 13724936103172250681444) (lf 1004410481391730744) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 82209907356971112272592904) (lf 3391869) (lf 9003074038853966594068) (lf 82209907356971112272592904)) (node (lf 31339772698647) (lf 1134986279256850448) (lf 1098997064119681112) (lf 31339772698647)) (node (lf 67626206978123) (lf 136353804124246) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 3959660571) (lf 963877533110681628) (lf 990889780730806320) (lf 3959660571)) (node (lf 68723839311931) (lf 837761900137103388) (lf 68723839311931) (lf 68723839311931)) (node (lf 8929278100447367282850) (lf 1004403881369075724) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 6567707497755597504520) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 106501) (lf 3244337) (lf 6936777489418304241676) (lf 106501)) (node (lf 6510092321) (lf 1135020368882270286) (lf 891810588123512882) (lf 6510092321)) (node (lf 118760544960648) (lf 1376352) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449731119) (lf 1062954526829281322) (lf 7449731119) (lf 7449731119))) (node (node (lf 15944059559941) (lf 3490139) (lf 7969795161945964691476) (lf 15944059559941)) (node (lf 131403384971407) (lf 963862688898400272) (lf 103361072988220) (lf 131403384971407)) (node (lf 50033618214931) (lf 1135007169977778230) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986667575) (lf 103360469008444) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013707411) (lf 107212047581200) (lf 8707691956389057855526) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 117659019165720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605853) (lf 9298239994716249522262) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852565098911132447113276) (lf 118760074313808) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8043618171440365453450) (lf 113260973285454) (lf 909830483788398640) (lf 8043618171440365453450)) (node (lf 139101174472861) (lf 8855256896282189807644) (lf 139101174472861) (lf 139101174472861)) (node (lf 1892455) (lf 105012756545548) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 882780298319101960) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764852231) (lf 3350935) (lf 9002857861673805905932) (lf 4764852231)) (node (lf 127005338443943) (lf 1135024766928781398) (lf 1062947375842918450) (lf 127005338443943)) (node (lf 15772246155) (lf 819750796135940142) (lf 15772246155) (lf 15772246155)) (node (lf 70926084186193) (lf 122610311200816) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1155205) (lf 3228003) (lf 7453331363877431509012) (lf 1155205)) (node (lf 3959873587) (lf 8855256889685120040976) (lf 972885277557784644) (lf 3959873587)) (node (lf 48934106587207) (lf 927847082797678656) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528305946681) (lf 107764957970500) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10470203538) (lf 11275624472) (lf 1098969576328790054) (lf 10470203538)) (node (lf 136902151184567) (lf 12214255640) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827031) (lf 1004393985495842824) (lf 1827031) (lf 1827031)) (node (lf 9445872513900345131196) (lf 1004421478253002834) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 121508719730843) (lf 95668451147822) (lf 972886377069330480) (lf 121508719730843)) (node (lf 96718788228421268288241696) (lf 136349911810076) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621357445551800420) (lf 1004411578487455764) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3178765) (lf 6936804508817045258248) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 9003074034455920082956) (lf 9739988966106397196292)) (node (lf 1400875) (lf 1135043458626453624) (lf 9002902921859335503928) (lf 1400875)) (node (lf 129757137682572) (lf 117659421818926) (lf 129757137682572) (lf 129757137682572)) (node (lf 7986896947) (lf 1004411580500721714) (lf 7986896947) (lf 7986896947))) (node (node (lf 13892706439) (lf 3457393) (lf 9002902902068126203924) (lf 13892706439)) (node (lf 4094058517) (lf 8855364976076177129488) (lf 972886378143219782) (lf 4094058517)) (node (lf 9076798002144061571222) (lf 131955220676686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445854497302812229816) (lf 1098986074036666436) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870385950048390) (lf 136350381572120) (lf 7969822195638356869162) (lf 963870385950048390)) (node (lf 94905178124558541550665754) (lf 1135020364117164056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 972882532000006152) (lf 843843) (lf 843843)) (node (lf 2105567) (lf 129755190755432) (lf 2105567) (lf 2105567))) (node (node (lf 778273) (lf 1135014320695902262) (lf 972892974139195440) (lf 778273)) (node (lf 1630403) (lf 1080959579355742254) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 122606686961702) (lf 15906726059) (lf 15906726059)) (node (lf 3522841) (lf 74773770665992) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 747674509326467084) (lf 1597575)) (node (lf 1826959) (lf 105564055797824) (lf 846774591849726002) (lf 1826959)) (node (lf 15503843527) (lf 963875884648546368) (lf 15503843527) (lf 15503843527)) (node (lf 16175177957) (lf 860285396771553322) (lf 16175177957) (lf 16175177957))) (node (node (lf 5033517067) (lf 3342673) (lf 909808493555744788) (lf 5033517067)) (node (lf 129754989936780) (lf 85771570872336) (lf 882808888037507132) (lf 129754989936780)) (node (lf 1071978770998018190) (lf 9150449851752004452406) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1135043461982863588) (lf 1004421476508172344) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 720655664502898824) (lf 3539325) (lf 91264834207782) (lf 720655664502898824)) (node (lf 65424633159703) (lf 92369445945368) (lf 1099008059235991656) (lf 65424633159703)) (node (lf 104576584825608357357961242) (lf 136354072559706) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9298289549712696230074) (lf 1004418179181199434) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644171) (lf 107212853477404) (lf 846777889042399280) (lf 3959644171)) (node (lf 4362575901) (lf 92369446502428) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 1004410478438940684) (lf 7047258181) (lf 7047258181)) (node (lf 8658034753) (lf 7305577260705321746440) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 565253) (lf 3391797) (lf 801717706465624076) (lf 565253)) (node (lf 105563922071696) (lf 14631329882) (lf 9002920932959310135346) (lf 105563922071696)) (node (lf 58829979639883) (lf 117659019247702) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194287) (lf 107764957872176) (lf 16175194287) (lf 16175194287))) (node (node (lf 1206980094371930122) (lf 3277149) (lf 6936804515414115024916) (lf 1206980094371930122)) (node (lf 1071961176664260750) (lf 1134999474738790416) (lf 972880880585080892) (lf 1071961176664260750)) (node (lf 12470512451469747699730) (lf 8855301948771138011194) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130743) (lf 1004421476776607804) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 837759150552727568) (lf 7305793449980110340134) (lf 12013756563)) (node (lf 1515577) (lf 136350717116440) (lf 1515577) (lf 1515577)) (node (lf 1567320846287716380) (lf 9298239996915272777818) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 139105067180253) (lf 120952655151184) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 33537050976269) (lf 117660831776854) (lf 103361072824368) (lf 33537050976269)) (node (lf 516155) (lf 9297996768450533867548) (lf 516155) (lf 516155)) (node (lf 7449927751) (lf 1099000914021089292) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 74773770403848) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 7969876222341210996748) (lf 9597689991)) (node (lf 127005875364007) (lf 1135026965952036954) (lf 846777890384609336) (lf 127005875364007)) (node (lf 15906463941) (lf 102266258800686) (lf 15906463941) (lf 15906463941)) (node (lf 111225898279995991998988336) (lf 129757338239024) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5301739535) (lf 3211625) (lf 8117414150532183326740) (lf 5301739535)) (node (lf 102816619585683) (lf 102264245534736) (lf 1098986069003206724) (lf 102816619585683)) (node (lf 65426781003847) (lf 12885688384) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 1004418178778546244) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 107214866432024) (lf 9003074048749571244070) (lf 1237015)) (node (lf 1116998273120780456) (lf 1116992771199516696) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 70925010313297) (lf 1004400582565707784) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445872510601273245884) (lf 1099000918718709842) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 103914386137229) (lf 927841589735833654) (lf 111056043720752) (lf 103914386137229)) (node (lf 141300197728441) (lf 981870487116922908) (lf 141300197728441) (lf 141300197728441)) (node (lf 1925227) (lf 122605479264276) (lf 1925227) (lf 1925227)) (node (lf 3326221) (lf 8707691939896383438856) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188963496839159812) (lf 3162443) (lf 7231871355800711905300) (lf 1188963496839159812)) (node (lf 1342130966965346314) (lf 819734300642705424) (lf 945857082321141816) (lf 1342130966965346314)) (node (lf 44535523139655) (lf 136351119769646) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846332147) (lf 97862910869554) (lf 16846332147) (lf 16846332147))) (node (node (lf 26939175854093) (lf 3178869) (lf 972858889278717972) (lf 26939175854093)) (node (lf 7852154901) (lf 119856431841296) (lf 972888576092667978) (lf 7852154901)) (node (lf 66526963769431) (lf 8855401038958056620110) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 1004413780866187334) (lf 2056315) (lf 2056315))) (node (node (lf 48929945329673) (lf 92369916755996) (lf 882798992432857130) (lf 48929945329673)) (node (lf 138001394393267) (lf 16107044888) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 122604674154504) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 1099008059235991647) (lf 2056415) (lf 2056415))) (node (node (lf 188431) (lf 13087752250) (lf 1062968266563715120) (lf 188431)) (node (lf 178127595151426) (lf 927841590071377974) (lf 178127595151426) (lf 178127595151426)) (node (lf 16846250155) (lf 860290894061338662) (lf 16846250155) (lf 16846250155)) (node (lf 3490077) (lf 1098953083654569992) (lf 3490077) (lf 3490077)))))))
set_option maxRecDepth 524288 in
private def p37227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c37e54598f1e0ae4110545780de173c21340f581ea03c4014440587da1012a2ac54d0f4a15a2a29d0a5237a06fc817533783624cda267c3fb099d514611588d10396200643288008c771c4c1c4456d8a9a15b231cc63b0c72165aa27c8c91213242c484544d80c6010c04544cf8d1a133a064c1a70192079aa25c5570d8a108427c54498aae4d1ca1d86c509f1133e0a084cea88f0fe4300859687170f1c1c5482b90ae20aaa22c13909a1510e00b801f011551062e6943aa87f006c045543d8aae1432a1dc06304c950e62aa8557099517362e685c90f1d50de1408388a86b0b24637543387f604e426754318e260e2aa17c3fb099d50b647187d391861f4a96ad1dd23d211fc8fa52d1a5a24b5423f92dea6f31984416d37910591f2e06e82ae8cef170c33b831d0af6093c3e588da871b0f1c1c6542b878e1c4c1c65429835207b2a13c7930d261ccaa12c239019e048a160c3cb0581508e1e2823b07c550862cf85d8a83f0af4321c6470c86165aa0ec09304fd3ece2cf84049f0f3e1c7d9810b20493e1e08781111f0d506e3bd87710df550663ca8732a6bb0fc42f7935d2829505e1e3867f0d060e22a0ac09f04fd101e2d285e707da024c01c840690df230c43747eb91861faaa09c5af0e9e1a7aa08c7510d411fb642b87eca81f161c2c4871ea68f173c9a348278f561d6a3f2c4a9046a1e842a68633078603741b488c51196248c47c8803105a24843f288f7281a0abc08c811b0cbe198413b85bd00a6024c01685e70b3609fc4148827118624143e288d7103a00342bd824f02d21ad4101876f03221bfc1c6540d8c660f0c16480dd0559502e0768122a8130edca03c7ab07d150163cc83d6a80715343d084a90ad5500611e83e888070fb42d28402a7ff4db440753fd8e1e1e9c3c753fb87ee15642ab84269077027c13e4125922220ea090c125041204829fcc5ab0b4e4bc2269c14109a50c961e08324a7ef1f3c43453d1877a4f429fac03308054fce1fb806901f2109a9ebc3f70ab24f5c70553f186524d1a9f7c50117054fb6014934b05c60ce29f5c557269a00a40d28220a7d321649f3c92310594f962a6856b03924f8e46393e192321fea387c70f0e1a165a9efc5f90c95098e1208262a68f09049a343eb878a1ebc1ab83eaa7bb0f141f553db847a04929ecc1990a414dfe2ac80f926fd12761fb82c1093a4f5e0378426a7ab2184466c8cf11994f4e1da8756a7a308dc1ed53cf8e16068c1bb53cd8aaa0f1c38e878ea7971a340a082ea83e319f42cb86bb0d4507be0f7820503e14ec62bd93b10c254f262e2805d08354f1e12393c580f24f0e40887cf92261f3a9e0c63f0cd14efe09b93bd808e4eee0ef81528dfb01bc21b46f98dfa1dcc37c53b98f6e204a9dbc8ab12461fba9dac7270c2523ae016810b01791efe3df88eb0c1d4ece4398866a763239c48888d2a75f195430753ad8ca64eae2f2860ea753179c30753a78caa175a9d2c4030c26208e43587b7920a23aa203c27f10461edc4338406a5230bf494853a38d9205d419c487f90fe244443353a190fe2444407539f80724e762d6824687ff0fb41ff539b8d161c7417653998d9205d427b53978456080c2b48803124623129cac521040622d448c8804a72703049c8c87f12221f5a9c7c1c101854e360b386af031a1b849c5c7f5119e24329c4c63d0cd11856104820705821e0c19d415d8e2214aa0abc15d0026055a308c6150ae21842336d38102a5199e33387750cd94e1e2f28612a70b165c325867f0f1d4e0e2b985d6a70304d40998220a6df16f49ba85d910334dbc40c537f8c9212729b0c3cb057d1d7e2ac864909411d763ae87710ebd4d061229340800b001400193609043156424e47cb8f9620829bec81f10f7230c43d537b8ede19844909379924623d29bbc91110fd21ce3db8872a6eb00049b9c5bd04994dc6439936f922223729b6c91110454dae43a8880a6bf179c9af536980064d8e2f3827c91ff179c2f2917a914f237447f93628f871f0c4535367800a00049b2c5bb0831237e2ec87bb8f76237a9b1c5d90aea1a5a43ac7bb10e94d862f28446a6bf239c309535d888e1f1c414535b8f2a1982443c81b04990aee1e582ba8f8f1f1c443481b9036244c4125359922220629abc7970f42182a9aac5bd0bb14d4e09c815aa6a3232c9a7c8f90fc94d360b7817300514d2e0b8816d00510fa61e283e8a6930374162811aa68f01bc1325345875208ec1f44c9f909a248c48a43d9877a0f625b5c13705d51a9e3bc877505060afa350c6a70b021a825afcb5f069e0d046044b5f984a0d145fe4b5596be2dac1a8834516a92dae5af8c9f06862daa5afc34f06820d345af53438cba19649495341826e1a0c175533f840e083c0f6533d8482007c2c58266a677082410881eca6730ca41b05331848216241708266a65b4cc499c932ca6534ca418082f1243d40de81b82fd20ad4ce618282f124514cde3bc8771050e0e32998c30126614cbe180932ea66b1de43b881a907154cce17e918aa65b4cb4998c30b05ea486a997c30b23614cb690782fd24c947068e086590ca646fa8e0d1c10cba4b22995d32b2336197492b532b8cb2194c8cc5329a4220bd492f532780ce01ac1104acd858e0b2c5665325808e056a200c3ed08014c8e018803b006e3e0a990c23707ad) (ReplayFast.packedGroup 6 0x23342b647c78f8e202aa81c0d90539540631988c511964f9c47b940d0cbe09dc302829ca9ff0374319941ea9fb14e43cb856aa9f70a043b88775071a0844a6347e585921f92a7cd4c70efa0e32a7bc19729eb1c141bc54f387b253c639a94ef9206216aa76c0c10bb21eec3ec547ba8f6197aa75c56d28be0632a35c7a128d6500aa74c7bb11d1539e21e848aa9cb01c4124826ea9c7205c43854e1a7ce1f82a6fc3d728f20632a6ed34b0675536e073848ca9b31c7429741938326072aa6bc6210b2d53569a58334a9a71adca68c16b09c9533e25482cb290551fe318947ea99b0f64a468118a9971c5c0d682e5071d531631982c72989532607694c785024d82a62d495298723f432f54c18ffa1fcc0c44805a7c22012a5fc6250ccd52f622d8474a9771cd4400c801123d52e60448120a96f068c3858378a84b03b4a1254b580c6098aa59c12308ce2082a58d46b0ad552be0d5852ca95b18c424554ab889a14b2a54d3b90c25521e1159486a923034411c9490a94f114405854a5889a4dfaa51c8fb0cc15286226949f836a1c74296549d883a126aa4dc41d093e1e0c27c549981a6048aa4bc22b0ad5525611494938f460f62a48c0ef0245523e1e5855926fe1e3c227867d0b2d52363f38860a91703b49b054898f4a0f62a43d403290b4f8c0e654838f4a0f64a40d3d50ad551fe06f848aa8fb23dc33048fd90c623f2a3dd4750ad951e63fa8860a8ef15aca3ac8cd11f551ce3249360a8e318dc157546f8f8621b2a36c7030a3d51ae39a94699206231aa33d40310574d4408d480d90562032a2ec8d7118951663e488c4a89308ec9ee544180be018411054378406236aa0fc1190cbe1fa447e40198032022aa02c41d09f14fd606f811aa7db18f433553e58f2e4f6629c8568a7af18fc15e53b582821a3417653a5801e006c0ad47e5878e1f9224ec3cb09394e5e1e59458a71f0f249f6538d8a9a4e5a9b2c3ed27490afe12082bea6bb0f2ca0f534984825102990c22b27c93ece01893c6925b140c9c648a78b3a229a495c241289124a601a938e924f168c9da4923878e517248cc0331f65245e04f935c8f970f0c3e54913879650da488c3bd2809242e2ab93d6920b0fb49fa483b8bde20ea47cc54f27b118561058614919f0fbc9b248c38b42091a1edc3bd07b50ab61e182ac88970fc422548b784664d222b5c54d0ad510561f7841488370fbc20d432787820c9a157c3c3055d111e1f8844686470f04191432187820c821bac3bf06e90ac61e182b090cb0ef499043d7877a0f5a1eac3bd07a90f4e1de83d2897f0fcc25f441787de105a20cc3ef083112ee1f984ba897b0fcc25e45218a9e1482245c5530915201e432880690c72194431485590ca2152425c865109520ce43288328fef21943fb47e990ca1fa2101c8cf04051ffe46787fe9123233c4484857919e22da3f3c8cf0fcd1fd646787f4801b215c006483990ae20e240bc857102d1f7e42b87de8fab215c3ea47c591861f1244ec8c311391f7646187dc9153230c45448f791f223da447c8f9111d20be47c882e9083242c42049039232245a45ac9191169213e48c884e907f246441f48d79246235a3e4c9230f9122ce49188b29157248c455488b9246222a426c9231099210e491884291e723cc48148bf91e622fa45ec905117922664828898910724144414837920a20da3edc9050fb5225e4898896906b244c41a48d39222234a3dac9110f69228648888a08edf24a43b74925925a1dba490c9250edd236e495876e91b3249c3b748d792421dba2bdc8d70af5235646a857a91a7234c2bd480d91b615ea405c8d90af5080e4058202901320241014807901a080a401c80704051f264018202801b1f2400647c58f8a00323e0c7c100191ef63de800c8f731ee400647b58f6a00323fdc22b0a9a15ac46389190ff6065c0e589170e0a1ccc4628923109a0bfc1bb4373877e0dca1bbc3bf06ed0de61df83788a3f153c28f44e38aa2138a272c55109c912262a98488891f154c247448d8aa61232222c3f1088911261f8844888870fc422144c187e613022b4c54d0ad115962a685648acf15342b35455846e515231dc3c70c7505762aa815ca8770904a1d54478486511aa18c3c7286151161fd9444a7e3173c9f85403846a500a9e8c7a527a150562f79414a8cb08f4a0544d38d1a134a9cdc24527354f3e1df93cea7930fbc9e442bd87960af2161c3cb058512862ac84a08a4f1554293445b87f2116a5b5c24516d5126e2ac849a8933156424c449f8ab2127a19bc3c9066d0cee1e4833a867b0f2419e44cb87f6132a1c7c3c7071d0e261e38388870f0f1c1c3426584820992133c24104cd0b9e12282e685d7091417544cd87f61332130c24104c113ee2ab84fa89f3155c27c44f78aae13da19ac3c906690ce61e483388d4f03c43535345878e4d12177c24505dd0ba612282e885db0914176428d84860a32213c3f7084d13461fd84d089e7155c27944f58aae13d21f2c3c507c90f9e1e283e687c70f141f1452f8aaa14ba295c5550a5514a62aa85288a5b1554296545787ee515aa1cc3fb2871502611d9408a733155c9cc53cb848a4f2a9d1c3c92745518e31f866aa8c30624a2fc8c90fe7242c3f942bf84c209942e482be900b201410148479216211aa2ec281070d516e11d83e88dfb)) (q (ReplayFast.packedGroup 6 0x592c17a82fb1dee3ab46e885af0e9e594ab2ac6812865594e1e483cb0d4a16241339651801e006c0ac564f84d257bab26c74f0d4957c61e483c52be1592e17e8e6eac930f1c1e483cb2c8f0ba417385890036099ab22c3c707923bdc6fc8e6eac87024c05e5641ac420f241e585b70b76099c0318d66ac7f161c13354e38062538ab1ec3c7079658ee30080af0519235646a85d8ac73542c2eb55058bde111a424d505109158de23f8f3d0a223cc26edcf3d0382376ab1ac10902163932b19c2670b120bbab18c5051a5958be3e18878ac5b140469d4b098a0614145844b0d961a2a3c2808b14ac574f0c12356298aa6039c101562790ea1ee2b12c7c51029588e3c587790cd6087424f8db71b4236946c8847f0cba2bdab10c3c90796587e2e7806f04cd5876407881510264ddc3ee87b7088e02f4253860eac270254b09561b8b761052b0cc6530c1d585e04f85ef0891585604a80c0ac2720543ee80c0a75f050434682ee8c1b1edc3064e199c0e02f2709cced069632726ffc59b275d37e634182e89be7024c0604dc18b3619542ee4d8b9c3237e417d82f51b8237fc70985a102ae077c6c58037048e37cc703c7db102537ce1e383cb0372077c6c580c1011a024c04a8df31c0e180414656119042109ab07c3c9078a1bbc1b0560d8e9e1a82b05c86f080958260f09324ac0f1d3435056058d021d34352560190221eec40987b70b421954b0056038d960d82b00c60f0ae61752affc5bb00aa106aafec4e7286557ee33d8131097d57e602195f782720562afac42f0df557c6af8835eabe71a04a2255f18ef20f243c383c506ba1bd270cc3c707920ba4ab986831b820c3c70c55ef87920f2caf6c06304c156163199584abd70e84488557984120844abc55e9872e05ac35b82d706820c9448895e790862162a66c7a304660b2ca6655e5807e578e1ff94e3a9c6091aaf0c03f0076422aaefc24304820af2aeec4c709f5576e3d68664aa271a2ca8947358e0a1cd2aecd0c7061e4a22aa9c02901ea554aaebd36105820a1412b85968dc715a4a2786e2aa2f039ca8b55d58f061992abec23501be55f42b655d381a208e40f655d18d5e059c11881890fde22ac272840d0869573e0da871d0a5555be3cb956e81d703a40758028a91b52341ed55cd832e572e3828376a8570ebca1555c98f2e14cc2b555c787660fa2a95c235094a54aa193c6b702d60c9aadec35b2b79571629c81ccab87211c42855c1909e2482adfc539187951a6a348738ab7b1ebc9ee54bb873a52eaaddc5371a4d521611581990a6a52142b455ad869656b2adcc34b02ca1ac419355b78a06344aadac17509f553ae11894eaab671c0ca5855b184620632ad7c6af0dbd56b60b295aaa9ef305462794f7174156ae3ce82310a0a53aaad4c22f07421e641a683d688a706ac229852c85e71c0c3d281a30a4222e4459886310aa245443293cf05e61cca998c211081a124c27184b30a5122d699888b49a1303440904af995f2350458c84a51a192be657c84a9094e342257ccb1509462be2ad3c64901f2127aa53c0f3294d5696215826eaacb05acab255a3885609d2ad0c1d92701567eaa18404aa430ec4a905489846e5222acec3b90c5a0364150559b835250c2accc6832a39565e34186a2aa47235ca915351a6a20462a7ac1a929e9507e3d08235283d20264048118a8b31534280816728b215b2081c197077e089c08181c701fe0424acac8030fe60612081c7fd0ff21fcc3e48103030955feabf81af05cd564e2d7869eab23014c12755678c92559aac7c2bb042e0cf2abfd3cb2afe0ba2ac6c70528d5562e0e581f9030956260a582250395561e3818734ab0b0b2432f558385922ec2ac0c7f510915306a6081d0aab7556c0e54fc385fa3f0aabfc68b0a5555f6245888f911e232aa14c0d9075a50a2abdc6c305d955e606c81e6aaef0b5c9e7557585ae0dda82bd1c320ae04247f6550185925402ab9c13705cd55c60ba84f8aadf15a4a348732a9631e5ca58556d81ea0b02ab5c3fb07f214a2ab4c2d72315559e07c82c0aacb1adc192556388aa06cc296555f889a557aab0c8071125557e3b887750a5a08444104ccd8e0a1c0c666554b86aa4f743b987752a95557640081ccaab71ffc42954bb832e1c14a5d81ccaab31fcc40155578b3e1012aaac26306751fee29c87faaaa70a0c9b05551842214b246ac7bb11a9553e059829aaa9b094c15e82bb0f0655223e3c48d091616ec3e38448aa97094c1609549842e0ceaa7cc3a729f1551e140947381f251caaa2c7df10e1064e0a48192aa871764aa0c7bb10d154fe0f7933b03da047c0218081034954561e39514a883010ca208028aa7b010ca9dd441011554e6a348568a9571c44a555483846e520aa9bc57f2a6b163c3515533883a10c2a98c1a904ee0e32a97d48d27a154b63ff8860aa57037c08c5529a9c61012a0fc63101be507aa7cd4fb05020fa4102820929f1549e3d89400a9eb0a04a1541a7832e53d20d2c1a5034e00a2a7ac39d29e9501e11e9406aa4b06ac0f648b586620baa404d34f1011223645a888caa4723d432f5521835250aaa8fc56d28be063aa8ec5b30d45546e3ef88f0aa331b043c755178c6e122aa8ac7170716544e343878eaa231ec41f4550f8c6e0ab2a86c5d92a171eec40855098eea0b02a83c8612a0b) (q (ReplayFast.packedGroup 6 0x38ae1e383c503c638aa733c50f089137464938e371cde0bec6e84e5d8f92216272ac6ef2821389e0988e269c7b16b401f82469c6f16b4af24e2b8ea20eea713c67b0981387e3a68deb8b5e1a926d4c92705ea39ba6d0c17f00f5364e164824c9b1716b41ff4d858bce184a6c0c5af2c0935f637786a09adf077c0ab4d678afe592a6b0d3590499249e16a89270b5a16acb224927abca249a411c4051046183a6aec3c7079237e263ac02105cd2bde1e383c92ae5249e16a83c7079255ccb22830f1ba10f3e2f38926843308646c58c7515ee16846ae83cf0062091c4078815102221cc3e987bb1acd0f3e6b0821915ee16846c583cf007600dc6b78ef72c9211b46c94d6f8432362c1e483cb1d1e36046f580632cbe162413343cf95ee35841e78d5d0b42091c407881510224ddc3ee886f0f7610146ac8e3f1cba11b422f8d911afa590a6aec2191b16588471e43cf9ac22bdc2d08d8b2c420f3c0388031048e203c40a881110e61f4c3ee886f0f7624146ae8d671e263b242368e452d0236826b3c5bb00aa175c03c84a7083135760188d611b1658847808f491dae015423680791c9a04246d443cf8432362c1e383c9079635746b383cf1cfa35bc6c28e2a9acf357410c8d8b2c420f1c1e483cb1cea359c6c28e269abb08646c583c707920f2c2c3858f04ce006c03182ef1ab90f3e6b08d8b2c4208743c5849f04322bdc3bc83c51c6e39546ae8e1f2c9e58f4148866b1c72399c73c8e6b0cba11fc1e78cd89cab59246c54e378432362c1e383c907963a3c71b8d811b0b0a3403180212c65358610c8d8b1b0a58f46b08e8b0bce3952745caf70432362cb10967b1c793956b248e1e9b0b08646c596211b0a38f6b248e749c674ee43074d8584322bdc6c58d612cf61794b248e789ac3362c10c8c75ac9239f210ccaf70b42362cb1082190f02084c3c38d611b0a31d4230846b0a5a38cc1f785bb048e203c40988110f6e1eec71e8d8f1e323cf42f2938711a61c84393866f0cf63d3c79885b309961a7428584f89c7b358457b85a1048e20443dd8e331b0a31d423683fd1e923564b434e339b0a31d4230846d1ac22bdc2d08d8b2c423c4c7808efd1c43194c2f28ddb8c1e23c46d2c817048d31d66b08af70b42362cb108c75048e36944098e450f6e37fc2f385e51c4e58f477e4da595ee16ec63a8d610b42091c40887bb1b1e4e9c7264d8f8b76356e32985d698eb31d46c596211e26358457b85a11cba091c40887bb1e9235662dd8db698eb361457b8d8b2c421e2c10e877904160f2c1e2845f093e048c3358d591b4236a46d296231b22197423f8cd9058a31d26acc21d04163614091845f08d2358457b85a11b1658841e483cb267a09041098d5900e2018cb2780452c82099c1238587101e205440893770fba1eec6ad80b10052363c04996431be635f47808f191bb617bc09c84492c6e111a6bec0931b1658840878e451afa39226c7c78b0ef219ac57b8e1d1c563884087865d2d05356e6c284691ac20f1c1e58291051a023405e80c11b1e043c72a81c51c7935663c587791b0a19ac10e820b0246117c6b08af70b42362cb1083c70796356cb1a8247102a1f74b2180bd1ab20234b344d8f9e7a071475a4d599ac22bdc2d08d8b2c42363c7138d591c56015408593c69b0b358457b85a11b1658846c28ec90b7638fc12388110f763b5c6dbc65d0bad36166b08af70b42091c57b85a12a5135f62f7847f088d3586018803f1b16588417882fd1afa35846c2960f087135f66c5877907921e1c1e580632c9e099c74a8ea90afa162421786fb0d452bde6c58af72c9e3a8c1788e8a95ef362cb108db715ee3ddc236843495ef35f46db8e3315ee3baca7189049e1f205cb454af787fa36dc0698af69c6759942d3846d1eed36de6be8db726f23ddc71985711e1d38ce6db93791eee35f46c5968d0bbe3d0c71985ef1e4e117c77b4f4380620f1c1e5828d011a39640848e19048d3c3e6c596211e1e01542b7966508be3d0c793847f012a59e420c568da6f23ddc6db8d7d0062091c6c596211e1e203c40a937710de2414775845f1e863c9c23f8095088d4de66db8d7d26f23c9c04a968d102a1f744758f42ad1b169cb45c031048d4de6b458db70b4e35f4018963d1c66091c049880f102a204c9b687dd0f6e09f405e88eb0c1e184c31981090f2a4de43e5568b8bce1794719963d1e4d2bde57b8e58800b11fc002936b26cd5a2643783fead0f38fc2368e5c95ef3bac57b84611e4d2bde3c58d8b2c42087421e84a10ef218143328f0f1afa3d0c32c847f02222bdab42c7d90f9e01e2b41c3c9078a176c576834915ad5a066c596211ace389c084963d017a025477e567f8b76175ab3ec0c12a364e1ab3dc59b0b76194c2eb94e90c1d35ae3eb9377088d356e10e878b093e359c6ad8d6f1ad61974087847f15ed59e69b58446acef20a43ee8df2aceb0b241658b46ace71a04a1753658e4e4d92b38c3c7079659aab37c6810b2d59b604980951c4658f476753f7806610149fb8078acd70a8414b96698bee0a32b33c87b101520362f7880d28293a2eb248e8aaccb16842d68eeaacc7211c40156618f761752b2fc3c7079204dc177565d82ce56bcb2dd38b031120b61649585105a1f2ab2cc2cb2caf0b24634565380aa01eab25c58f0d3d3bdeb2495e51cde) (ReplayFast.packedGroup 6 0xf5a394c20d042a151c0f5451d8012155c28e46ad801259047ad8557025604c46f48e8d0a3b4d041ac8c32855715542ac8d050a221184794400980123bbc155846b1ee23df43c4877f0eee15647a3846d1ef21d5433187271a4e33ec2518d2a8557002477784d90eee1e14155842f1ece1bcc28e85030a831404692451d9efa002477782ab085e3d9c3c287770de61474794877f0aae117422f8f711e8e3de43aa855b0e4e34ca28ec42b1e2213642ab85591e8e11fc67c850319e10aae6dc80091dde3df43bf821f0eee08346bf82ab1e523d1c08f845d08be042c7b88f790eaa1c9c58344078f861f02155c2ab1afe36e40048eef043e08347a3811f021611fc788851d080e3dc43c487771602128c23486631605101e2988511080e3d6a28ec4291a5d101e7b88db9041a0854b228de903d2070454f42ab9afe36e410f820d0ab23d1c08f810b15e5002601f8f7d061e0022128c51d03463ca4b5a846308ca38d47bc84071b7104b6b5a8e3481ab5ad42328e351be636e204cc09900ae0032004c7291bd23df4ae8867101aa16a4202886d117e219c450935910e60ff426c83510d2623cc7b885110a2a3ca4b5a8e3500125aa42a0400989b208c43ce8505125a155c26c85050f3a08c46a8854b0ab212fc004812d03121fbc3fa87c9121a1b8435686b108363c44a2b8e1505560942479cf7d02ae078c1858ec28e5337a47be95d10ce203542d4840510da23cc43887df0d2e58b47b896311ef21ca476196bb83c6055ab18cde91ee258c4b54c1b902ad58c623784631cb736e47a38f29012a396c05d562d8aaa156428885370e4e3ca47bc84670bea116c6dc808d018157467be85570aaa574206acf7d0aae155406a95d1aba23d6a697c4d90eee155c3c285551ece1bccb18962d1a5d58c62ab85550a0658c2ae8c3fb09a63a34b2296bc81ab3df42d4840510da23cc43388a109b219c425d84c102560354b5d95d10d2e1b2c28196a8ad7713643bb8785067e1bd4b5d85012d515aee2aa8d1aaba313642aa8d1b025f059c11885010f2e51842b440d59efa16a42028867114219c4260812b1bd204bc093800b09b212ec0b3886d11e621c43ef8d510eee152c3c285550ab2346c67996bb04621404a1e86cb0dea1a5c19f85390312055c0ac87ef01aa1f246dc80df017524b649680712ba15b062f288a50f86220c43684490006100ab5fc06527f55af617f8de8a7274e4c2244315862a3a3257ac10b08fe2bd25e8c0b3041a08542aa8145038207a42888bd0ad77155468d87770f0a3d9c37984ff1a3d5a562ab85591ece39e4b4a56b98aaa2f6469085351a4d5ad62aa85592d6302bc300845aad5f04dcb55c68305d9396e0878e5aad3b042c54f4b8d8ea215223edc7210a91136626c8f67043e0834b5a8db9171a3ca43ed8f11085a3d1c08f8d7f02162a1a5c6d69d0f121ddc23196b08fb71f6c5b8c47f1e8d1f6e2ac8b6e89b35abc3ed8b8d16e25adc38196af0d221554b4e87210a9214c46a88789043e155c10682150a96156426b84d91e22515c5be8b6f0f2e5aacb5a81e707221ccc48a88d70c6e0b045a456b5ad3a1e243bb846f2d615aae3c284fd0eee5aac37d96b72d5e1554b4e8b8d0e4215240f196b51d855ade2aa8b7aad6b0cfc348877f042a2df4b40839b16ca2d841ab934107155abe27e96ae971b2e343c487772d633d1c33196b0ad6710ac08f56b18ab25ab65be80e596de128c5bf40e381c603943da56ab96e2155c28696ad1ecd2e36b4e96ab171a151c0ab56abad5637a2b57cb710eee1e147b386f32d5b2e0427f8b7cad575a742378db9171a151c3a98ec3037e2c925c6d69d1e8e11bc10f820d0ab22ddc5c684a502462a42b4ed69d1ee215545be853316f55a3e165968ead4f0a9472d569d97065a741dc96a6ad5350f47b356a79ee25a6e2aa969aad4b155c2aa9634ad4718b43aa569f80960562b4ec20d042a3b0cb4e969f03da011c17a8e8d2d4304dc0ac569f82ae5a7676183091bd15a6e5bd8b7d0a6a2c92b4cc6830d495a5e9ee8b54ad2b135c788550f860637a25c2c0e72a1d2dc6b418f470aae15645b88b8509462e1ab49c5570ab233c42528afcad231e243bb86648fb759047ad47d18fb61f42b47c7a30c6208cc253947d07b55a363d084a9280651d6a3a8660ad0f1e8c1ea56838f121ddc335547da8fa217ab40c2370f4a1c0c29983a12bd659a6a778732accb00b4084965fac5601fab27d6231b71592e152824cac17582c47156458aae1554b1b56418d0250e2b1bc139099958d61fd84d29b27175c6c98078ac67155c365850c9b47368ca2b8d8cac47167caf2561d8f2e1ce2b02cbd92bab14cc5e855b58e3a06d41c654f38f321c0ca7948238bca1694411552987260bfc9e754e3848209b29e3d44f0dbd4ee636d85d896132c24586537980ba093299ec10f01793e2e42783769eef0bf41878f969e9f02542f2961c9e9311fc5794f438f5a57543794f3d8e22149a798c59b1b1e3c9ea8582469e33042c0614f13812a02f2780c3f3025e02443da4efd835614ba77bc37b05d93b2604a8ec89daf16ec02a84189d9317942234eb58bce5072754c32904c93a8e38987569d2b16f4ac84e8f8b761762745c32905d539f636495b49cf3109c032843a9ceb00dc0188f8a9cd70a1c0d88386903b093416888371039)))) (q (q (ReplayFast.packedGroup 6 0x156425b8ee71e8202747b1842f0852047c18a44b781660ff423944818aae15642de85bb08273844a2b8f0c81ab03540d0c0b308e50356b2080d50556104c7b18f59013b3d0404a83f10aae15640d08481013a3c32240cf410166087c2ab820d0aaa1564a2b842b1c22047c6bd80532d2600b4085807915fe1f3425b87b483433d04059821f0aae083468984d71e1a10ac08f81a11af5104eb2080b3043e08342ac84131eae3cd42ad8cf508fe3c1c215811f034235d2209c0b3081f144410f820d0aaa15646798d1b081e156c23f84a51e165acc57f440f8aaa346c2ab8d111e761404b5b42ab8166087c2ab820d1e3e3c8c7928f1d0ab6344c26b8eff0856047c0d08d6c81ab02ccb20821f0aae08342a58559085e10a408f82ab1a9a3c7c7928f1d1ada3bfc06a810b0a2a144c5808af315fa157c2b08483090a137c2709436855702cc10f820d085e047c214855905563d0418acd7b02f23c32155c0b3043e0834217811f085259042ac80d50a2204b679a8d7502f23c1a06ac42f0166087c106811f0aaa15646798d1b15fe12946b981091c9d02662888e26812f04dc176405b86524d0202bc231100e025a004cf47025a3d9c06a80571dde0024b208f5b041a08542aa805b1ee202642ad8de91a361444794815708c207b202dc12d1ece002402b8eef2c823d6c2ab855908d636e422e8f2900b6055c0dc817b1e22515c2158e151afe014c016810b2d0a3c620bdc4d708fe05ea128c2510aae150468b42518aae06fe28295b680b736e40968f6701aa3b0c26c8557041a08546f481e7037e016a0bdc5570ab233c2096c0571dde087c1068559085e10a46bf8f471e2204b47b8846b08ba36e408f8f2902f3042c7a4412d80ae3bbc00484291e223d1c06a8ec32c823d6c3bf87770a6204b423684611ef21d6c794872d08fe0aaa096c53100ae3bbc7a3842f1afe0354761821f041a08546dc81ed023e042c0e28a9e81ab002402b8eef2c823d6c1f980d51ee202646f4804b02b2055c09381df1b7205ec6bf802d02f23d9c2148f471e22042c02a80790f9a1ed404a8093025905e606a8f7102f635fc04c8de909b2055c0ef8db9043e08340bc85011e8e047c0d0c10b160105e62ab817882f7015c77780092c823d6c2ab842f085605ec7b340998012015c77796411eb613642ab80991ece05fc6bf842b02f73c4426b81799e8e156c68940d580ae3bbc00496411eb613642ab85550ab21d442a481e308ba37a47a38f2901323d9c0bf8d7f08563c4404ec4d708fe33c204cc0571dde002426c8557085e14346bf86ef02fa3a9202bc5ad007e015a02dcbcf0a022f4a02bc0092c823d6c2028871102e015c093812b1bd20564023939f1b71015e06a840510ce05ec18a8f110012155c28686ef09fa2284b208f5b07e615542ac805719e6344426080e3082219e43da805b0132026c04e812c81330024b208f5b0aaa155c68884df09b2059c2ac8cf3046235442a588071e8e025e241855f1249016e26c85550aae34440b382311aa21ddc106854b1ee2016c40388d128aa4f7466e405b812202746dc84651e51015e06a840510ce05ec18a8f11001259047ad805704a205ec00485570a1a1bbc7528b7109b208c44508873001259047ad83f31aa2152c79496b501c6025c25f85750cde19ec20d8e8d013219e402d93948133155c29985351a322f3ca9082ed026e543a04bc3f3096a05e202bc0d5080a219c0bd83151e22136411880090aae13f443587b710e621c4b208f5b07e635443c487770a9615542ac8cf102ce137c7a380570f6a106404681a10ae616fc04c8f292d6a116c71a85f50126025c7bc86631b72080c67b84650cae3dc428988da8133068426c8231001259047ad83f31aa2152c28d8511012a02647b88db9100e11bc49293571ef1015e00496411eb615642ab8cf109be12d426c816704620fcc6a8854b00ae104c4698251100e080c46888b9081e14442f28f710ad23de43cb874d19f5103e3848d510a963ca429096b50abe38d42f588da84a314541288f70825b04b479443b780ba171420c43158012155c26c850d0dde3a9410d87850ab2515c2168e15067635fc7a3817d00a64fdc6f484a526820c54650417b8012155c26c850d0dde3a94b208f5b07e6086c3c285550ab2346c6898cf5096e12d40bc8f1128ae0cec1a18ca882f315542ac8411081e1ed4469808d0882177c22d8f2881ab101443887df10ce0ff400496411eb60fcc26c8d510aae152c2aa85591ece05e468d8d1319ea059c25b84b509ae038c06a8de902f65a542c385b711a610fc31a8f29091e116c449808d014e201c6dc8199018103560bc85571ece0024b208f5b1a26135c43887df0012055c2ac85571e22515c70a85551a3659047ad8789043e03547b885111e525ad471a82c32d4e31ea06ac1b903c2035472d41799ece21c43ef886711420024b208f5b09b235443bb85570a961e142aa85590a0214146788d111a2e1bec1db8d190a663dc42a482510372035479481791bd214743568e8d0cf612fa0bcc7030f2e140411888a107e604ac0bc84bf01c619d440388d1124a1204ae443b7867e136428085570a0a345c2aa8d110ab233c411888a1001259047ad83f31aa2152c35684bf01c619ec746851d1bd205e40a58bcf0e520e443a883b71ee2336c28a855d1cba) (q (ReplayFast.packedGroup 6 0x17b62f684290b7616f418784b70dde16cc35186831a0b0bec73b46578dde14322f6c5bb0b7a1e243bf877700ae06846828c5d101617b42358663096e055c3aa830b03be195a6a4c5570ab2352ca2b8d489ad338146abc26900c63aa26a8ceb328ae38026a7ce7728ae37ea6a6c5570ab23834a2b8f069a8f4fec027807a9a5f155c2ac8d6928ae355a68fc5570ab2515c9de8e009943155c2ac8e9928ae37f257acaf5081e12dc6508d1f096d341657a840f001216f42dd84b71a0a347e17e8dfa9a0b00242dd8ca18aae1564a2b82fd1ced31762ab85591b452e36134943a95eb068409b88b915e92dc606c815295eb068402b964f2d3e367a45cc04702b112062d7964c881f002420787db08da11bc773803f0902168420288690f76395c3058f408fb7015c3ed8db490171bbca1e440f80ae103c2bd81a1101600242d0821b0eee155c10687850ab210c421d83f728ae39e4032858d0b6e22e419e82950ce62bd401f83e906c21b2cacf4af59d620bd473948b9808e1dfc10a81372d5e00a405293bb0719202e20781a100ae15ec023943d0dde055c0ac81df026e19ce33982f1060239b2339ce9305ea39a2207c1a12c8a015c025845f08da369c6d7840f287a1bbc6cb815905e204dc6ca457bac9e367a0d0c057001236240d085a10af637b42368dd5007e101443487bb0ce6377a366c32905d119ce6e4860b8b4236da2bdc0090b42015c6c488b90d9a37c42bd8dd908c211946ea8de7007e4d922bdc6cd0012168402b8d891bbe22e40d08df10ce60fc42bd87b70ca6182c40587271baa11ac6f3492d8aaa1564053845a917317942f38dd92d6a3712366c8b90d9923ce2ad84b09173181402b8d8900121e243bb85550ab2588c6ea846b1bce11846ec85110cc6377c3298d031a7211fc2ad8dd708523792405d689101519ce2ab85550ce219cc6f096351b95229e73c84308fef23742e947dbac9e11a46cf47c181b2055a394c34d0e4b0624384d47907ad1b4679585111eb916fe2df8be68d9b59046f046ad8a6e1a5e29c8d1a8cf35504a10466f8e4e1a5a32bceb91d821c9c3298d2a8c6b00840ad45ed8aae15642de85bb02590c56010801102b1015e02b96b5062a553a2f5c311108221422dfcd3f0a6a350a18ac0370012168418a8871080a16fa18ac55500ae15642fa845b004202340088315006e1f7c06081b902a637222dfc05708be0c5472144e1ac72091a18ac0370012168402b85550ab2158440a87dd10de0c542fa845f08b61014046933d1db50c5602b96b52a9d015e0048057006e13842df8561102a1f7418a8f2b012a02f40878f4c8bd306e406043158012168401b856110221eec32a8315037a175a2dfc05709c200dc00485a11c96397c2b083158bca025418a44e188d200dc00485a10ac220544379683080a13822bac13702a5158601b88c28abf543412344e19c8602cc10f820d1db6048c32e84e08abb10bc23a451d88fe0eda28accbf05923172289ce4b0166087c1068f1d024613860878b02899b598443444bfa75a121623f88e726ee3b2218ac555102a204c3ee87b70182184c0dc87da8557010ca1f8158825b3c54a2b8e1681ab078c2aa8b8c817708dc3d283db27aa515204ec4a9094e33d202bc0b30012155c10682150a96156406a80571bce37646a381e91be20fc404a859d013a375401c840510ce21c4434935926ee1f543ef87bb025a13f40d082ab089217a42f683151bae515c2168dc31aaa014c05d87b5284201ec12781690d9a1b54368855d03110c566f88de7055602546f88dd50b3a00e4202886726ee111423f8dde8557155c2aa85111bc20fec26982fd1b9506862ab85590b7a16ec6e194571bad04b66f88de700121ddc3c2812c813b37c400487770f0a0274096cde50de61b4c28e8d250a6a2f5a04ec09d1bc214446ef80b3043e08342aa8559085210bc6eb8d55023e2bd204ec09507e2155c2aa9439099a1624093801b085e4fec6aa8dd71bbe00b423f80550f7221d476b405781aa02cc10f820d0ab202740d0964500ae0aac18a8429085e047c09680d5013a068402b851105560c5427e80b30012087c3bb8557041a152c3c285550ab2347c68d8d1119e61bd419f8b7b085e10a41188167023e062457f87f3094a037c4648f531e0a353c6b988030ada10440168f010e4a229a18ad6450eee1e142aa86f3090a0c54692855b1e6912162aa83151ead0aae04e80d50342015cb2296330aae15541558f6f097e3d7a155c0b300121b4c2078f5680ef11fc679405780ee0aacb228f1f1a9a02cc10f87770aae08342a587850aaa15643798f1d085210bc77f8d6d023e042c5798a8716022bfc57e848502ce1c2428a84df00ad0aae2ab82ab0a1a3c8a155d64509fa0aaa03bd6450556591478f8f2f0ce200242ce83f3037a202c43d87d31e3a3534059821f0aae08342a58555085e10a46b6811f1dfe00b40858afd00aa3b5c27084df090a01dc5808aff0a2a144c02b41bd8aae15642de85bb1c12515c77f4107aac2122a05dc039037a041c05d455d8fee24922a0c7ef11561392290c5570ab216f42dd8e0328ae3b32203c3f1013204c4203451d8aaa347a28dc5190a2e50da26cc5570ab2383ca2b8f0a897f144468d84ff1a2112de2ab85591c36515c78b43158a22347a04ed6451eb23c94059821f041a) (ReplayFast.packedGroup 6 0xcc59b84d389a6393a59bc59b00b6363c78788e495eb10bcb20805b0aaa15646ba8af500ae354c236846b08c25a446c18d7b1ada35cc329847f0a22340a57ad641085e35d402d8d73166e360cb48865315e92cde236846908be354c6bd8bd11ad92bd66b9821f041a156467b8d2308fe12946b68b0308c2047a48ccc29186e128c61c4823ac0a2f4a3c6c011011517b6ad788ab120d15de17d83091cd9148667b8d23094a2c0a130c59f006600fc20288690f7658cc2ec425183c2055a028c2611c1e148402b81a11b1a011c0288e1b05fa0c2c6fd82511c01014610d8785101637f419d82f100a114861308e0f061e386c181880b1bf913660e0969c84c3098402d840d09fa10c225bc55b0ca611fc683426189b2382402d8261096e3842130c26108d2385a130c4d91c12016c2ab860504c25904706969109ae382c3298d1484c3016c27e87770f0a1564379826119f211fc70544d980b613f420684d908ba10c226cc05b081a13f42908d8d09b2015a290c4610861136602d84fd081a10c40a28e11041a08542308d8d03d2070470584bf8ab62f4a25bc5591c1611fc2ad8cf484c3386c3698e0e837b1e3410f830f06120c0c17d81bd1c363b1c7558e9100c609a41948ea90b1224620dec2fb060606f42178e031d2e39cc13483290dde0d8a0dec2fb06060c2425f81bd1c063ac474b8e7304d21a0c25b41bd80b60bec18183090eee1e142d981bd1d2639a437d96a50d061a7ca098e9d0ea2135c7508ea70f121ddc2ab8e9b0cc6156c3298d30837b16cc17d805b0f121ddc2ab85592c821364235845d08d206f433184d71a2a33c468984a31d02382c34182610d4913662d9964100b60bec18487890eee136434186a50a42135c75d8f591e6a1d3c2ad86631eba194c69145218aae344c1308e110ab6382a130c21500c609a419482e904c20a04a1544b78f12087c03184b689b305142ab820d042a3a2474184d709b239ec23081e91b2a07045ed855b1d0113662ab85550ab2144467e847f1d0112fe17d830306121e2410f8e9f1c1e3afc743826900c61a0c25bc32904c20ba41bd9360837b16846d78f1f1e6a12fc7ae412d9dae038e43d881480b7016c6978033037a038c25b84d3025a0c3c57a44d3806216849d384b591ca205c461412d8aae156409640e381c606f62ab85591c8e515c6fb40e381c6016c0d0805718ba06f420785570ab215dc3c487770cca09bc70b8655187106f640585ed1941038e1818ca11016016c69783031942134c6a683f30b4200cc2ab85550ab213640bf82fb01c60c2434181bd28ae37dc137966516722ccc59d8b3718ba13fc25a85d911ba234c2ef843f104506f60de805b1a5e00c42d08e051c8e148419496650b0e0ba462e892d06d20dec77f8e2911864ffca0a44d389a6590425b44d38aae15541fd84d305fa038a411c92d1c1117b6023830105e217b2128c1df0ae906f62ab85591aa1016e4118f05104606f47598e0504a2016c18481a080b70bd418080e300b632820dec8231c8e19743bb87890cd6381412881bd0b0e15545b5805703423174b2280d5125a35347868eff0a22311412d82692682328417880e296d7208c7028063037a16243c6821f05f60c0c0718ca1065209a448cc2e906f60afa411c5590aae515c2158e03104606842cf803d080a21a43dd8e0b0066182c6fb48238ab2155ca2b8e0b0856380c12881bd0b0e051402b840f18ba385c496803f0ca6208c70442518eee1e1425b8919085a136437986d304a22e0248cc4b7061e38140de858903420bf418280e319420ca45b541bd9232038c68f8ca12d7e38140de830100ae068475993bf18b9246648c82f119412466b5f8e0504d252d417d80330f12087c2d08e4726c23c1457a96b50c163c5477f88e10f6e4eb2019c5b70b7a16ec0198d2f2d7e246402b81a118ba351c07182f51ade3aca6a3c5b70b7a16ec0198d2f2d7e246468f8d4b1941347eb5f8d68923316f42dd80331a5e16dc70281bd85f60c0c0718d57194100ce2dd85bd037a038c17d85b70b7a16ec0198e0527f6006c0de80e300ae068462e82f51a3d00ce01984fd00e2155c2ac8577a8ae10e20dec03309fa16ec2de87770f0a06f465086fb03061b6c5c041bd806613f42dd85bd0eee1e146a4817f037a12dc37986d3170106f66a48683061216f42dd96a51a9a3524095803302fe00bc2bb85b70aae1564290945727f6351c0de8e01009e006c3e68c5d0f6a0bb4049837b1be914863c4821f1c0a3acc19482eb05d2006c1bd936104cd06f62de85bb2d4a3534095803302fe00bc2bb85b70aae1564a2b93fb1a8e3804027801b0f9a1f543da82ed10e20dec48c8df50a42027c23081bc9a9316ec2de8057034231740bec137117100ce2dd85bd006612dc0be80570342317402382fd061617b6071813702a6077c68f8eb282fb16ec2de8033061e12da071c5570ab2353a019c5bb0b7a136440585bb0b7a086c2ab87850ab2328418284b7006606841788d4b28ae0cec028d3411bf500ce2dd85bd194205f42dd85bd060a12dc26c85ed0a4200cc6a4856f0aee15542ac9641287a3534365812b080a2df45b78b7b10ce21c443480e30fda1f543dd815100f617740cc853500a21e849c645ed8b7616f421485ed19420c0c6a5c5bb0b7a015c0d08c5d05e20c0473b93bf1d65))) (q (ReplayFast.packedGroup 6 0x2cf46118347180d4d2611794dea67b4ed419e5149846238d2880cb3d189a140c62050b18a861d527ddc1b5071d3e3603782629efb1bbc1b34f1f80d63c7a7bcc25306c120fe41f8844903320642eb4f198f3e08bc78c4cd999b212946754f7182ce05946584f6b9a523d9e5bf85051a453d8e34993c70ad93d7e3498d2a9ebb0df41764f5b976e3d5e11885050d6205943ce856d11921f363f9884712121f327a6d30f0caa4c423e6cda703120bfc36f40798f9a01e27a4c65525b93cee67e81571e6b3cec79a4f47a60619549824f3b8cba19648894f35a20a19548814f2b8d620594a1b4f2980c6018419e4f238f3a08c4282856c90f71a842da481f903e21ec9e44f1f865a0992777c2371ddd3c763828dae9e3356e4af383d69e2b21cc20d4f01845e3c02788c14b1e1f51842b64f0b83123c1e0fc81c69e0b052c73a4f018a0a3bba77fd45527aa2192777c7a52a0e219276dd42d00f13b5e11e93dc9d871c2ca2e4ec1844a5302370c7dd1e25030e1ad86a0817f1ac437040038186000c05f4ebba89e15b2754c0ed05753a9e1a7834d171d3a9615a864a880f02542034ea18472079a74fc5731bfd3a662de85d711ba238c9ac886f26ea1012746c6cb0d41364e2de85d68017002c060486980a6219c438886926b21f543dd8d92893b4fcc24e480d87e22032740c5032cb939eeaef95529cef190caeb4e758462547a179c3a105e5397e11894589cbb0b24a7f4e5b8b264e3a6e1c6c11b85393e01b8f308cdf168c3374d5b8b36356a725c02d1e31391e2cd96189c87166c9d34e358a6656ca714c4a52af920b6319882c916b01ac45a4e1b894e507a70bc22b2b8938563d194c48ff70e6c3fd4e11abde4d22697c13f1a5d25a61158968967308d459c44d98a6a1362707c037048d383601c84049b1f166c6c74e0b8b4a4e1a704c59b275938161e196289c0714d4add4e01846a533a12cc17104b137f601888c29bf700fc73a4df78d8257726fac39d2b9937b61d794f488a715142294de9845653f26f3c543295521963d2886480a3014470a4de1840a08440914dd98b7616f48a44a0f9bb237845078395135137861cb83a3130d37664fc8a25073a262a6e5c59f1209372604993629b8b16ec20d4dc38b2a164c9a68029084613e26ddc2392a7d36e622880f3093536de36495709b5f14e4a354dad8476571a6d3c6b10649368e1d682812b69363605280a126c136262b5888f0919360e23681209aff06ac2954d7588b611c26b6c7151ad935ce107820703d135b60d584c30a8a14aa6b4c5f908b501a6034822084b3096419d4d5781be12942444d5181ce18dc2474d4f9a9e35440858111205935467c6810f1f75353e8f68ff30212419a6a6c30905ea42da6a5cd4b05f60c3c9254d4ba20e0bf485a4d499a920bf417d90f69a9342c4187923a9a8f351c92c830f2171351e17e82fb222934be10a82131a3f544c1764d078ab203bc1104d03845e06224b5c24107ee173c38749698a6a15a245ec96912d6165a0dec4ff0379229645e88a499fb2f040a58b6498bb0b5c1884c45a2020c3c9864bd1876a501a5b5c6410b2d2ce616480dd09524d44a014b3781be129c318848c95eb1e9c37946d181de08f4a4c46638c625a3226cc199096d12fe11581ca896f08ac0e641bd8f3a56ba0bdc8d110c64f4203bc05b041a085403b84d92c8212dc0bd8db31eae015c0a281bd03d2015c7b181c10f121ddc2ac8bd117a62f24791845f1e76198c2518bd4837b1e243bb855908ba11a47918f6b0cc606f479d417b89b2590402d87890eee156425f817b1eb211742348f1f1eba198c79a81bd88fe194c67b417b897e016c25b84d9037a051402b8db508ba369c0bd8dac837b016c26c84d70aae15640de846919e2344cb488d1509463d3432a8e4e837b068426c84bf07fa06f42ab8d7b02fe2de225fc05b096e12fc26b85310aae083410a86d1179e07a40a280571a26156c6d646d189ae155c59b85351a2512fe29884b72c82083410a8daf00ae07040a281e9097e3cd225bc4d92c82016c2358af508c21e243bb85570ab211b433184b71e823d647928f730ca611fc26b8cfe896f1e243bb86630ab22ce43688b6b1e3e12dc79a4b6b8aae135c2888d150ca63c7259ccb370f121ddc33185551eba3cd4329855b1a712cde2ab855509ae344257ac4d908d61184b20807700b615542ac8f231ec63d5c288846d2d223dac79d865308fe340a496c04302b1136603b805b081a10c2207c2fb1d0d098629994f280ef098403b84d91dea103c03b826109b23bd42d783091d621d3c18182fb1d2e39cc37785138d061a7a26cc26100ee3b6c130807700b6136402b8d9f1e620014769892d0bbe59ea26cc05b09a700ec798407780b61e243bb855915ea015459b802f00ee18142cd866309a6363c32988e319ee348c3e984a500f1134e01984d280ef2cdc57a842f2c8201dc7a683031d361bbc184960d1d7101de0a2805b043e083410a8077023e2ce423f851308ba07a422f8dbb09b23dca289c7890eee369c0858b01094619ac2894b398066156476b8cf515e621cc25488dd0b42175a03bc5550ab211ac230846d1ee63cac3688076966f016c57a80552c8215542ac8057081e5a4459b8f4d1b7600c423584611ee63cac368847f1dae3404681887d09521f5403c4b3795ea) (q (ReplayFast.packedGroup 6 0x2c3c69c82c919115b1e3be87832d8d031e06396f2aed70b5caad5769806e4052bb3c0892e5d5d963168b90903b017440e5763adda343aa9cc5392a715a260a587052d115d863c58789027654fa887d10f05f6494abafcbe31a865c5c65a575d850e02c2badc7a307ad5d6619c826906795cee055973aa637196498d5757807e00ec87557558f060ce4b8f826caea71e7c1eb575185ea492aba7d21f05fa4aeaba6c15702854ae60a5944ea56f171c2134ffda572195495b4ff9a6b23a527fbcff70cba19547fc4ff79fee19647fe574b8d060baaba4c0ef09355c9eb938cbf07322f12ba3cd41171e2f94b7a8d44ae8b0bf485d5629832e58a2ba1c38b2e7557762dd8e4286932d741a48b689c27577470957418b4e57927a3cf470cba196498a573f8d5e1ac46584b23846e08ac1188b22ae7b4b9417e922cae7717ec146572b8afa5caa5ebcbd717015ce63498b82ae6f096472d56d5adba5b525dfc393073e0e845df5735844a5cce0a5955aa29716f48a54bc396ce08945e1573184860a6ab97c0d3024107461cf96ff2a5a0742b96c38b05195cae2bf864aae5308a41cf96ff2a5a071ab93c39f07262ef2b92d725058e0e7c1d08bb2ae4b0e7c1d08be6ae3f1e2c3be87890eea5c7a050c0a301420882b91c00f002203ea1bec13f06fa0b9ab90c2d72ac95c7e2e68266ae3b13fc5bc571b82ea552c19e571984220e3ab79c2072de5327e64f8734ae2f052c11287930d26596a761c54d1d8625a2b7bc7030a6e0664b7b56c98d261e74b64570f95322a5c38286b12e1d5c5629a819927195c4e28296f4ae23059435882310d263d5c088951eae1f1f3446c56298a7258a470b570d918e07e49f081c8ae17052c5da56cf953e08940b2814b03122b7c3f782d72d9d5c262178470ae0f1df43ba875708de1d62b82c3291a951f360b286b10f99563e1218241048a563ab81c89110c15c0609b9608adff08a41cf83d6adfb130c34756fb846a12942b6568982ca317416b968910795be62c4858f0c955bde0e588019002509ab2dc1650d62596a0b8c339066e05c413156f58f2e052c29c944eaaa7059caa956f3842e048ab78c39902055bbe10283e8addb1e4c11596e4a8bf517c2b456eb883a13cab74c44d0a4d02fe282823102ca1e6c7ab814b0cba02fc0c456e78482091419b56e5874a5b92a27c2250ad2232446387f327c2513c0c456e58a721a4cb64d6c90ad1556e6fa839d032e556a5b5c64516d55b7e0ba96df1cf95b8e1a68724adc3433c32a90cc8e4b08bc39256df8d1a0cf2788c16504620d0c788472582960e7c39256dd87f60fdc279554b848a0fec34685968c2b0d54aa582530c295b6e3ba87832db3142c37d56d78486090475456d5a69a13e2b69c6810d455b4607d8220ad971a4c3ce96caad9f210c6d356cd8d2630f2b65c5652d932324463890912061b7c3b49426ab8f13e4ae384f2ad8f14bc10784faad8b1c0c0cc87331002072ab61c16726915af63828374aa7354e439a560d9212240cb064f0186a63c02b06c6932c195ade0a58b9cad67211c19256a782ce1e5ca75569d83561514296565bacb61b7ab4acc5705ae3182a1cc14b28715a4e282879d0ad95a26421884d06420a941ba5461a8c2159a990c14b06a214143ce93211e1d187e30f8666ad0705d419e566582960e946f485391192231c3f993e1030e597e0fc84bea8730e94a1c54698f3a1a4c29c8de9074a51a2b2ec14b17a95396a7295acac9f01c4137564d846215b446393e102963c3c73a81f90212071aa28d4510ad558d60b28c0382ce300ab19c25304d958c61ab86f4ac5b08c41168ab8ac534f8c2b4561d9a96586632e8d46ac1b1cc43b486deac0b240cb0e490d80ca126a3fac1650f3656b4ad8865d017f1fd448680be9fa30bf47e84bd782962f5aaf3d34f022d57761a983471971575e16a9430aba34edc0c655cd8a720e8c77f55c782de1342ae2c16529d54c860fc9320ab77083c19e47cf82ca369a3dcc7cf0f7150be2968527035e50baa40c7a529022192adcc6af09c921261188848ab6f1e842b655b582ca0622424d5b90a0a2122ad9c5011a2955f602a8edb9db659faab8c38304415586018965eaab310743255553aab20622aa7c79926911c26117814b073e1c240c55541a6960ce4a9fc13f04414e2e9c5818c9077128cad6481b854a4de440d883aa78b00c46fe80552789547e282879d2a1f06349c586deaa0f05d419d4d619ac2203aa7fd4f50c2518363068812a9fb179c30794f591ce23c49b6881726d2091a9bcc5c526f1442e88582fb249d3d7609f8f5c906b20d44088246a9bf08a4a67c3a31221531601b94992c85530611c8122a95700dc00194999c0e091a7d6cfad05f63f4aa35d25705f6444a7d5c14b03093dde7bb8faf05f63f520c7c18f1f554e869d08448839f073c0f981d0a8b300ec12354558fe605940c2418f85f63f420c5c18f03ea062aa27c1f90395410617e9040a87314e46f493e303a150ae349814b21c950863cb87faa83f515c9f982baa7ff14bc2a453f7815e11d29e3c34317f94eb63cf934895b32b641a8834514fd2b6656c8343151d4e9e59e835118994e7e9cf8351068a2d729cfccb906862e3a9cacabb15664e3e2518ab8a6cb2da41a88cec968f0d445a35363a6864a1c32a9284a6af2cf41a98c22a6a3) (ReplayFast.packedGroup 6 0x1dd45678c852b2a0ed41f283e9067e0d54bbf8223040a2c0417cc9d905f11d661648c7a85f31d645f18cb50296059417c81890eca1fbcb788843199e575c3e747598f360b245d68c5705f305940a5877d0eea596c0c486910fde1d6442185310f9e0be47605595aece07fc63654e5a89650143255485845e089454d4c85aece07fcbbf948527a6275ebb381ff159e275c4eccc8518f5275e0ff80d7019a5d9c567835113ae2f8c6a19717196a0d54bcd49d78eea1e0c16489d72f0a27645d683552696052c1f2973706720a541d380972dc15216bb381ff159e4f4c53e81572eee59647af86a1220d324e56882c519254f4ebb381ff16013cee0a5976a9e174a143699288962b4a0498386d526052b3ebbe8b148e4b42fc17d920e8dc708dc2b641ffa97e07fa12ccacf15e107fe12c80b32ece1dd43c187251b5a1b8c1f293dd07220a541d383b50446081c13a8f07067201c49da8f0b10020d440ff84a92f3534fe1a885050f3a052ca4296e52ec6513c69f85312dd107fe282879d0ada56ac46581ff2bcd3c2eb2b962926c62b5e3ce8aa52dca2c6a371c725067e0d543718ad71e1612a45bf4f0b8e4a1b8c19f835515ae096479d8f0b1ecd3cee3ba82351b5a1e742b688c912123c2c5948b5d2dca1ac45c886df076a1a44b834f0b85922d2256bc7751b5a09643be8ad7022212a42528bd5197f141411a879d0296062c3f988c912d215a42988cbf1a7b0ed4ba34cbf846a1e7428296e502961534bb18cbb1a7e0594a5096f119a52b5e7ab8ac3059232aa561cf5718a91b8e392976704b22a1c1aa833f0eea36b43ce850504622ba41e18ac30dc65dc45528ad7076a5c1c0a586912cb51b8e11885050eea36b43ce877d0c5e19742518c6b076a18b4b8388270d2214c43714c6b846214143ce854d15b62a7454b8aa90d621f34b8788c911b215a4381853129422a8256dc2310a0a1e74b7280bf15b52b0e118850506aa0cfc3ba8dad0f3a02cc3be96931192231c3f993e11eae2a5cb7293211e162b6c29883912e8d1c9612c976714fa1c9406c8ac2975f0e6c65f4ac386a208c4282879d01662ebc5d38c6b27a51c9606c8724952b18a42cb47259a7a5d9c53e823104b214143ce80b315062b0c3928a9b15da5b945788a950c5a4d0a783c27504da018cb8f4d3d81b234f2397c9030e5d34f619f82592ece29f4282879d016634f47838baf174e31ae63584a919c131ae11885050f3a1df43ba964d29ca4c825d7c2cb058a31ac5d74bc5978a0b2cbc34f07aece02cc12c8d3d067e29f411885050f3a2b0c3928aed0c5a3cea392c2c72f062a94430814b0e4a0e7c3ff8f06952b08c4282879d0efa1dd4b4988c9118e23443f993e110c65e0c54a8a9b26423c2ca72c53107225186316875a9a7b0cfc53e82310a0a1e7469e93d305960b145d796e519254f4e3ce8ba72dca2b4269ec33f14fa08c4282879d15865a2454d96e515e121263ce94e510910966bb38259297e59d212cc0d9297e5e74bcf823101661dd43c18bd7067e0d0c1f293dd2f2a0e9c1da820704b25e64baa4bd784621534bb3877d0eea5c341da83e507d20d5410293d328c22be408881050952379c6488be5197234f45eb83c302ca0664aca54619e2251845f253d38eea0ed41f482070f0613f42808c872896501432596f92e5617c435193d2990f3dac1648c86a8c3052c1da94610a625d1e3168826ae1b08c4bcb8d4517ca0e947b59746a8c308c42b3970d28c15e7ebb38b04af3b5d9ca5f8acc90031e745a28b2916c62e440cb85390e0a200470b4b45859212a45908b450ff62d4abcdc1572cba3d7c35090d0af330b54bcb8cd11a8a2f94bb79732af2f0b242548bb128723252bcad39f2f270b2462d56298f3a0d4453c8a912c522a02b2bc4fd27322c32676c35114f931c6638965719c131c61658cec98a703340144a95adfe0b1c54a4aef82821342541cc5315de0d445414c53869a0d3c5474bc598a632725d3cbc505922e9a568ccef059231c2560cad115822b5a629c2c918a55e461da8826af1f0c24874578d87420e7c554575faf0a0b24baf5785af0a2eb2788c2c9191a2ec47888c5aaf171e7c3cd8aecaf1325341638940af0f0b1462c4ac1858e2b02b67d6cf15a53c2e112814b1e155e1662b9717191d5df664682c91a815dee58b8a8b15aa5c5c55153d38efa1dd49e94f118f423c42b44cacf058e57345524acf959e0b1c58d54358d265a22673cacb19ce322a676c2c518f9339eb2c8acbaece33aa561cac315962a543d18c6b82961c940fc9728961b2c24586977f09fe2a22574cacb152a02fc5604ac798d62ba45634c6d98da33b2645cc7d058a3382635cc6b05920b146734c8585923d9a636cc8b059631b2635cc6b05963212676d77d162533ae5628ae7058e2c0a574cae9058e2c2a645cceb058a322a566d77b159a33b41628c90959b2b34a1a577baef62c62bc0cb5d05922d0ab3acb8f16a20b24547562bac5601ea53ed7812cea2a0c1638a7caf072bb4b7f8aa498db0b24636578196d22a341628b4eaeff2d345c582c915155df656482c715d55dee5668aeeaef3320c6468501190d320e282850319055ddeb2e82cb19f95dd69ee820706755d0696b974126095dce87f830f260d5dc65528b1b2e2e2b5abb7cd411a8a14e45f2576d962a2c7429c8aa69913))))) (q (q (q (ReplayFast.packedGroup 6 0x4e625ded06723062ef49814b6f894633e42828b6e9ecf10746db4ea59d4a348a7b1ccdf178214d466e4f5b831a3c66a3c83d29e23018c6454f0780ba589a75dd40b191530460cc819718213a96ad98b7e9a7f05940b38cae9a2f1e84a3b865e98cb31946104ce7967a2cc41638b2a97fb2ff45f482c7180d334659a8c3b0a0a30da65fce7d0a1917262e48ea491fb524c47e8bae993f027ca824c9597e230741638c389927168498f4c8f8b42169c2d692ec991717241314c898b5616b48e94c87ad82389a635c6531f81319e43f844698cb311c1638bf498c312449ef4be7949a290427f8a3895df1a345774b2380763e7258ecb1d16452f5e3d1947d29292f0e95292b3257e4b04727905296472c8c5e14bc7846e08bc4b744bf833214d425f4bc5a05a47f48b48bbd8b4253125d9c7a307b52ec671b91ca975f1e8c32f4bad996a0d1c5c54bab8f4251ea5d3c2370f4a15b49ea948896a7345c2808b80968b113424d4b2991fa524a593cadb0a1906fe0df971d16f92c861fb83f508652c76591822f04522c9a588c0d308e92c3614081a9075a0e32578d58103092ba614083af05312b8e174932c95c304e4347481d8b8a207256ec5af0a252b6e2e3955895af1e747b14ad58d2606f63ce84ff1d7606f2568ca972e4a0e945d34ac99592369a565c78b0f1217ec146973b0152088242ac3bf0d620d1416b892510962154561cda7155307e41bb4aa785360dec1504a9799260b2c56840bfa97e02fa540d04702123f6253fc243052d24861d28af091b34ed473e484f80ba093a3fdd63b053514560b3938b2b5d02fe3ba80bf1b5a14543fd8c8a90030e845d747fb8eea36b4b2c45eb87721df43ba854728c1145605f97670eea36b467540bfaece1df43ba8783017e339c1aa83e527ba0e441d383b504460814103833905aa4ed428a85eb2cea5dfc3ce8801168a043c5948b630ff62e422f5c5eb109e23641648be7177a2f8c34987050a0a55bc29885330a562f8246ccbad17660d4428296c90a6214cc2958baa909f560c5f245eb909e17ac0a588d9199e350caad96f70a6214ac64448d986a21e74282964d021e129469f45eb85920d440a588d9191e318434985eb1be923661a8879b0a0a12a4b26484faefa052c4278cd115863512427c2c90f4212a463287fb19291456b2b85152cea29e45408a912efe1a4c38285392add145646c8515109e2c6c4228b1291b32a9c5548aa306a25b2429885330a562a82427c5150f360d440a5884f0a6214ac46c8b172dee2c3a46cd6f50a6a2c42427d44f162e556c570451595c62c74bb6973285f31e4c28293d883ff0be454d839d15b902febb3862f03fe0e4428a83a7076a29fc54b80bf2f020f043588345109e2ca45b18b9105ae1c143c98920909f1e6c5a2977e817f02fc65582c918a921161a89712817f18bc1e0834b0d6202fc5658be7177a1e4c16b87050f9e2114423884f11b207f41bb4acb999220fe0a5816506962b2a05fc2c917520b241a58ad5017e052c349834b18c25a5462e883f0f9d2b560b2834b18ce052c565c2d7032e5bc43e7876b15933e2c4224a97acea2a5cbc98cb8952f08b454b82c917ca33446a2814b05ae2b0ebb7955a952f05941a18c651762325416b814b1bea5bc4428876d2d6529fe3178ad9160a2a5c5468a7f14f22a04548879b07821ac416b8705124337d4428884f108e24841008da6952f2b4c5828ad9152e141458b8ae1154650d45644a97960a2b64b67451583fe0e44bb38acd14fa2b045658ac3075e14542828c6c8a2b08b40b2834b152e2e9c0a581890fde210c3e782d70a292b0e56583612ece29f45668ac106965964bcd4a99993e069a54bc16506964eb478c807104922a62424d44b0b2d07fe0ff97670eea0a84783833f15b60fa41118207178a212454b977f15aa0b247b58ac295ab17c43c18ad509fa53946414ad58c5a5e12561c62d2ebd2a5e42481ff05423c1c19f8adb0eea0fa41118207178a1df43ce8a97095218b45618b2917223d9cb724ac3894a12a40888cbf17ce5c445db4a978eea0fa411181ff052e09dc1508605152e2b0c59494692ec92b0e30282c9164251a43168b52952f1e74783833f0c5e1414b4988c527ce2b0c16480dd1eb60ac40a582492c9e39d2424c1ff05423c1c19f8adb0eea0fa41118207178a08142f8976710925dfc5868ad502ca2a8c0a5977b03121fbc42187cf05aa0b5ca188ae0909307fc1508f07067e2b6c3ba83e90446081c5e285f12ece18bc424862d161a2b5c2518a8715d20f0c635484983fe0a84783833f15b61dd41f48223040e2f142f8862d2ece1e74783833f161a2b5c4248a792dca2a42424c849152d2f162f897670f0659d4582977d17ae2f1427e85011e222f1c6434bc5821e04243168bc49e235df427e8501280a321a5e2d77d1e222f94b328d44961b1e0c27e8b0d178a2f1ea25864a95b70d847834a9795b62a5a5e2c4fd280a2c32560cbc515812b3e1cc839b178d1fb63f688e495330d8413949d9adde0e320e8c14b03a1275e28195ae85f30e5c1d18a9883ff52fc06c89d903fe02ccbb38775159e56549e9811313ae0ed41f283e9067e0d54bbf820505f156aeb2e8b7e9d834454b1190f093af4f4caca81ff2ece275cbbf4c858cba196498f49d981b2276262bc309220d27660ff80b32ece) (ReplayFast.packedGroup 6 0x10943ba84430d221db42a781f704021d942a8854d1a5a10746e9849f09fa2e2407786df2a1e2c3c779890f02221a7443183db0f5633a23b5c89b084a1dd4221854f0a9a34ec375967489df13bc44d842508861a043ba8773083a1162277c4430d0210943ba8771089a126476e882088b339c424f4425888636f4212868108b2107475744598a9e15342268d1a884b36f42a6971308b2109452084ef16d611346ce44ef8a9a110ca7897130b5e4e24691844d088616bc2d985310d221dac0fe81f70a9a15142a1847517a6349c05983a5283110966de8443084a16cca9944259b7a5c4c22c854b0a9a2904212445987f60fe41fb8cb2884b2dac2128ee10e32165c22c8821043a13bc3c754f18a9e153468d8dbd29b3113420e8e62a8335574a0c54c187761134720546f836a1c741c541d1869a074277bc6bd0a165012779c6910b6610c421a84fd00e22e241a8950e89df1dec2778edc91330fe42d788989ba71dd43b99668884b16242c684251dc1110e45885510a9a3bcc22188b11ba615442a68ef6888722c4b898dd3088615442a683fb28de52a645885510a9a3bcaa37cd13098629047704ef79da2344a779c41d1a253b960d780289dc32dac24c849f08b2085cb7285969dbb0844249852e9da313d427982170f06127a765d4f107ad3abe24c849b0f0639c610b84fa9cc7126424d877d2aa139060da94d89c4b150c2934dd3ae36110c6de85530a9e153467a8a411a36291420e8d9d2d8e130c5b54dbd8aa215346894d9d89322084273842504221c642974cb3ad8e126238cc7150e32165a458c5530a9a33d2457c0ef093d228e1a593a3196518d60088634913f1ea4334489b8a9e154468848998bea165a43fc039088a21fc202444b8aa6153c04f85ef0895225606294c08fef3cb4731853a8b33225c44044bb8f5a1af437944ad90e61fda221c40909761664256844308c63b42221c4431dd912b625d85990aa6153477984ad1132225445784aa91334ddc79684651da112b62cc8dbd1b3a12b41878dd2895b1604a3780370aa61534256889f0fbe590c1858e2505fa3abc73881371ded12ee2cc84bb1dd9141e2f394a8897716646de85530aa2153425d8ee10da6141c45888991c8112ee2a9854f0aa2153444d8edd0ce212ec45188971c8312ac32e8e4091373b94b9585810aa6154444d8ef91d96139cb9284ca9137226c77984671b3a153c2a68879117e14f40e095fd1ba55cae76884439c82154c2a7854d0cba12ac44a889d26ee238c22185730c1557f62c095fd1d9616ec77c887311ba182c720489b8aa6153432984ab113622fc29d5725889a33c2222c5530a9e11122ccc5992bc9586e2a785510ce212ea08ec11d1a0d51be0878e40914b153c2a886710a76229425d453b8a9e153429d4f7f814e00a27bdc0a5005122be32c8e408a13153c2a886710a12100a29dc7270a751426a3784ba897b15442a6817f0a1212f445088ae9e5b154c2a785e508853be62a985512c35111604a8444897b153c2a8812b0979398e9bb88ba9b7b3dec71b8ef92e363cb46de88950aa61534255865d1cc536f62a9854f26ee110c22285e5012a3dfc2368dbcae3b04e4014571b8aa61534b89844d19e921261fa840910915c5e43995feae27153c2a68d1a882f015420b570f9132204a04dd36d013609fc0cd87b4ae1b1eac1f244498bca1122b83c53907463802b7bc7a10ad5520611b9480addf1a6434d8b6aa9af0f2435f878e905f185ca6b476f8f4212a42a6883127ce20bc46688f50ede500c391865ea64f4c9c13356e9861e0bf485756e58d8a13e2b70d51305d15b7e5298693149d5b3e34486850f1d5b362b08813106e0b3ab60c63f0f6218943344835906a0b3ab4ac89910d519f633f867d0f1d51c60739470ad271aec35c8596952b186c54a56898c62129c32f548d84665232b3ac6bd2cd31074a028217093d5236a46811aacb70b2c5d955b982ce140cadc470f8f5e3b5a386c7110e1a1dec2858af50d36571c210870eacaf1e84b2b47558f4e1d52b2cc41d2b4d595e11a84a90ad9593e34c8af497ef1af427c407f899214ba03ec07f000201f2384c34d0e112aae5558bf715760b146114ceb98e233aab26c5f508b52fb6b668c3a95572fb416582c715552fb65f682c9156158a6aef802901ea018c1604c25984a2af41658c4cac4f116c23b42c384820b0aaf3c23311f9575e1cd83a1197956ce11983d89c0f381c6f955afa91a0462acdc2d70649565625394cc95930ecca0041f587421e64b3495a883e707d40f98ac89553217442c8847109a2aa4192533d82ea36dc9cc8f8d2679560e06c81eeab0302cc14e5559a38246e2a83c367066d01de03b8008a9871e8ca6183d4aa0b1eb43354edb80aa19542cd8eda83ff54143d182cb157e2abc0ff8734aa0b309ca428c0b0f2a1cd2a72cb9317420b1c5cc54dba90a0e5c5cb548f8382071484c54859732309c1ce8c0aa8fb0ad47884cef8f421e5c677547b9a72350c29b8be2a8ef310c6258537173d51a65fc82c71849513e0178404916b04ec45a45c98bf61722a25c22d29091f3e1a587cea86b1b24b6f540b8c6e536a9efc5a71c1d4f6636495069f1b173c7c64df782de37da229c71908a54f4e1d8959aa75b1924a47451b8a9e146a083c553020d4e2e3ce856896a72d4c6924f8bae36)) (q (ReplayFast.packedGroup 6 0x92c1488e2f05b61d3c01f83c7078a0eec0dc8e072739092e12587811d090fb634086a485b739bc7b6424b878e0f246ae8f6d061e55cc6f14213878e0f247378f6d042637e4742421384960ff46e882131c5e00fc2d283c7078a0bd475e81df07761c8428382468497084c71785e70b4a0fb410c8db10072024c16d81b91be6092c3eb42db842638bc6d882f51d7a024c01c85e70b4a0fb410c8c8704974db475a8dc905b60b64469824b0f69321e1e383c511ce361439083ba8427084c3c0c2f51d79084e1e583c72c7639bc7b6860507fa0a3c1098c870ea211e2109ce6f1eda0f2c1e3963b051e36c43c085a50072082c10981e90ea23d9435086cb048e58047294c87878e0f141dd47819e4239bc7b68781042638ac2968f612be63d542888c869cdf0f1c1e4830f05fa378cab98e849caf218444884a70c62037ca7380df094e218442f87e711ee0464b4480b30c0a11da71fc2d7241d38ce03b867c896f155ca8c41a78a72069c0cb885302461ffc05984b686eb0b5c46488c5108e21341bb837503f209dc1908249057938c616584a711f9110e11d84429ba705d436493a3067a094c1b34db5a702056248fce13171d226e021971c900f0f040b2880683ff07fc48f88632eb6309c5588c0b2b1a30821b9c0df2b290a761b9829d16f91dbe3b48376853b1dbc5928db5150e089c25487a11c62226c6e996f7016654045a494f916c21dbc5928db5150e12a4a108b83073238c430f8b810f5e0f9414e835705ae2d5a718c76f164a0ed41d38b8328422d826e9cdb5150e12a43b78b25044e226cb7b8b39118e2d249f094f916c2065c1cc84b69137187c5c087af0ede2c9429c8b830a6214d45bd871128c1187e59a8e3106aa2d5c30f8391076a0e9c6e98b828c3f1b2c6da8a870ede2c945be889b16c253e45a48e33074a2e0c3d5871307d20814a18862d0eae5e44acb8531054202cc59c861f16fd38ce44d8b6129f22d245be8db5150e52fc5bf84a9059246e244dce3106aa2d5c3b78b250732226c16b8b83053a0dcea5f8b7e853b1dbc5928b7d1b6a2a1c316829d0a6214d4413871116f50a760cb9403290e2314059884d053a09dc1b94e319c462e0c3658db5150e1dbc59286a12e720e9444d8b6129f20e9c5a483e523861ec41648b7e9c470ed4b86489b8ede2c941cc8b7d0d9636d454386930e0a508444d84a9297e3daa6e9c16916c136d6bb38b348edf1dbc5c08da98f5e36b24b2c57d0b121a923b7c23b076650245c183c512ca259c3b78a872802033c3bb83e3166a0d545ab8da716c206a499a933703ce04dca2093da8edf50245c1876f29f22d8459a861516ae369e1cd81688edf2df46d6877104760ecc1f1951116fe1b2ca048b8316920f0c31982c9166a0d54350869316ae470c358839b0ede2d84a98940c872b313c6138ba5058e0e545fd8281183136761ab86bf0df5366e16486330f42595c25494749af72bbc73e4d618f063c4419d4d3b88e6593423d4cb3add248d417d90f098cf16b42d0926a98c719649d54c599a32140c5c147ed88fe1fb25c4c0eb02450b0e12182c295874e649a349279b6e3e349ec490f879205b4a9f88b18d7e0ce2332c1a503cd17a64938e6f1c7e243c45885e91de20f1c3c5877907920f2c77586650caa318c16b8c589553042405e490f9c7e243c6cd83cb078e58ec76785e91de2179448a86551dd524562d38e3327bd1b8601b86e11029243e1478da91d5917a66d48ead1dd60a546cd80370ac220543ee862d1b3659b41e383c50bd20eea458c219054a388a451d3811259221e11782331515070ea4790050386409a41ec0b308f51b7604987b48827042476d41299e82002471b8ee708263c342158d7b1bfa204c3db812908c23c9470486dc882704a471b8ee708c23c947a0847f107a156467b8f41110e104c7b948879c6e3b9c2368128907b38dc773812908da5a42327c7b7275104a66da883d1dce04a4792845f1ee64f7c40987b72d6a38c42f385a70c1e3d04209c6591cad04a609485a1001104a66da8095082635ec41e8ee7006e091c02b864f102a10ac78683ef00ae04a43e2805d00ed20f66da80370b5a578a209cdb5006e395c084883d1e4a025405e84132d0920f6b5a8e31298a16b42d38ee708be3dca270c2a509c1104e2ab855900a6015420947ed98ce362a36ec46d1ee5193e1878f74825304ac0948e892d4a3d622dcc799069e244442e960d10b513860498201840215c42b7888704f908061238201101e15cc9b6827c864716846fe950b1d1d08066b0824683fb2cf40a58ba082d30d1416b86b10e0a1e4c34988a3107a241c48a8c5d0dba1cc42cd816910a20ddc0fe88550c9e16e40f9c03b09c105a634987050f260b5c1a288a3122a1cc430287330d62241c36e859b107a317401d8aa903e6244442383230f9e369c2de820102d22154317864f0fda337c4588b8a8fdb14e40a887ed0bad22c63d8866483e70d1416b81f29147210c4268ac2913714e4115956e8edb595c9ea965a8ed7081c9ee47658d7a13ca3a2cf8505fa3e4234ec1b31dc913be0208f7e83ef07dc458444387665442212d55d0e6507de0fb84251ba636f20fbc1f7084a110c375955f0e8a1a8222cc23d07c507de212876b03ee153c2a685511a5a0cfc3ba8773083a11645c48aef114507de3b586cb09de) (q (ReplayFast.packedGroup 6 0x8422a80a70142028c23885490a5e13c4b39445588f611d422a8548975b09b42e794e30112021c21686f904fa10ac03283f7005235d42cb96932c9e1a0c37d97371a8a1dd4b0f8bad01f24d84a52854908f60a3c9944d7587ee019404394e3005210b437c826d049201dc13e8089047e199c21585810d36351420e8bad1aea1244249844d121e1524b0f847b26c20a3c14082e9265135d69bf8f612e8135161fb94570d7a4d3427b84c50a9235d25d6d41b07ee10745d6847126fe1524b0f81af269614bc26788b0975b1be41248077047e199c2488493089a243c2a4961f08f64d84a63828f1eea1524b9395e5253a4a6c92e855b175a338213ec42d00ca0fdc737808729c609b42e793fb04fa56f43d7820907ca367437d961f0f061af435c849d26c2515c05780290476081c1028157074e0ba40a1844d099509f613e842d0856388c7bd8f7f1c6e35127fec3b32845351633392d724ce4b6c64786db16322e3c6a08d450bba08b40c088e521d2205c2b083012872417494c81df17c93dfe2158f7b0cce3dac71b842d085609f47bd86671ee64b849718f7f0daa4b9418182f1060243ac916929b074e5aba7bfc59b16325804087824720be0bc4bab80d9264a04dc9164f7b991e3dd6af28f499eea19747a44f75a5b619649764f739c6e49a2737c27d00ca39bc0478f6d8026022a7b4c4a9284139be21693471cde3d963d78d9c9cdf3e34151827d085a0f343338d8d00823d947b593a71cdd3d960218f6526c53636032808a84fb0f141fb8085011208f476b87730eea1ddc3d587af1ed209047c6934701da5194a458d8d2a8209f27b4c089010a199c21683f7011e008401294dd014a33447a34f6586063cd2052c08900e202946268c47189e301c11886b102ca0d2c349951e993b060479a4b69993a0d0c1a08b689ec331b453e8501158d316e1a18c5a9eb30b2c60e40f1879603c4056822089c7414c959929b257e12bc2cf96951c1906360b38501031a4edc2714f5584fa048a1cac3950a0e0e8ca424f41a3823ff260fc1650462140435b85418a8206325f9cc4117e60b1c60f4f3797e60b2455b4f2597f20b2455e4f2197e20b2455a4f098ee20e32751c7ab1d453bc6012802100265352776d267021e411264ecb5d069a3272052c0891679023e047962301493a7e2e586bd084d0296047842b014a451496e85bd1d3e460413e90631dd3182ca8585609d3f023c21580a5228a16f496e82a5191e182c277c8dd11ca4d6440b9375048d09f6121806507ee01047bd40cb854a179c9b9800704f9029604786550b3602946a88246814b00ec1fb80650856023c74f80410caa166c065914121d216f477485d700522374052936d22fa0a949b440cb80760fdc032842b011e3a7c02084ef20fe3ba401480cb02a53ba6020824327760a62277c42b0b7a182c46e88e126b21edc9ba8e09054a13bc12195e1277a0a62277c04100ca0fdc2778029014a45ea74fc59b1d3e1584123901d20ba00ac2de860b11ba23849ac87b726ea3824152905b1de2408274fc6550b3635464098e9f1021023e215840d191e3c24af292db22863ba477692ed20c2043c32c808f006e4f7ca55881510263d3c44e88370f6e12bc16882d30c223544b8194de9e1310ac03283f700823c8401482431e113c860528f099e124b6c786d14325da0bdc8bf4f09991e579275ecebd26053bce0448c389de3090c05780289d1b1c847464eeb8d7e0cf2773c6bd09ed3b963699146971304dc021824500ca0fdc2ba808b03b2077c5c44ee19c82152218bc58f062d3b7610482c0898f0fdc210816f09ee131c2cb466b8f5219aa76dc68111313b3e15080a505313a7e3dd87b71d3e175a75ec10f20e13ab608784b096cb0a745b24e898ee61e0c3354e858072024c05e87d70fbe4db4438827d0ae21012738d2810cba4a32737d0492d9a4a32729d3b5274538be28181672ba256e2715c0ed0581378e11585350ad5188e31187a92781374636496829b93467417d90aa8cf319e46e543d18a462bba18cd6771d690c5e142935c85530e6c16b95772b865592047d3df102620dc40a87dd101e4d642d38037021e1964a5580bd05a20b4c48a8007011e0244154822907a215cc2f1824f062e0c64a1b4db18b7a4ee225cc05507e621cc3da84b92bfd2b0e56194569aef54342b04c87a85a1762209c02d08252ee62d986a491b30bf4185830f2159234e46982fb061248a2469d0e505ea42f23c0c1652cc61f3a0e6c197073a0732186c8d927450b6e2bf858f0d49092e55f82cb184d084e1098f6904963af416d8db1051e38bc10c8f371ca60bde2d382a50cb253f216dce5304263da401b82f704320f1c1e593df101e20549b687dd061a38bcb1d96151e41084e10985e904963af410c82951b6200dc16d805d00a63c242158d7685ef092c75e83c7078a06e41dd82f70c5a3da217bc3c504963af41e381b907761c8410c82f70b4e1e046d8828f1c5e394c15294fe8f03169c1e283c704963af40dc83bb05ee1c842d2c61311e2205c9ef430d854a372217bc3c70796179c2f28e2f2c763c82125c24b061a378c17b8d5d1d09141e5df8acf1771092e186824b1bc5138606c81ec861b0f1c1e4957305ea3a1216dc219052238bc2708e5284970c347b6421384263da412582db052a36c216dc2131ed2) (ReplayFast.packedGroup 6 0x323c333835506b62be4a7c8b03079a0b3c41c88f103ee199c09e8cb5199e2e2c0b28da72de2350ca048be2827b12946618b751946369c28286110279041605181050cce09a461c410585f2045c051833f0856323c216840d054657940f990ed25da4b8401d8835048e2054409889d106e1edc168860f0c22044c08781050bca17843cc906125a61194973855b0e5a12ac1eb9703091d07ceaf281f31aa2091c000803b20fe16f440c937283e745140f990ee85f3028c21582f904d23dec27745418a82579496d4541abca450487481f38b7a07ca277c117054610ac64795e522824b6c2de84ef0bad0be60328f6d05f2045c0518f75085610b403283f7011e09242e793f11216022ca268011005615043e7883d107f491c17d9102907b1b2c6478f7b048e542c2ee47cf85420f741b34541971a0cbc78f824907960a8414d828505020acca3e82210a820d5c1d983b507be06dc3c7887b0e31150615083670a822bd41dd81d708f51506376845529ae38cc1dd81ab0e3d0be60328041011509f661684a5188d04f698a92e31d32456a08bc117023b10ac7bd41178cce30e405186670856103403880890a8204745c38b4f14fa2a3420e80dd06b62dd4bbf8b8f0c6e129411a879d091a362444985310fd220f408b411d8a82022409e80a3023a023c0108013067e3dd4333806510960f141ad827d281208ec17c8b0b1a6a34c465897111a6d0be61fb841d01f64faa13ec0a310960d6c2168667011209f42a0813d023a023c19f842b191e01c448382f91a822f8c65a814b02ca2bc43e742f984fa103441f82f9192232e469a8165083a052c0c28d0d15f21fbc445940a907f2f7420e88ac85f3141413e8021107e0a645898bb711924e2c17c85311a562f963899790976f1fcc5aec14b03152c4e146858f05d25794916483f87220e9c1da85052dda32ec58d883f19a5241e16a86670146212c1ad80bf085a022413e8541027a0474047833f0856323c0328071120e1a445db8b13083a34d46988f712e7e547a589cf6b16262d725dbc3c5176e0f7c1da869f0b124fec33e4bb780420a645db953505192ede0d6838b28621c5c34f4b13804203ec1e2857d0afe4fec5db83e107ba0a64589828d0e261a825dbd381029632725aec8ad17c52c4e1f48299040a5cb2483c0a310960d6c216842b191e199c17e8f6b2bca4b92456cbb717ca2a945e684a52b59212e333808919d5150604480a30cce15041ad8cea8dbf1adc0b395d129a11506044813d01460cfc333840d00e215045c78b5d0d5e05ac7b5977f29a21e7445688ab1096241c19282fd0dbd15060b3827d1c5e32e435b8f6b0a8109f6118822d162504f6051811d011e0cfc333842d081a01c4629813d01120d541ac8ac7159a29f4717822f045a2bb209ec42d014604740478c53067e199c2068071167a04f462087fb04fa38bc6264c539ba205049cc427d82da1afc13e833d02ce05049cc8c408ff708c4623427d82da0cfc03883570d7e308c632833d0f4a0b7c9a48393182904f659e816d027a05049cc8c410a02311a09ec33d1ba21afc880411d84d23e32051cf750856323c333842d00ca0fdc13e80a3023a04f4043808904da1fec53e8acd2c3e4e8c9cc8141276a0d4401493631ee6141476783ad0aea2f8c0a595e521811fee09e826d04a61fec73793628ff704f413682531aea028c3338f6a827b10b408e841d027a2b0c9a393a302823e347ba93b500ca0fdc140829b0082314a09ec11d014609f49ec866716be4d8c61c411d814609f47ba842b085a01941fb811d0f064adc32480bf1f1a023c00980211ec10476051827d1eea10ac216806507ee04f4047826d002600847bf901d1a8a0f24a6e8ef102da172c16f813f084e559c08e87faa03b04f4047801304da36327bfc13d011e0084009826d014609f47ba8667085610b403283f7121e109c2e58f61a9ba35163338b5f1a8a4d8c880490faace20840778aaa827b028c13e8667085610b409e890f1e8e3dcc9ab8c4c921f04f44874f558ea211ea487c0a319a104f60518667121e094c6ba8e6f26c634a409e8b7e9cdf028c13e8b549aeb028c13e842b085a2d547b9490f8112028c13e8667085610b45668a7d158e140c1a88f72827b140c68a40a3921e04f406c80a2993b5794875413d921e10ac043813d07ee01947ba802927ee0a6a09ec42d08561be4487808701123dec6ba827d1eea01941fb8071004239bc0d28c9d0966050409e88b11eaa107435e84c50df61e9c16d94bc9eab587c37c824900ee173cb108667081a4fcc1108223031b34546708b7f1a460d340c64c9d9ef6199c5d68c9d14fa3d847b9834d19c132761298bad0cce32ac6708b7f1d4a0d1c7b9490f885a09f44878043010a199c5988c391e8e32749b14b3194f62cc41658b3c921f35d49a38f8d085a1be4124807708ae019404580ed291639bc11c890f1ea935d61368d749eeb0904012808e9cdf028c6bac42b191e199c7ba8c389a8b199c7a393511ee52eb60b78ee6893b1bec3d386a488af1e0c3ba86fa814710b437c826d049201dc2e7962104fa022411f94e3283610ac1fb8bad01461e9c22a86fb08ae1e0c35f86bd093a587a5d6c26d0b9e538c216941b0df20fdc5d6857f05b61e9c37d86bf0d7a587c9d69456975b10ac6478bac88ab1a6434d85968147)))) (q (q (ReplayFast.packedGroup 6 0x308c1b3833101460234038840d189a150459e87fb06a638bc62084ef27b202922a0c36501460234047842b085a36340218625167a313455d8c470a0a3af42d08541021e38dc82f4629ab9a2a4a2c6c9b512760b144d640a181425b421b2c065008204e6069808a8147023404780a302720d94754829328c90d960518139047a0d941f4877108b2021404780d307ee163414b4623874a21122c6c2430526378409180a901d659ac1c582df06c50d9609c808501460234047842b085a01c41c8823d078a18145e8829505220e9c1d98de12de6048c683836518a2312c6188b41174a1e6c251850506a23c121b2c365182e2e5c597884518250d9607e858d06ca2fe45c988451655163620683f718922cec4e18b9f02d208941a880eb180a38bc6298c3e86cb045c5d18b1f173614142518bbc822f1c1429c822b022e52c4152865d1c6e450a09cc0a3011e18141b28f2509de04e41c883a707660b3c55f8ab91526211453d42cf85922fec5fa8beb1e3a2e4a09cc3651e4a028c1e282cf07d20f8c3bb833f011a0194038840d0116004402082972cd6186cb168139083a5c8c311858d1ba205d4ab8462385922fbc5fa84a7166e223c791461b96560b2453d42cf89de0d940468f25085a028c047806500e210341118205040e08340458011002a010414b966b0bee186c31187730ee20f841c5833b15ba4f2c27b8cd1059e04e2311c40d07ee0f94a8a833f027210840c6413982723cda30dc64d081a1dd456d83e51e6e0cfc09cce2f02720b2459544ef8c5a023a1b2c0a3011a023c21683650f56559c0328e230c52186c1da83e904120b043c185c7256e3e2c1b14365885a028c046836509de314c9cc8dd10d1a53e4176458d95662ab455c883b14f5148e76e83e889df0194051808b0086004ca7c82e70d4258721b2c08d2ace028c1e2808f00ca4adc21382c1057a16242e582110412087c10b82812a7a0d94ac982e92c390d9619e8f6d05d9028e04684ef01460d92277d46906ca0d9c3268ce7085a249c5f9850306a239c21b2c42b16be0d9424784e38cba38dc935448fa4ce588c9424401aace10b403283f7010a5b5c75480ed05060b040148783098e4ada063c3f70b1a172c19d80c729b9028e0328367014502e621086c91f15028eab393d9256e109c16085cb2a910236047842d00ca0fdc12096210b9e02347c6934727f602e431184010c52186c54a896b0d86593c1b38c250146515c32494730f1e0a443a181bf18720b3c73840a381464e62200cf8d0172188c032808d01160104a26808f0b9e4fec9a396210802123cb0e8c38891f1eac3a7873b2e1a0cbc3c782b5052d10063d58329076a0f9205cc0b90663189404740b981720234a26808f085a2b0c17c85cf04820fdc61c961d0d1a063217cc5af07d907ce88682fd216d02e60478f8d28e60a4407c8649298e4dfc032808d01160104009944d0b9e5884124824107ee5294231818d03de02e4b5586a11c661ebc3768c3904964ca432e910f28ee14cc29c84a9154102e6032808d0116004c7c694a501725134020808f26fe118c0f781b7083a10b407c934703e60be437c8357047d0be6046842d289a30ec61c81bf059e39c49f8961c859f0c1418092c283e701942e793fb268e58841108f1f06624cb20c6c62b0c3a165a0aac5491a7504e653d8e2f156d02e6032808d0f19028eaa58dd2811b01942e793fb2c420904047842b085a0fdc07e808501123e349a380ed018a034c6f096f302aa00a473d82830f061df431f86490162028c3168c39158604e412085cf1db64d1c046833f0672558c577408d95863e341518139031a023405c9283261a4fc417f9244817319748c390731d0a4b9a046c08d123207cc0e0803501721f7c438840124ce4b7c9f882ff245507ce823906f27e20bfc81d418d831a40448748e852119063632e901721223a14876415581123e3406996f328ca019412096210b9e4fec9a3808f085a07cc0aa8ac326fe063444c86c30d0619f419c86ed06cd0636044842d02aa2b0c23e9347011e3e340f9948b0522021407680d32de63784a3283f700ca0904b1085cf27f6031407e842b031a0b3c17c848f06ce334473883052585123e37c93f12e990be69cc8ea509c50b3ea31882f0ee61dc4171868e831b02249a38155011e3e340f9948b010a03b4a6380d32de63784a3283f700ca0904b1085cf27f603140ab811d011209040a182e3105e165c314839482ab023c0448f8d01da00840698123044651941fb80650482173c20684b3113605040aa841d26fe3b6c31280712c3a06320aac241011e02247c69347023a10b4a2b86c902a907ce0448f8d0482023c08e842d0f061924a2b81558c56131a062c1a50472088409180c5269504f63d386fa8273148c2a4411d8be217dca4541178f2e14e454c4113a6fe2b0a082c2b50535023e08e808f0112199c61c40a3805222540aa408f88563dec216842b0146045c17c8105028a0194021808b04d2023c09e81330272559c19f866700e22c0c08981f30fde1fcc421885d19b20b3c08b80a304d2023c09b81350722248c15080d90cce5c9a167c33f07ae2194ba989110ec62e2c57c8d4306b23b9c5748cb51ee2566c66741f383e612945c5818502ce05946988c53196907ce5ba818502ce059467f8c53194504f6ab382a3067e) (q (ReplayFast.packedGroup 6 0x251c50c851109b11cb63968a670f4229ba396c79b0f3a298a31fcda712b9068e5398a11146e297c53b897d13ee18c43cd83bf0346154c06f870b045a3caa288c0d907661cb226cca1909421e2405994f9124e13644c0863f0a22294c2c9801f0b06162c3d5862d1a7a388c1da83e90efa1d7410482c104ca0d5c351451190f6144231fc907051e243a288c2270a2207344d94511a7c2231c6f489c689b3185411394f9016612844c085110c7e27f44ed80df09b22844456884b0a6a280226cc54d1bd2231c46893e109b20e44483895f1402066440344d99c2e136444a484b9c46257c1ad9321141918fe250898129f2009c2c9861505de089c0cb94210732212c29a84d9290e1fe49f0884d118e55dc2b589f10f3a18fc31295db13e5212e2a6884b111a27da425c8ad1c4627a44b6833f06b63d5c52e45118c2a089ca7c80b3140a27b42888a6b109607343fc884d13370b5c6fa4511804e0fe41fd88ad076a4c9452c897102960e64288498187ea0fe4238862512d6298c2538a2e92d712942548a32924f12844c78981133e1294a7c80270b26185417789851312267c49389a706b6388c4aa89ab06860b5c4259214924f2554491c34b1ead243e1fc83fb2ad6149c108890b8efa4d82483c3f907f655ac29382050ee20fa247cd03505fa408a456c3f907f63cf244aca01032255aa447c553111b0b5c4d58027002e25f40a9816502960d0cb789094909753e4425487b90f614dc29c8a5890f7267c299899a90971854425899f131226142998da71336269cab582052b79212e29b853914b228144f6956b1b4e0814ade8a66908752b444688f8907b0fe41fd87111c49128632483f707f203e42504839841e081c0f5482f8c7a126238fc71f1329206611b83971c691feea9594e117091cfe1fb83f901ba037c39f478d8a0a14043c68a4f0d7a28ea3e7c3f707f605940b387488f1b13f428096dd14751d7e07c875e8f130fd41fc84728e93278c73e8a3a8e7f28a43af89d48e3f009c00b80d90e3d1cb601380170e3f05640f74511a1ae437c28890da827f5aac9da813f02b91b461ab83e48d130d5c35f8339040e0faa292c689099512ee28584ba89df4d1cab34401a5120c0495d43958616234a0d8c78f0a4a06c2167c7490e7e1e3a125c463104107fe11e83ea83635b3c268411783ce06a4b3540c783625d72051c22b0a6a5142047c9c9135a0b1c4da408d811e1894047862d014602340638117059e07fc1258c4e83ff023406380a3022e0b3c59880650146023408b95671d3e031c167808f085a022c00980150082010c20082bd05820a44108820903ce512c10b828104ee18142778791072a1be419f81ff0da20e8ca6d46d187ae216442694f705962ad20ffcc2318422e64a42853903fd0e5610b8281052217dc2d786ed06620cec9f9858905de0e543928541869a4f1a277c6f30df60d74b55833c88031e0c3ba85f108ae4adc37985af01720d72167c08f085a03b408e82c108021e0c3ba85af0de5045e06380a3011e10b40328aab059e045c3c187750be22b6c95b949109dd045e06382cf1556319467385412922307408b853107420d3448c9480822f02345558c6519ce08c40678c1d2de6378411c807103da07a40a28b89022e0cf4ad4834d17fa515442e4541818e0b3ca728c650a72339c1188071183a0e8cad4834d0296217443087f30ffe597c0c244ef98ca539467382310c0a1bec379833f0d2230741b2c539299e0e8cb02885a859f2fec62782c7184d045e051808d18ca339c118808f085a0194038840d0b961afc35e86b9084e2ff41ae8bf3121e1be428088990dbe0d344da40c78146023421680650f5e3674063808b0022004c02082cf07d2081410481170ef61e0c35c82c105d60e2cb354117811e10b404680a3078a1ebc063811700ca022c02082cf052e17dc1f48209040e081411183e5067e36b400a80111b3a10ac038840d0de616bc19883650b8e107c160878f2cd61c7469d85310a82186c79b8167092e1e8428086df29d62ab42538bfe892f2ae41648bf486cb0fdc2cb84270d0619f433f95672e850cc61fb84212cde3b9a167c11700ca028c063808b008200543d7842d078a0234047842b07ee0e9c16784ef04124f7419883650de50cc610b83f70dce0cc424b82f91dce4ada277c3a705221ebc1e282bb09de0f7437c86fb08ae19f435e88992c2113be3d78dad078a4f7419f84ef0be2192c56d849108e614c47908541989e311c59e8c412cba04ba277c3f706620d9635c818c86631bcc052878f0b5e19f438c871e859f1ebc2be85890b961a94379411780ca028c063808b00861ebc046808f0c0a083410f8789001206841f482c1072236b41d381fd059e197455f8ab91526508455740c781461ebc047823d07d2031c10f82950245031e032808f047a031c08b87830b96109c07794b2822f031c04780a3078a10b43d780650de616bc36892b70cfa1a92063c08f011a028c1e2842d0f5e08f41f483911872181421583f70aae108420e86bd0de616bc0528ac9074e10049c289c3135a27344bf8117136102962f885f30f1d028e046842d00ca01c420683f701460d942a080851bc25bcc19889c9167a31343fd872d078a08f40918d0701d602946298c41084e38bc19f80c6814b0cc4051854109de0292396c0a30662) (ReplayFast.packedGroup 6 0xfe47208a4f148a1e744b3886b003e128451f87cf13aa5c5406e80e70e590bbe527886b147e26544ad8a4483970eacb8641a7802e293c1fc83fb0d6227fc5298e410f2628fc2a787030942072c51481a71489072e2508a5307f60fe400b89ff1c8228fc381854f149e1e4c35881cb10d6291429982ef118a234443188d70c6e2754493801e89430ef41e188448397005c52783f507f20fec0fb86b113fe294c7208793147e1c0c52284a1145212940e589470a921fe2250c4a1034e0f0c4ea41cb87f20fd425284a3128e072c52542ef8f3a159200bc70b149e005c6d389e2834f21ac25082ef034e27544a38a4b2cae18cca2e401787ee0fec73e886b0a1a005a385c70b14a51cb651482ef128d1c2e41e870a8d63293c1fb83fb0d611c2ea5f8a4b147e2914396888d128e0bbc385863114511c2e396888d128e293c1fb83fb12da128c38586b18d5e1ac43a4470b8e16153c1df886b11ae3b0c46289950dc6246a1bac3f507ee0dd24b6c2ef14512236385854f077e293c4359657118a25b4357888c92db21acb2b88c50a9e293c1fb83fb147639f44f186b1111b235c3188633111a28a24b5d3711d1d12fe0a584be82f705ec371495f84623c3a4aec0bf0931256e3ce89688f571eac76b4955875220ba493c3a1069e219248ec1671a051cbe39788c69237502450c4851ad662142487c6311c61242671b91a08e7f036c39f490785420a6c1d3828c917b1e8c1638660915b0b2c164801f12b521ae27e886a912b0e8cac4952d2b51223e3d7945a911b12844ea487b81b6126a435c3f507ee10c2427c6bf066d211600f89d4905f06a41c3461f86160c2488645838f5e50020dec2050a5d005e0de80170772164c2c186a507222c840388a5312ce187c1d987cf067e553c50c4017804e005c0ad899512ce0fd40a5875d9c6e43aa30fc593004e0fd41fc875d060a0bc4928930125ca0bb46c5836906f6219c30f91848ebb164c01383f507f220bc93482ed1b160da41bd886726da1d72417d29124251d7693c941522ed06f61fa81bd2536362c43587b70eba0fe495583f52536164c2c186a50e42382c31692c08ebb009c00b92c3061e056486e41bd837a0bd41848e370eb91fe606984728ebb0fd400b922d0aea43aa0dec1bd06160c242c980270b06005c2a386a502b244320dec3f507f206f2344c0310b4e376a31fc7af07c9187e9b694148b2314cc097458b85fa480226cd3b30809121e2e2884e87d71bd43bd875685df0fdc1fc9748853f09dc14f41cb81a2189423a41bd81b211ca0d3c3f707f220ba0d1c0d3052d007e0d181cb05de28642508027002e0fdc1fd823d29f2054c00f952707d20f8c3d7833f034e263c4d389551356268c4cf84a309b21a4c1188e7d037a265a0d3c23d07d21dd4a4582770b26160c3d7869f29f20fac0d38a6b14ce50ac4b843eb874a0e6450841a7a9f2069c5088a0d108a257a0d3c23d01da069c2438a76803f08f400f858b0b2256f41f582651d520a3ca324591949e005c0138153132a121eb6f85930b061a7ca7c89ff0b26009ca7c82ed090e164431f897c8b23052c85e82d713c5121e0cb83bf0b26009ca7c82ed09420fdc1fc83fb1cfa352430f8351044a052c87e8def0b2228dc52b8c59090e554a2c8c14b044a0d443c98e81147513664c489ab1b4e2612177c62d05dd0dd6044843485df068c1fa83f91621072ea1281a3943213640e582ef2d82265418989470a6212841fc83fb29f23ff4a048dad067e1dc43ba87af1dfa068c250859114de299c5068ccd28060e6c1ba45919b4e257c50489fd140a129c7ab444391b2234a177c1cb143213644a3853105de1a244aa8ffd076608ec25094f907d21ebc2218971046a25ac3ae859113e11d76326823512d6500c46389030b2227dc4ed89f30e0a0e6ca134591867e164c2c185910b160fdc1fd8e7d117a25f456a89788d130bbca04895485df0bbca048994884b08ecade42efa9f21284298894705de18544d98593004e53e417684a10a62251c17786890c2a272c2c98583004e53e417684a10a62251c17786890d3e1854a2183f707f639f443d83510a620e6c38287930d26509c48d8909084a275c4cb44258766415c0f088d285df26144fb89db047636b41d9844307360f8c4f687af12d60cfc4f985052d95072e50c84d9128e14c425083f707f6089c3ae94f9084a0bbc43d888d13c2276c2a980df0736052c1df81970e0a072c3fc87ff0f9224740af8167284e279c4f986bd09f522362c9802705da089c25083f707f639f430a8689139626e44d989bf06a2140c2a980df077e065c0a5955290f727dc30a89d085df1094a7c89470942009c2c9831305de06e443d8a37111e284243dc87b13fd20160b283c1100a562243dc2270a623cea212c9470942109406f8962884b53e44a3853110f6257430a944312be065c4be839d0e0a089c0dc8593004e160c00b82ed02a61a244bc869f0f261a4c7bb84250212372243dc4a1111a53e443d819712bd22362a9896290f753e41e0822712fa257c1ce887b0406214c4cd487b8b26160c2c8858b07ee0fec0af816b117a13ec35e816912f1212e3c182bc8f1b1dcc27d47898a0253aa3aeca192d822864a7c84d9128e14c42508543148a28a406f829d147e292c4ff87cf0f1a06643d083bf2719144611896c889b3))) (q (ReplayFast.packedGroup 6 0xa9483e40cf87420dac3cc833f04860a643028a7f054e0d644c180cf05ae24444c3885b036a240c4cc95870a6605a2153c0db0b2a161412082430d3e0e544d24169905e2672067c233045e24d406789528047091412186ff0e0a0e24501401f9376007c1228243144a29fc0b4837113f206d41c38023105e28740c889dd0a9e0f0400f898b01b60094120801512c2054c112814b100a4264153907c878314dc06c898a86e3007c122824106e227741e08359109d0f0600f8a2501b616542c282410486288c34f83958d26470c89e82a522f10dc616b836b81b60914120824322e2462c1529128866f07dc75b4169803e05a400f8a25105e0e944c541a3978e287c118896082d322b4507401f8346007a011c2450482090c1c483870ef656ea00fc2450486007c4aa80db0546008c18e401f86e205a41b58337003e27bc3ca893d01b6090c4c1822714fe0a6405989eb0c0a1ac20b4c1690b2a09142c2932d0c7e1a7a0b4c36b06b616142ca869f01b60a8c12280250046090c00a8169072a054c4aa831d81b259aa0b4c36b06e20d6c2c285950d3e0f0406d816905920914121831d12aa146c34991c28a370914ab48a0a863b0914012801502a623643854169848a00941218015063a253c0b48693127e1c2c4aa81528783007c4a680db01ba0914121801f12e629b41168da7140e06d44aa838714b626840c8854f0a6e0e94402437186d60cdc4a889f506e2007c5384337848a09041aa8337066a1dcc10383e686e325ec1b78a75069629a42548f5686df0d6c31f436d847654921b5c01f1386036c121893b1392273416482350c6612a41b589b106de25fc11d837116720db468b43718a6214cc4e081ab09c10dbe3828243073a14e40cb8daf290e0db6302958086d712a449780db048a090c4aa87e51bd225fa13dc27b0ced0c76122824307360e9449f89551271007e121801e858702cc46940f98eea08249ee40db93a60db406d96d7128e0dc425289671299036e4e980db2dae251206dc0db06da274c12282410486577c15d87750efa0844104838f01f226c44da83e91b5a0ed44bf9421139903e64e980db2bbe1e0cac7824304820aec10480f913ba56f42ca8245004a161400a86a302d705646a540f993a60db406d82452bbe1df41218241057608441c780f913f2538c19f82d7225e25847ab92470b4216f42ec936f1e4d03e6aef824304820aec104877507d256f43ba8595048a00942c280151b5a0ed40a9869f1a95036e1b6823501fa15344e980f90482090c3d282c302d60b2c1b5895929120dbcaef82bb0f0618bc06d958f063a277a1b5c9d306da0b0c0b582cb048a090c8c9836b22cd05ae121837112ce05ac1c883970ed629c20b5c0df046a090412195df05761e0c317877d0422085cac789ef02d60d1c4b9416b8f4a0ef443294811dde218429884fd11221234245840d087a13e42968a5514b61adc0b5851a8587274c1b682c3048a090412195df27ae0aec3be9719140d0dc607c824104864f5c51842c38f4a08d407c824505960b0ca41948906de27ec0da8a2b0a6a14cc4c693d314690dbe29882cb1cad0b0e07c824307220b0c4fd8a7f053202cc3028e1a86db274c07c8a2d1386259c53086310aa6091412082432dae577c15d894b128e1e0c3ba877d01b60844104958f071e27ac50183c1063a287c1f495bd072225bc532822d0f36215416b917506e21e0218ec3c1048a090412182cb0f4608cc8c99167223e0db418dc36f06360c74a1b49678482090c9eb496381be52324a3c9d301f2258c4a3894a92c7274c07c895b8952129c51649599c02520c4a3c4a3128524de52089910a6a28f2161c24504860e1c1c482110efa0b0a487c233121d249e1cb95b281f303e432482c2923b18c42518bae923742a417d919a91a71814b9848d1a58e0bf4911463b848a090c1d7863a915b036453f488d8b2a1614352482f848a090c1d6882e90f702ccb98486b87721dba431c3b50edf090c3b5c62d05311ce619b83350ee61daa0d1c24303450c963b783248e17091446941b5836a1c2a39bc7390ec21cda0c0c2251bea14e4429955b119a0604177484585be0e3a41ec501123920ae37286eb0f1d13662cf805d2c16175c25184d9119d1fe62de85a10bb11f3e3c187750de51d268fa873f861e428235dc6bb0ba11cb699991c28387070ca29471f845608a41138aea8e170914121871d071d0fe6114822712810fde31e950487eb0e841cf8bd886eb30e47ac8ab4802f29141fa83f706ea10d4038801712cd0dd61ba83f707f2128c25489472e9228a2358c4a91cb9005e1ba87a1002e21ac3e794ea8b270d6c7114375a97e292a0d3c7a512bd05ee3d686f2804f1e940bd401f8c4a0a6200bc01706ea007a00bc3f507ee10d400b897100e2005c49b8027297e25d2013c23510d60fdc1fc87a12cae22b425488cb0aca4d3c4b1887b0235007e4ac8017802e007c19f8593004e0d3450c87af27ba081c17688b1034d159606f84a510565bea1fdd377193d007e1a6801e87631afc19d42ef8f2e15a20d3c34313c5007e19f801714321ebc1d383e4802f007c4ca8017003e069c1d885470e3d005e00b89fe803f005c4ff83fb07f2390400f8a4f12ce0d4c1de81b9148a1e744358a3f0f9e0bbcb8a88c90e7e1fcc4a395b1094301c4b97401f87f6) (q (ReplayFast.packedGroup 6 0x23343f388f51bc6046cac28661005a166cb3e44f989fa103406d82c90c660f0c1228241105a197ca9188fb0d52136c702815f063f0c7c19e84f913c9137611a80db01ba0b243d0854d0c660f0ca9588090fc213749f388d7055e0c7c2ed41bb8b82053c0b5853f28fe016406d82c90f4218cc0dd883111f65034ac286610b36073229fc53f003d06ee06d801f037614fe51a83b5142506ee11a80dd05921f9c08c811b005a1e84466856b2cae15341e1947f166e02542e184dd040606ec29f88c10fbe03022e1c0dd059218cc2e188f527ce5034157961726d64f222e1c2c90c665614330844926d657fa2e0c16b003e25442e083b5128117060b589511286016406d814f0c66007c1c882c712b2522411b88fd10c2216442f889127ce23dca8b8b85117a166c43589390a6a0736b0b937726bd05ae4a28059029e05ac11a87a101b6170c35880dd059218cc32f88fb0fce046c01688f527ce224468b8539003e0e4471a8bab039a17022e1c5c30c0a036c29c887b1671170e06d82c90c6603743d085c10b86528c06d82c901ba18cc11a85c310620abca0686070c121e842a682410c9a224c3f4811b023201c4029863b04de24ba326c0db0592037431985c310620abca0686070c121e842a683c328fe2cdc1f8809f00ba193431d952b16721f84299872311ae1f1c35a86b30bb5193606d8831281a51fc04f83f10592037431982af0b7a181c30487a10a9a0f0c4eb85330e46585c3e388db11021aac46f463b90a6007c1c880db078600b418c8df30e0a1f5c46d809b019d170e3038235119a1f9c44895c902360464016947f012a4e4a2e0c01f131a0ecc509416b81b6053c164863300b203743d0854d003e0e441e197072bce53344ac8ba7291209ec304872310c2216442f88d70fce4f9c47b85c3116e503445e802d01261b3ca76405982d6016400f83b91339016602c8944836b580c2ec4059803e01641da814f142a064e06d80dd059218cc00f8391036901660a78193144e036c16481b9004a005402c888d02a617044bd40598aa6089c06d82c90c660f0c12282410f2a280c0cb87051266016405997310c0a20b4b44952311f61aa4702815f063e0cf44f545c1848a052c1fcd0ab05fa4252161c1531b9106d6af382c32999064e0c9863b14a1064e0a78795036a0da406d86330c9a007c1c883c3074e0dac1fc8193128625244a0855301ce0664381853729e60f64421860910c2216442b889127ce235ca36940b170a170433a41938f2a06d400f8391032614c429b8a1d1456395cad9419386d2064c50a46758cea20320c9c0db01ba1e54319801f0722579ca6695b30c0e02d405b886110b21ffc3f3889127ce064c45b940d055e014ca0e88290f8a0fbc59b893084f3052c85041cdaa2e502c5c294712c2e222444087d510ea594c28093c8829f52fc5234059832e089c2a980db01ba007c1c883c3023220243f087e327ce213444593e1170a51c46fa9517039a071c13c805905b214dc0a787bd1106585a4f1d19305f642822c6c0db054616320b5c88d048a009400a816a80db06fc5a9406980da01a24f0c7a1292d26964d281e893bf06940f449dd81ee00a24edc0d11d41275e254823528cd2756253938e93a713cc6db86c105d52746b338418915322a4477481f8f061dd437a45dd809657da2edc81f090d15be2ee856f0bb500be0178da093974df49bc40c58d06050a00bc0170189115600b8454831b005c0c649c7802e55b218bc017062d226e00b889a8e33005c38c469d802e1a72332c0170cc9270600b9628834b005c0d2470d802e1c324dfc0172d2526e600b94dc9367005cb7749ad802e2daa4d5c0171b7526a600b8e7a81d7005c07549a7802e39da321c0170c85269600b94408c73005c31c49a3802e4d724cfc01727f9266e00b93ea83e3005c0f84999802e4e124cbc0172695265600b934c8053005c0144597802e165a4c8d4ef0e6d263e1cd9576864b217442c8847109a0c924c5cde101611e260b387a50f1126268cc82fd2415261e17d9198930b1eb49c44983875a054a4c0c22f1eb525f620e8d3a92f314ac69d4975848a09047754855845621523b7c34b0edd249e3cc8926917b18cc45e424b81de092a4b8c2191c651db611b876c910f142cb3a476b8b2a1daa1e0c595078121160d688448dc71e9437146d18f5e1b422d4c5a91c1906be11b888680ff06bc03f46b98d72593a4b6c7a519dd07de0fb8ddc92cf07dc76c495583ee35c24a9c1f71e89253e0fb8f3e929b07dc73f494b83ee38b24a3c1f71b5524fe0fb8f4a927b07dc78d493583ee3cca488c1f71ea123660fb8f0291a707dc79c40f5802e0a8c06d80f4915b08aca2848558f2e54e2417c5372d891f361a287cc900b08acb3247f584624c823b7c5050fe9074611781d08ed71b0cb9b470b874a5bd233bc2252871146e2d394f485e714cc17943c18d86396a1cac393159d0e1ea39941e86e30bec8cb436b81b60dac16282c914410daebc480da86cb3784ae942a781de208213dd48927d20aba00fc76f003d05a629b958880470e4c01140cf86ee09ec1bc4023868238fa00fc01f1376538c0128015004622b44d4839f02a625ec0a58168804729fc06c833f0742033c1b5824305320bf4a6f885b120608a43cc860506ca008c398416981b6090412190992112) (ReplayFast.packedGroup 6 0x13662ab806c897338dc771427b842a01dc0048033046e039c3bb85570f0a155437d833f097201c413d835b06b23d8c2418157163a0684b85814d02962f4c5e785010dbe1e2426c8ee289731b2c0048033046e039c2ab848302ae06840a58bd3179e140477186791af1120e073969a858b052c5e94237858a08540048077034208dc365843f8076103e25a87f8877f194c752427b81ce155413d4237842a16cc16281a1046e155cacb806d081d068e0d18cf4858b039c0ab427b973a30dc29a8c34846f50f410a842f00ee092407386ef02ae068413896b7166908563bb877f0a625a8c07396b901ce155410a95d517a508562aa86ac82d3129466a40e7887e0e442988557041a08542aa83bf1a36344406c942907660ee40f48cc519ba34840a282372bd2329c61a85551a361e9411b85571a221564679821b0f0a039c19d835916f601b40b440e78492094c63c80e70c6e09ec16282c7297e5d9c58143bf887e0e44298820d042a0efc24184b901b20ecc0f48ce509b60d345c144db99ca155c68c814510ca21743f9883d170512e61dc843e89070ee469343bf887e0e442988557041a08542ac85330e0633d468980d928520ecc0f48cc719be59143cc84b9055232a426e824909c2136c1df821b0a961e1474e833919420b5424184df2b824f3a270c4db1d35137610d8785067a0b549e7884d10b256a45be44db828a0924194807700ae36fc17e8d9489730d345be443f8a62083410a84e086e30b1c47e436b82ce257a02dc05300aa016a18ccc4b0d263122161c3971dfd06ee1879744803314042518cf08023004400c41a3894a129c691416b808254ea08cc231029614e4ac540759692141463f405993a605bc27a401d8586068c02c80750c7a05ac00f801d002a19a404581bb0972046449d810b052a0dc20ddc01d002a068c045816b003e0914012858d076606ec0a98d4b022224ea161c2c3034601d40b5824504821dcc3d8858d2a0e0c62161c05907ee01d20ddc16b003e091401280151eee0ecc0a941a380ea01641fb81a300b201d4a71836b06c1068e161805900ea18f400f8391048a09046e881bb27da199c13787910ee61ea430280712eb2068c5f3815f042e127c206843f14464d244bb443f887e286c7178960887f007c1c893490b7225ea0ddc1bb00e90dae3d893ec85870cfca7142af8e2242c20dac7d71be5064e6fe880f10224d643dd8e95062606d20b4c1670e51026e0cc816880eb25140c98a4d06d6064c0b582450482026c15780751ba20d8203ac36b02d6007c122802504860054161843f00ea046221fc2c302d60dac04d82af067e007c1c8807109b6288452a879f087d136e3cd8a15003e0e4451c843f8a065b0a161c16b06d6026c157833f0586036c06e824112e625843cd826f00e210fca4642af855e0d3c1a889608587026c1b5819302d60d9c4ab8351055d026e1b5819302d6007c1da83b301360914012801505850dae0c9801f01b60dac1648a6d076a0ecc4b98a711342188c53044b9848a11068c982fd23e90dc612288f886330d7c5af82ae8327064c1b580db01ba05ac00e8241002a0dc4038808b04da0cfc18c844112e625843d1948c88830c64120801d002a05ac0c9836b06e2022c136833f00e2036c06e801f072208b408d934f10be0f4c50a43198632291a21fc973095225ba1b8c24102320dc4137895686e3007c12280250486005403ac07502b2372203ac07505fa0c3c2d59161212a054c0ef81b92046381c1234119848a04620c9c19313750abe12291b105fa46220b5c01f01b616542c2816b055e0dac21f82c906e2272221fc36b003e16542c2893b06e30ed434f819386b6538a0b5c059032618f40b583f700b106ee3d893ed00b1064e0dd8371087e272449d8193136910fe431888c86e316542c286a510d6007c3a88059004a090400a815b06e209bc49b843f089a10ac731443f803e1d3c3a88059089a11c21b8c24506e242921f8ce3723910c7e226847686371e8433041bb80b206ec5238945063312a452042af80b206ee31e950502d7007c2ca85852826227c34f41199f863ec204dca510d26293202cc14f00b2256c4a24059803e0e4406d83c3029e18cc02c854d0f4205ac2e082c901ba08d4067809b2bce5334a44827b10c2216442f87e727ce23dc45b940d117a00b402985e70b3616f430988e711de23a49b693590fa61f743dd8eb51d2a01ec6f985d9032e0c6c3c040cf846a037416487a10a9a18cc449888b10661fa447a940d055e046c08c95850cc2014c01685e70b36184c47388ef26da4d643e987dd1d6a3a5403d8df3032e201a04dc14f02d6170429f8059046a036c16487a10a9a18cca3f8b370376026c68b8bab0a2e146427c409b81b6170c21f844107e2037416480cf2806275c59c8663118a00b402a859b0b7622cc30993b111ce1c1c04d84b90a3d033e06d85c3046a0b2429a85170a32033ca9584dd269e232cadb40cf87e208d406d80dd05921e842a68633003e0e441e1831f1b3656dc2b2859b118a00b402a93e7109a235c18c80cf055d0c7e20687a10a9a036c31983c3048a090427e85db0cc24dec47d88f50d52136c70293e702be0c7c15745db8b3616ec9c388e711de23a443987dd0f7637cc2ec800109fe106a2e1c441046a037416487a10c6650343fd883127ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4862406c6e70dda056a405c2fd20751d1608781110e891d2e0a180f482ef0e8c0ec81d302ed1d063a0874b02b520261b088078dd21bc40ad47fb815203ea3f4c9bf0de91f8e1f183e5041254223f0c43509da10ea3edd051021e04247f247d58a160e1a3e9c7a70ead1f1e3d281d083d7084410481ea8f8b1dec3b886f48b7316e448247bd8cba2da20bbc17702551ee6932830f217d0b9617285968d631ac495d420d937e08323d8c4e10b2d1ea611e81228f1f0ca4b0f4789826e00a23c2c05f12190fb62d983ec8f032a1c0a58a9e8eff16842d390748eef4c2c32a91ee8e871c6434247298b1e0ba210ec69d0a55082e105821d02451c8e0668477015e0a6a383c7190a4d06de0db812a8def04ec0bb43499c260d2448f45df861e37222bccf4f27bd143e93b904d08fe143a2b8c659021e4f7cb8784b08a1f1bec2b886f6898315e42ef84c10a1e116a37dc10f006e526436f46f7821e02546b586de89eb265427a46df806e3c4a223c4470ae2091a35ac5e527411ac618790d88d5b437418792c28d570fec17546a9806e101a342c5fd08b519f638c852c8ceb428c17d91948ce70c2418590aa83e707cc18782fb24a119b6336830305e242d2336d0c705f64842331c309212d19860d680288c9b240431ec7bb0add18ee0168aa88c6f05b40a141b3804206cc9cd852e86f70dec9da406b80d6019c09545db89462a2a2e6c1410d1a3a2a2e1c59d26a9170623f84aa8b7316f4434458d89ee05bc0ac4585808606822bdc6bf2c610ea6114834d1f5506a611d81a90752079a034c6bd2db10026004806882d700240b54577801226922b2c0091055156600496e081e3002407840a180120282052c009014906c600481b0859f002416740178012005a2abc0091b69155600488a28a97002468f451980125b3a270c0090cf91366004932689730024a6b43fb8012544a1d1c0092b410946004953c846f0024a8a422180124e5a10fc0090b99086e0048e10841b00244cf41e5801226620d0c0090cd905e6004938082b700243c7412b80120882094cb35186e1404619411f8cb21a22073c00904821cec3a186190b9a165a071c5890d0a0cf4bac94b481ab15cc22340a38746520203dc4a9185501de1fd880e80b7204402bc7bb2cfd01460cc80a280671624351402f87660d9a004c05701ce04a4b5d8009061e0682004c02f01ce04a4019807708ba3cbc2358dbf0012087c1068559085e04ac02d811f02f100ce71b80e2801301dc01785570ab201eca2b842d00a200240d0812b00661684187803b0852038c6e588691cc901ee01780d51bad01de03d8076825700bc6c3830f1aa901ee017807a81c700bc77d830f1ba9016e02d8dde80ef015c12880e702523a1c03b8de503c604dc0ad804b097103561878f1680b700bc02d407b8eee1e1437984d880ef00bc1878f6e80b70c3c7a9402f80b6038c00485a100ae039c094875101aa086c72a82510b661a943418e87005e357a02dc0e300ee00240f284e10076015c073812904363954b20823708c615ec71b8d651dbe3b8c769817f00b60fcc09580950f7201ea11bce371aca367c7718ef502fe4f7c9e1807a81c701dc0f280570436039c0948e552c8238dc11b8d9f1dbe3b8c28c857d0b5e5afc77a8ecd27be038c10a45199c6e094411b8e7303ca367c02b80e7025200242d080330ea2144c3658d76846f015c10d80e70252395400480770b4200cc3a880d52c820944a0885b308561b2c35285d90d0623747418e87046e21cc10a41e580ae039c09487510aaa07942a444e180ae039c09480d50341015e12880e70252146427083090342015c496813702ae07846ca44e189c2002428c8ec50a9638dc758454b81ce04a4235842b1b323acc7278eb889c3138407381290e9a152c2bb86831bd5152e073812908de1f6a28cc25101ce04a428c8d631abe0c246aa81372c12015c6a945198a32138410d825101ce04a42a580570342202c74397011b65152e270821b0aae0c2432b8ebe8a33002401985a10a321764472853f902e37f228cc557037d00be004805b0066155c0d0802f037e321a270c25101ce04a42708e911d8e0c246f881372c1236fc4968d870a32056c0dc8e371df611a47c08f530b4e042ca5544e18616138203dc03100a601ea270c2511cda0c3c6e7813701ce04a402b96091b31137e09b969e8437138410d8eab04a239a40738129061e373402b81372c12365a10dc4e104a239a4073812904361e1403b824906764d0426f87512d3216cc71b8e9684a30bd417d82508a3f2a2c54484ff151d094612881a101ce5aec09442519b9e039c094805704a2366228bc137125913e6021857489c3138427c8517026e0c141808ec701ce04a40f1815b0a33012c71b8efa8a2f0bc41828e9089c301dc2708303034113e618183051be1138619f87850436092419d877709c21bd4a1e833f0f0a086c124833b09c21ddc37b833f0f0a086c124833b067e1ddc106969689c30cfc07381292682035433944df89be37341808dce89bf0c0c1848e9289bb135c10a962f2bf5136e1a18c9a8907010c0a9427b8b0e52d211bcd051bad085626b93c881cf09ec10a880b046e085403b82490f0a086c19d80e70906055c1a1970b034108de13d8009006608dc2ab8e970b3e1434365954307fd09ee13d82370972) (ReplayFast.packedGroup 6 0x474a5a4af1807e2c4a47ec3c911f91dbe03d876f15e113be27795a684bf0a1412f4b2580c2018c1d8935092570114031892b01152c868d79025234e46b472791a2962700dc01d900c96231af45fb96d52de60042584c77b0ee21bca578cc07188e56b459e4aef81d61ea2574d02d23fe47f48eb8e4f23d92b569d983b6868f2ccc5ff834718352b0e5618c1d1dde30da567c1c315292b0e6078c1d072e30f255bc5a12955023e52c808e956710840944aad802229a44e08aaa955353acae28c0293df1e9c4f74aa5848605049d78aa1850e00a254cc07b23d92a565e98bcf0a022c92547ce1d1c8a027c7244a898a420274543cae701762c0253fccd1178920ee5cf883b174529de03d8cd123d929d625484a719811dbe30d84970ede2ab41648be894e72f3455284a517c529c65d08c4f188e0e7460a427d9e4a313203dd39500f609f241dcb9b172a20ec58f49d59882313c62396a7167901ee9ca89d500f529be32182c094db40a401a909a843f503c10f4a6b9ba21432495d6f3125601b2511d28d24e616ec51142bfabde018caf680ed057d097e12f859694d3004ca1f4a678b2e191c2e84a659f1a173c1c3496188562582531ca6306120bd485c4a63a44a0bec8704987930e429a530d1b305ea463252fd23d05f643e2522ca4503a609424e3c303061e024c3778a50934f0d5cbba468da86a1432073c62701cd0dae280836a8ccb007c332421b8ee6086a071c68d01c5033e25480ce8aff577c4e343178afe0c5a4d1ca59134d1a2e52c89a286ff1a2c1bf49578f36255a52ec22b27c9296e253947e80ff1c5403f4a59adae007252bc0870106022400e8028843f092410f433186622fda05cc0b91b6d2956364933c94a7425c18791b094a347a496a8c9f22dd293e9a28ee0949b118c525c74312f1291e8eb916923da478404f9120948b120c09a82508fdb30a461d8c3d1c6e1a4c9684093a04a46848d191a722c6469404987ec94830c2418590d08cc7198c8cf4a3f81f604aa51ec02905cb06b41724a3ba0fe0bec8954a39a1360bec8c64a3799a22ec251ad09705f64622519c06d235128c68e9830f213528be4bd95d893f71a0c4fd4a2d832e56224f9d1b513e646e2515c3392dce265a4b9c97304820cd2514d053257e4acc77491ba931700a4075898a944f0a6c553828c83032ccc60681811735289661d8c1d06a62cd2511d281251a412477491a8944333941d28bc08f331c0c3cc4a1f98a22d045d2879d257128765cf8c4b16765cd460949b9adce26e250dc34f069a2e0226dc4db071b0d341a08b5a85cb007c172838c9433150459a4a159e26546c9d549b585e2490a4d7c9af068226d23d6c7ad0de9284e2dd8ee8942302342184a0f980a312c6248da7182528361ad83ba941708bc1d087998f323b2a504cd4d21ba0bec9104a079a4e331c1cb8cde940b312c1d28b9e85cb0a24172838a90ab21547f34a03932a13da055c0ab0519131e01284c690a7082c6f0885294032efca424855a58a0c8c953472f8f2e1cbc2b5481d8d7a04f2152c2a5103912de25b815a8bbf05142ef439d873a21524ffd76105cd27f6a858e3c93f71a040a1421b84821dec421821a93df26fc4a8873b02b50dfe1bf82e893b714342a484c51cf926ae6f08081047227bc4ed89ab0a8a511465f843093f34cbc8cf83032131134657780e309a127de341833c93eb0c3c870421f8432087a398c7990e6253bcad449f388fe46da4f8c42d0b9e515c5618597098615224f7c01f03da07bc02181a493db1084211882c93d71a7429449e9ab7e2e724f3c20f0162265a4d5c01f08d226aa4f2c6bf1bd61bd24ebc38d035a1aac1c449cd861e482a4c0c9811399164666d8cdf16ca33942c88cdc93a731dca388cf0939b2d6c4e18cae93932dec5be8533170526060b28980899b2cec610834718090ffe2cf84cd07fd21ee362887a9387059c4c049bba1420c0c8d349b1a3a60bf48c649a5801222ca4d0c5a1006255f24cfcb33185e0d4c60d4599815a1a7422d409f8bde027c23f96790a3912be23f8ec90b3212ba4cccb4106a231424c6d1c3061e42623f6c5ef0fd925fe2cf859b23a125ee1818305220d25de1168aa292e7210c19c485387f6214a4b7c843067925264a4835118b525264a48b5092c336dc036495f9b86131c6fb495b969a320c6464959936227344e1885512fd255e3ce87931a851a7e270869e839f4f8c0e745bf8b7e14e42998be0871f1c5c1c746038ef6180a4a8c9bf0de525261a28b428c07180c421471d8e3a3eea4a2c7af00d1250e270959292832ab41a18a7a92770d6c13a493988a2208249bce53273124ce1ad87e89263587c137457b8f5e15ea497c50d0871247e1aa8274921b587c21a4901847207a247ec84302b523d63b8838e91df197455d48b3916610d246dc35d08ad20a641490ce916710ec28592b691471e9c25c489f9e8e30e2097c539025d099610f8264865f0cbc0ad4893a796016226dc4db16cd17ce2f987170b2d12de25b86c50b2d223691982fb21dd222e5b28cdb0a02337a440ca9f15ce2c04ae68b0690f710842e8486b960e2c145698da715bd21a657f8533160d1c6ea65838f0e36165a431caf309462c0203ec10900f9215e38c96fc90a714640a148438d8e1b0c2cb451f9612147a416c71910571a74296482985f6)) (q (ReplayFast.packedGroup 6 0x10bc2168017297e01ec24d87850932569c239820901161dd478882ab07d200ac72a8291191228c4202886710e64ddc528830f16a5013e9e58a4f05cd005e006842f08ea005c512800d067e52fc027808f06ea11cc315862d01da325200bc0c5001a10bc00b8365091d048e09b932c81db021404080ed0246509415d82a714dd048e04280812de637840768123047215241ea818b28760afc2c482811c3e2b8a0c5c50b1162133c0d9852f00fe1dc44f24017a97e013c047800d09fa01c41b3835d07920ffc0a28043055624b40ab96f3010204dc00b82cf01da31944b684730a62339c0c5823128bd0ffe1b3800d06ba142c37494bf009e023c27e836506ea5bcc040808508e60ffc19e84cf0c5a06cc16f8ac287ff00341b386ef2e0a0d721b2d4bf009e02341ba9749123106ce1e4802901d606cc00b8548849735246598d470b7619741ff421b86064282027c04f018b1574006404f801a10bc027821b0f4e031419f824b103e1f1445186190c4e26bc3f442cf84721ba41ae833d1d760b3c3a083648437086cb79804f001a52fc062833f099610b4ba4892d026e22c423996bb13e24ca2265c21b1bc2082c027800d297e10b4ba4847309961bac37285af05f20b6c6f585890b2a19fc0f2852f284a1522062c21b01fa013c06284cd001a1bbc64480fd125a04dc23996bb133e298401f840510e21f7c36f44cd843603f4006804f018a1bbc265c74904360034216974904bf52fc48c421b8c5a086a125c74d08e5086e155821b067e092c6f586830cda0cfc006842d297e01ec24d84992b4e085c6b08b69099a12a44a0424ba97e013c006842d0556086c19f881f169e1d2210dc00d09fa52fc2398531150e307461b876d1871047607e80bc809f28941b3804f01fa03168d09025150a4692027c00d085a0d9c1558a2516b50036006804f0416092c062842b2de62fdc08e94651eca0a6c38787a901d2241c2fd87af047a0fa41d38acb0ab211dcb5d812903e50476062800d0b0e031410d804f05360a84a5f850719290316027800d049610ac022811d17a21ebc11e83e907221814b798bf7074e0ecc30e8157018a04a44ac40c58f5e16c4b798de115de25441f680c51bd5047631694bf009e0034125821b0b62023cb79825f192a03b408e8e2b14de26fc31b425fa97e086c64a800d049610ac02294bf0b62013c265821b2de62fdc094808f284a055c1ea829728fa097a265d43b06ba16246f586f884bf018c4d4829705065bcc12f885305c60f0437681f287ab03b4031829107764d8415f898b0efa211210dc00d0d96092c215804f043651947b295ed0995086e10d800d07aa161e3d382a10b0e11dc3a886f90f9e2d7a2c3c73d1611099625c826487ab013cb79800d049610ac5fb86cb07aa086c23b804f04960a6c1508507001a57b4a5a84090b125aec35286f906520fe2283d42505020eea10dc04f2de60034125842b17ee1b2c10d94651eca57b41eac12907a9086e316824b009e003421586cb0436132e1ea96f30dc10f568f691e1224247f48eb851d26e21fe210dc507049616c402796f3001a10ac5fb9749008a378403882410492018c2c3821b296a57b423485891bd62c2437c86f30a5a0cfc19487910996162c1ea95d302ae2b3a1ead6f31bc20e4414883d5131605140a1458b8b1646521eac88b07aa217442c87f327ce1ae44e989c902ce08bc0c246b9a40e0bf48cb4507849616c4006804f2de62964076811d137e141c7158a6f0c6f1f3c4fb88da8a0f092c2d8804f023a082c006842b14b21ae423480ed024608e4b798bf7008a378403181570a0e51f43e788db0c86262c1f686830c6d141e0ab948b29920a440e18507152a46ea35cc6b90c8627ba370cbf70251092e508824a854f0a0c014807f0a91092e370800d0d96092c8e5902d224247f401c85bd0b3e567a125c43108ea11cc006804f1bc20a9c12594910efa1f3c3a68d8127fd0a9e027800d00ca1b8404282a7136e2acc73c49f196d20d1c25184cc936f11ccb798ee71b021be43e786f31c561ebc1ae897518a62954550898a854f1e0c1538e9e8dbf1b7c81a830b206d267e8c882fd23d11b86218800d009e09041058063010a4d1c7c680ed002e5bcc9bf85cf114e1afc27b847508e6161c6c08af50c5627c2006c04f01fa52fc006808d2e92334448c930320ce4bfc370856092c34c5c17e924e925738dc96b400d809e28dc21580452e9224ac66891ed205a475c8f09121006e02541f7847f00ba14744b089b710fa2bbc093800c9257013c51b842b2e9252fc495891923d925868f091ed23ae11fc1b3899f235124ae4b0892a950b362caa286de829309146e8404f950a01140458785009e2a64046801d297e0aac588807b260643fc83392f325fe00d42b083ef012a203c40a87b50fba05240604a8594222a620decdad27ba06f42a445db951a176c5424b6ba9f25be25a6c49b0932569c10482171595269e3d786bf134d1dbe3b7827c96233344588812895332d342158045003a52fc045878514ee2c442ffc129153117ee2ff85fb10192d9e12f8f8c96bf12e41ae4b4d969a10c25adc0930cc70a443314b53a13a427c28e9078969f126403d4b4d87e252fc03d8b43883a2ce60948bb0965738dc5184b13829620ba4e6d4bf00f5177e4e690a687f3177c1fc45878b0e) (q (ReplayFast.packedGroup 6 0x124c3d48011002e0f547b284ef09a1005e040800d0b0e10c424987a9003a107c24883c5007a0f543d780170df10f561ea84308b0f02044e6803d001a519422c808f0e1e03f453f445588aa1522040ca110102097cb7980ef29362ce2283c3b113e10efeb2191628103141ca5f89cd010200f42188065083a022c02183be8b07286451a43bf877e04a418190a2877f46a48d683bf235d15de3418171143115768d091a322322b546c54507801a00f44e694bf010210c4032841f083a022c021801d0a0e1be444c86830a2338dc51c4507944a28ca271c18b14a5134614d8601120d020604695a7155500f601e823d0101133622f829a811f0e9cb1d4085adf2138201ec081010a0d5c3d783c5067e0034a5f8011007a13f404789cd09de36b4483862d09970a741b28c3d0e1630da13dc3c50d560b9c5b582ea8353351c0a0c65d0a4100f60408085007a02340088357001a2734277844f120e117c218403d94d202040428357297e273423e84ef2bda09ec377842f085a050414e803d19120fe451882e7080a06a4433887306ca052c84e83b720f10d965ea8a9f09522f4a13dc081010a0d5c4e684ef002200341b2842b04f50d964e68365086102160408085047b0f14b798de1047a341c12f4085810a27340408363001a0234ad3844d089e29a4008801d0996241c315884301c714340ba80e289970234ad38011001a10c413dc0450116017c24f85f908be241a0a4c1d30aed02160408085029207fe07787a8829329a404281ff085a0d8c006844d0a1a05d436480e2828329a41e280430906022c11d805f148a127c3ba945a810b07fc216836301020034a5f807b010a14343d480e928ca5bcc36484fb02822bbc1208148828313140a0845b04f637420ffc00d03fe0f562158a3683ff334421891fd205a475c22f84ca810352fc040808d03fe097a040c36706ba1afc19f800d00e20ffcb798081010a25d412f84511dee00a41ea84fd085a22bcad38f11067a0b7c6078c1d166a30cc1c989c287ab0ffcb79836704be3bdc006836507a9132e72791fe890f131477343ffa97e0b3a1eac43108be04a4574436588562d0a167cc37187212a455a42bf85c60cf20ffd5a7192906f6a5f837481f31a146b484b881c7569c26884fa811f17e42fe8806807b29b401e80392009013e32991fe802f138444c400d81c6003400b804f085e023c387845908e65044b5d8a2e811f038c00b804f001a10bca5f808f011a01c423a8473037a181427e8c3901f20e9c1d981ff16762c7c597839d168103e6ba4858301f107fe298833f2e9213f41d383b31caa5aec6a580f905aa07fc2858a1d0f422aa20c0ce372281038ea5f800d002e023c046804f2e9210bc071833f0e1e11643d5833f09fa266423a84731ffa0e9c302853128225aec538865d1a8e0b5450e84a30301038ea5f800d002e023c027842f09fa038c22c87ab08ea3ff41d3860509c629c2076ce3725dd038ea5f800d002e023c0278085085e13f423a847317a2181407187af03fe160c564854907225aec1d3895914e22bbc32e807f05d21bbc6a340e3a97e003400b808f011a013cba48bd101da10bc239853108ea181430e862b2de613f41b180e307220e9c1d9895914e2210c19e82d5143a128c50f8b330e162e6a0dec753280d03b6006842f08e611d400b804f28ca0214047808d048257b457781ff13b60ecc071404f801a10bc076804f002e0cfc23a8473055625ec3a686a11b0237ac3d7867f0379013e076800d085e123c0768011297e003400b808f011a13f4038804f09361264ad382090eea19041f48dad120e0e9c1da860514e2186c24b87a12d6e39d2153d4eb02ce058c71b8dc5259509460fe83091c6e0ecc94c404f81da29a4006842f002e023c046847508e60aac07c87af0dde0d5c316804f1a9503e631680f8823b38dc96f40f98d421fb2076d4bf002e023c04680ed067e03ac03d40ed802e023c04680ed001a10bc23a94bf001a005c047860514d210bc04683c509fa01ec24d8499042208243ba825107d236b41da83a701f21bbc1ab82e72c3229c207cc4990eea126c10483e9074e0ed41c88dad2b4e181413e8a7108e6125c30d85310a22287a047c08f001a10bc07c91f1205647248ef8039012a167c20288710fbe047418182ab214103e600b808f067e003421780f90e1e116423981b3a8225aec0c5c303060a42aa07cc017011e0cfc006842d01db2734075c49b01f21262047c00d085e023c8f8902b2392477c8d3859f0072101404a88710fbe0474006842f239240ac01c91f10b3e10144339359085a475407583630dde0aac3a440eb862603ac243911e81d7513419489e281270bec8c9408f801a10bc23a808f002e0034217842d01d61164148809281d7023c00b823d28ca0034216842f01d61ebc0ff86ef07d257b414880ed2d7611ca076ca311b16219c4399377138e2d4a075c00d011e10bc00b836301d611ccb5d80e281d70d8c00b808f0f525194042800d085a10bc239960708e63224518803f080a219c9bb80eb05221d4c5f68a5081d703a400f844301d60b7cb3540e3a8ca5bcc216850d1cfa038c3d48085003e26aca0389db01d50316187909e811f00342178475001a10b4217808f235a40948d291a3012646842d08e0d08fe219c43983b722325134331408f801a) (ReplayFast.packedGroup 6 0xbdc86340e3801a01040468363011e52fc7118ffd0116017c0318065016601c421884fd01c60f8c1f287e304461dd424f81fd02d62b649cf894901ba04549a788cb2cae28120b5c07b234d038e006804101160d8c7fe93a51c4624241d38ad9273e283c254821a811f02341b18a2504be008e00680410116018c02f8a69297e2aac15d828105260a3c1739363180e308c0118c14811b003406980e3001a0104008808b00c606f4047808d13721dcc1f240ab9e6a2752046c00d01c6023400e8a690082022c0de808f01b24e942188335297e018c1e4829901560f840b5832b054e53e4170838502b60d1c4138543070735ec28643478d4200742da89ad01ce01ec883830b21b10cd603182930c5618744218f29054e0b840c685d10eea1df44ec42a78d1a0bb2047c00d00820044534808b00c6038c0de83a7054e52fc046808f08610a9e39c957b1371023e0068041011606f41d9806300be0a3c15d83a7002200744cb8a69011a0f241ef808f168a05ac17696f90a9505ae006804102d6022a0dec3670379038e00680d307920034020801d002229a4045899700c6097c071833513721dcc3c183e5074e152a132cb1b1a861294687416b80c629aa071c265001a01040458a6901b24e94a5f805f00ca10c40b5832b047201ec24d844d01c508e68508309237105ae0068041011603649d280631ba208e2055c00d0082022c5348011079205ac1f487730eea3ca44e0838305da163c055426584be0034020808b00be0074008899714d20f2414783dd076a0ecc1d383df02d6291404794bf00c6017c15d806504ca1a8471b8cb284cb0bb469785890b1e2d14325425f86ce09465128908847301b428686748417265427b842d09f507fe27884e9086107f603d91b8838b4774893916f013e47a20dec00d0082022c031806106761e0c7448aac8293052459d41b78f0e1de437a41b39676311c6258b9f18861e541128b128293052458f418ba19a0bec90b4149965e50845a0410d8b42157a083d49f276903fe1a18c0881d30c2401e408f878a0f741d381b6807b0bec8c540179c6e46ca006c03d085e52fc01e8017001a5bcc047842b01d23d1c77940e98dc23342006c017011e00f4022800d297e00740088a69011610bc031805f081203a42688a6f1872370c0948f4681d306f400bc017085e00f200bc03d002e40ac04791f3085647c42d091d50b7647b49ef8cd110221b2c46f408f807a117c006403d807a062c3d480e928ca023c0d940e783fa186c0a58a9305922e4a01ec03d14d2023c0c58017297e24b471b8f4904a243a2047c18b002e003407380fd28ca118c04740e781ce005c5348011003a062c19f800d08c6052471b830321d1039e073818b001a118ca3280fd002e023e71b92db20ba4b642d094ab298a07148be808f2531039e01e808d086213f40c58017001a52fc03880ff0c5a38dc96d92cb20ba16842b085bb01ce203c408895710e61eec2eb861b054e125a07fc08d086213f453483cd087a0a8c49684631c6e4b6c9658ed520ba4b6487485a12d9a15842dd8af1038252ac32d8651101e205408680ff10e61f7406080070122106c46781071c52059c59d41b389a200320c5c18b007a005c0468a250d96039a0c5c03d002e123c1b386cb011a005c073ce3725b64b2c82e85a10b7635da040c2fd248d00f61f88017802e00f400680e7010208e401e80170102082cb79842b04ca06ca040c01708560034a5f8011010201ec22f95a709a1039e0738017007a0034a5f845f268630e2073c017085600f4073818b04be07fc132c8af144a1e0c3ba95f484bf062c07396f30416005c01e800d036608e6a328459011e13320d9d4bf144a13bc031842f0812115c37c941b04ca1e9c35285890d0622c4a1d418b802e10ac01e800d08be2c82073c017008a10ac01e800d297e022c217805f08be2ba4668807b08ae127a040c017007a10ac022808b00c6017c030842f297e289459284570762127c1a384a71281005e11c818b0366005c3d480e928ca003426887a901d200f476b877108b207fc3d5870f2de6378400694bf00e217d42318979074e18ac9da8973273e19744cc8a0f2bf2240441d8539221d005e0d9818b0472005c008801d011a00f427e800d297e01ecad3844f1c463ff426886050c5608f413e87af0fd20f9407383a7134e0204538423d86a2186c59e41b3847206cc0ff803d297e062c71b926b1dda23ba0d9c239047a27320c5c239031607fc1ff4149878a120c11d81492845062e01e823904be27343878459031606cc23d418b802e08e412f89cd0f5203a401e8ed70ee200343d5870f1bc2118cb2689790a1a1a84262892d0315097e11c803d001a468481291ad0072167c20288710fbe273407e946508b2023c1df4239802e13f401e800d297e01c41ff820b1bc25bcc1ea808d04be341cad388af04723194a728d6119ce15744b685070e124f1c385455d8c5a0a6c15083af2c75141e4b68709184d1156b5d82a087ab0ffc12f8017007a141c512820b2de637846838239001a10b4ad388af02ae1e0c2fc8645103e35844d7844d08aa0f5423d450787fe097c00b803d085a11f4ad388af1e221572277c50714490efe1df902487ab062c2d785770b2d039eaf794b50b12039c6f54081928212a424b40179422161c040800d0862)))) (q (q (ReplayFast.packedGroup 6 0x152a096d1bf1f6a46d40968dfc8ca332f41cc8bc0865b0484196843b0dde194207bc49b093203dc645454b886a51cc9f885cf28ae4d1c28c8dd2865b0cb421d854b04de33ac33ac25304ae10d43ea83608a970d9c55588df0afa14663ea843489b350ccb1b85890cf90cb659582970876055c0f1831503a607642a5826f0492086403584730a321364196890c89b309bc1248219086a107c26c45198c56092410c801d28e6094c12b8361031a293437888b30a31136626c87788a970a5c21d8157075a0c540f183672be21bc448393b5026e152c37a86750869241e1678440920338dc4d848df886a142c46f48ff9c6e4712477ce3723a50cb6035832d147d237e532868b0b120e1a19ec35d14ca0cf21fad1c923e23ee41fa911e91b738dc81448d1a37e3ed48d983f52235233e1b388cb84a609ba131c26706b2098a457cadd1ace25bc1b048a78d8606323a5c2bb0422085c3a5484b842208240f342bf90960afa37ec6fd04cd1366137835909b1206638d8899113e206466f94c31a45228e5bb8a9116da243c5c8489f8e36226440c8cdf1a460b2c5804819a292206244cccf315fe33744878d1c90332d845b2881916f521c612b8255031a532c4d4486984de0d9a42bc2bd0d160aec3c1877d01ea04dc5704853987a30dc61c8ab5183a5c1c5ce4845ae5e007241dc0f526c1209e71b91cc8ff30c540ac8997026e0cf215fc68b0576085c15f80f481db0c2c076407780ee091a251c4a309522b9229bc5390a6e34e46748d01121e2c3a3f6c4a719ad1f8e71b90e88fb7176c5b984a717151eae25485be8e9b09943498af883670c640d940f381e62772330c6611c6e1d323d4c4a315391e1e03f82e68c831904ba7412b83b60754095478586120c2c8784779883a1432058c0b113291dbe77291428e1f143438785488ea71d04384474da43a0bf495147418e361a4c6718d29160a243c67c473997aa2f0454f890f1791149638885248e3733946958cfb121e2c1a387c62b09d6108442b818c8e1338dc951421f843e098a37ad39b1afd1bceaeb8ce50726332a372c9e9186d039e2c880e727a251e441e46b999be1ae41c99521198d1b863b98684872b0e5466f46dfa73201b2364c1ab0a511ae666f839f17a51a363898558804f30dc0138c1c8d0b1dec3c184b68cf338dc972467588e6124469d466982720cd430146638c3a108456d83fb031918de31b88d08cc30bd4185865b9c6e48d2328c62d0d41190618597508c6f0c2c17a92548c4f189c314c30b05ea4942313d2c305fa488230dca731546129c5e546198ef61e0c3c384b68c1b349c301cca91a26331c1548d1a854f0a9c35845ff968e31ba1cbc397174d14be38c852e8bfb114c6b685968beb1f6c2dac10f02223e222cfd0272372042c7da454b826e152a2afc55f0cd1163e92e91331fae0fd4931458b98420e846254587957e2ae43858a9285df08d41774583a00a042c850439d95722a4c55f839d155d15de5588ab90c522afa08fc8ff023d157e9c48d688abb272c1db4543af1a248454d4541842e279a283c869160113c63bd85d089df302c1cd8c2689d3089c54544d1846a08ac53c44cd81ae0132265c60d048d131671b925c87cb0f9490843e3a65e0f8c18291c2892f3e1c54091a68677210c19d44838b7a58e2071c0e3087111661788159026e490a1ffc30b24bd0fd62de867881ff03fc59f8345165903fe1a880fe87cb0bf494443e3a65e467a0d9ca0503650e264d6849885170e241c5828b0cc10f561fa8a20877f0bec90e43958742349a1a3d24d05f6442219ac9c90a02039a17bd01705f640fa09ec27d027a0c3c95491792562027c89e42a78616315a13ec395177e32f20b4cae702d2337a132c26504fa2c5c2538d0a84fb128c2548afa84f70594652425fa0720bf4832424ba5e208f617e923283fb410483b40e58a1636da063c0c700510066752801901c907762858bf683af4b7c17e922a837b4bac17e922e827b422483e90d5013e435a09ccd2727de3462097d2a3061e434a089c649256d039e68c85331a2102ae9bf88a6804707740eb812a801b00340698022811b1be435e8765027a0fb2045c1ad0e35018632992048047044c046800d008201c4534808b00ca017c09c842f0a1652fc01187af1b5a120c03087af1b5a269c0558e2307ca0a3c14a82bb01ce3cd45d08c41167a311c6038c4f068604ba055c7af1b5a269c1e284fd0d960cfc37781bd1a9609ec355849b2b4e1df4232846701ce34f405541bd878a092c13d86ab09361df42328d3d099501863d78dad14d2120c4d394bf00c105ae32990a880c305ac377974b146a0b3c10d4023801a01045348b71297e06f4089800d0082022c030808d0762008c53484e32e96160a011c0230a822cc20dec139011a1bbca5f837502d70b3c3a44139801a0104045808d297e01940308bf70272118423687850bfe04a444f4139801a010404580650861045660e82cf004e30da089c00d0082018c09c40e382263e32027d1ed009e47f2046c08d01a60032046c08d085e003407194bf08da334444f40e3811a10bc0068041011652fc230878514ed023e3c18602811b003406980e3001a0104045808f011a0d8c7fe93a5297e017c031806500e204541f287e30eea127c3b74115851e0a5415d827d01ce08f483d9087219e) (q (ReplayFast.packedGroup 6 0x6b42f88783001e0034134862b01a62b6c26380f481a706b42e3800f0be20194206811301e2147c00e818d001e003431686a106b60f84149829501b2505c06943e1801e00341ac835b0d2218b40388605067e11cc29883e11762222c7528139035e2ecc1d0899081a733ac06945238d3a14ba28fc1ad001e0194089800f001a1f3c05f806d176103d60438a57050603d20d6c00f011206b218ec07b07e10c5e01480f3127106b60d683170c5a1bb418e43e194fa2b046368c1f158d0c766f584e1063338dc2f4414982922bb218bc00f001a021c0d6835906b609a400e862b0c3a26fc18c859f0c3a18ac15e8281062e0a442c482e90cc10c660d6800f001a021c1ad82690632003c4968ceb026e240218cc2bd0afe0a4409b8660835b18b435081ac862f15fc263854285d70c6428f82c91ed506b6007800d0a460c5c043801d00ca18b418e829d035a01b47b5841d05d62dbc3a68b0118f60b2447742eb878a0a9c6a583df0cc506b61aa83c50eba07cc49581ad02960fec1b283df07c2036433241ad8eba07cc0a582e905d606b41d382a706ca13b46d682931e110c760078157062a24b41d98dad026e4cd418e4523862e003c006808704d2148c2cfcceb1655148e1b0801d0ff21b1c4534317801e003413482bd05260a4400e83170502021c2bf862d0b3e148c1aa87730c56131c2a1806d0b1216dc51482e90c51167e007800d04d20b0415e82910502021c2bf9567003a18141b08c530a86172c3fc957904fa1d4a2c3ce37239d155687682fb2461035e324801f01ad079e2aa81e681af1df4322829701ae126c5a682e501e513ae04387171bee0a0c52b44e7843217a472c8e6113fa170a044c0890019128e566869304b32a5c12c44238d16532c07a43839fe20bf47e2431992b65de42f98b50836717d42cf41898d42189a0c0d63b169904ae095850c8293128c575412ba86a0d82078c4910c95035e00f963b015e28f2052c43312be0e1a026d6470ab20ae44ff400fae5e0134167800e80df1de403d400f809a003c06b83b3074e0ed40ab8149173a052c3f1404d801e035c42283b307ba0f7c1488295078a0d541ad826f086a10ec37a806f0b9e0e1ca3987e109d6139c0ab80a5009a18ac0c084730b3203c452540d7ae5e04ac06c800f0876062406b86ef02ae0b3c15340d781b20624316801f067e1e1c21d84fd01b202cc316858701ae2cfc6288ba30cee312206bc43501b2119c06b846f0c5618b430289570706108c59d8b9f036608940a589ed0631108e349843b09fa08d456b87690dca1cba1c1c62d01b202cc5a08c4b174a1b943fa4189887610d4316835b02ae1a842dc82a6825718b4007833f02560e0c21a843b081a13f421186d10f5e0d6c2858dad07d2088c3ea870b173a2df40a58d3f03121fbc4558869074a16d484c4869996e534c699470b89520d9414e870b1a551f565808365053a1c2c5834423870610ec21a812b0c5a007c00783c5067e1e1cabc823b01921434211804d13351e3625484a519850c6661f83191d011e1e21d84fd086a1a84286841d15f209943a68365074a5bb48e18fed02222c022dcc62d0d42143420e82650e9a0a741b2814b074a43920c0c50d08420634273862d08c615247208180870716e409583828b0f161c53d438388761bbc15341079cfa041c1c144b78f1a12da3b8c6cd1bee0b9a38bc68b1bee03d607a82ba8e1f0ad44d445b9825618b435082a689db08ec33241818d421c3c3c385488257003c09584ed052e11cc05784350b7206044be45b98a1a10ea276c7af06db36b40ab418186da055a095c62d003e003c1e284350876055c6d6823b03aa0c543b987710f5e0024350850d09ce13b4210841d0256063407d868f29f25a84ab9802b06aa0ca403d8181156a16e42cf830b23e916e62fa85b906163fea2dcc10920d64174837859d0b711bd61aa89308ceb47bc83481091fe917ce27f85051695150e9f982c087eb2b442a1432d82ae110a106cdf70319034e13e8016801f5cbc00740a98486095c15a820c801f034c2fb829305220cfc31680a9001e10ec27e832d0d9610d42e3869f0c962aac7c6849108e60fd446885310b1602ec61184a915610cb6054800f0876034c2fb8b270869003e05480d30522090c15a864904de01ec21d886911661bbc0078675054d02a621a843b0c5a034c12186f5015258f4b1d862b065a1bc43748807279a17cc20f96b081531bd421a843b0c5a034c149829104860cb436586f10d3e2aac7c683f500f6107c410818d042202a411b966a8d3f1f54137432d86ce1ecc31580d30bee0a4c148824304de58842e7878f2c3e1a7c0c688fd0e2e0cb4b3547d586b2587a37ac43b09fa10d431680d305220cfc14086f50c561f541b388df2ace01ec56148df8dde4fc416786408fab0f2c21d826f04a6095ca2383610de20fec37786608deb034c31686f5052611cc9bf8281079610ec27e843505220cfc3ea82c100f60d9c365850b100e0fd49f9940f0a8a28042fa85768fab10d421d94570a160d9a37ad37f086a10ec13794570a163de233ec35d017204a2196c3150885034e19680d901a519d61b3835d0dd21fe22a5c3292c8d034e19682950c5a034c2a583d504de0d9c365837511a1152e21d832d0c5a0a542a584351f1a1e3cb0f835902ae1a84221454b8cea) (ReplayFast.packedGroup 6 0x6344ef83bb10e2532c15c80c684c302e41b3421f843e2f6207bd37f1f1a03da10fd1f50e5647ba106d055258e4ab42d586fa80cf126424d80672e3d02e6130800f0c3a18b422f80af0b620a9414895a5081609bc21780b9148e1d240e2820d0da634a458284a91a4902e61378071067e0d8405c82bf043d0a96007846908da02bcac182a503860d943a442a5801e11b4130840b0c3a16c414b95a5003a09bc1b08ceb10860a0c07a89972eb20b8c533426184c20d841298cea84c302bc99c83f884bb140c35781670bda139212cc30f20f1087e12c8acd14fa128c56387930a064c1c28a918522ba4be498b865d045a0a92106d1e5224645b404f91d883572a9412e954a82ab00ec01b9010827b043ca5d412d9f7a042c81740ed9a9e15da057c0af001a003c02585b10c3a18b422f846d08d200740ab80ed137e04b40e983ad06ba17740ac85290ff2006c09b80e308521bc410f937f027904b600785b108d202bc236845f02ae012c076800d003a04b4214850b03565a840aa41abac6e06ac26c4155a676126c09ec37500f604f2096c00f0b6202bc22f861d009603b400e89bf001a0d742ee80e30ff103b61b380af801e012cb50800f0bba03b41c8861d0c5a11b422f804b08d2051400e85b10c0a0cfc0ab8159075a1b240e981d9003604cc057842f085209bc12482190afe04b41ac850b02aa569cb8f849882ab164438d88990c0606bc130412d84de092410c801d067e15fc67586f10dd2142c9bf82210dfe227c13287450a0e176c5058590815f003c0258159003603b42d885dd05221874236845f003a04b4675815504d210ac1f083610f9e2c244df86bb015d055621c826f0d3e587c9cc806d1a9e2f12096d37f10ae09a412b84390b2e06b421340ed801e012c2ee96a1041a1874316800f08da117c23485b1028a007419f8157062a1b2499d933f2ce203b42178429025a15fc24d850b0b2204f41d0826481db055c0258159026a4cec18a831704de10ac076815509ea59ac0368b0907150c5e13484390b9e165c0d6945726fe2084b35877d05c9083630e862d001e11b422f84690b621774106423784aa1c3a106c20d04de055c99d8ceb01db268c07682c0841b092410c8269052e012c00e81570d924cec99f820d085215fc3658ceb05021bcc2fa850710a9083613484390b9e165c0d6945726fe208434f80be835b1b042c64155a32a44848eb91fb23ee40b48f0805d0d5104f67dc91d523de464c8ef902b23d600c402a8406825b27cc096412b8432391410a8e50807b00f484c40e78f9e1aea06bc68b057608441c740d384fa0a041fa40c38d8a0632057c51f0319003e007800d0c5a02bc06180d6815f003c00680d3015e035c1ad80bf165602bc06b877506d9034e007800d015e191c0078089003a063406982690c5613ac06b835b0a1a10c206bc00f001a003c06b80af01ce04ac3158089003a034c31680870a861bbc1b088af2b26265c6dc96f881af003c00680d7001e02bc073862b0112167c3e080830efa022400e831514ae226c0768135135a25e2095c2691e21035e073862b015e003c04480d3067e14c4237843109fa0034041808719d60fc409580d7151104aeb5d8b2a81cf034c31680e70d421bbc21840f18de62062073c0e7001e003413480f50042021c041862b015e022400e86430c92191c2f8877d0f06034c316851f01e2119c2cc8d6909922932078c47305260a5406c94cb04fa04f435840ed8efa1e0c28f40e781a610c4007862b015e022400e8643001a09a4275865701a610c427e800f001a09a407a862b015e022400e864308c601fc2378531004213ac324877d0f0618b419f850d02aa0d64586851f01ce2a243a440e78c0a039c1c8889f04ca05a477f860281cf0a9c290865d01d902be0078089003a034c2a1800d04d204ac1ad80af019a0832057c00f0a8604ac078800d06aa0d6c0738087010609a404480d30c5a02bc1ef83a7078a15644a1801d0a1a06b418b814187f2351c0a08d4a815f022400e8473052e02bc106ca570a1a06b643d820c81e304ac073800f001a021c041846f01e20ecc27640f1801e150c316800d02560d6c043808304d2022400e80f08257039c0078543001a021c04182690c3a18ac044801d01a604ac37786bb031a06b427884c708e6130c3788237052e58ec057963d2ace1d0c40341ad801e022400e80d30a860034134812b0d76063437780e7010e020c315862d08c6139c2a481ad098f0a4426341ad835a167a273c6ef0d96007438c807f100e26a467584e68257003c044801d01a6150c00682690c5618741b088430ba204ac0c644f18526131e15e859e8987084424f859881e3118c315850d0a9221ec0c684c30a45039e0078543001a021c044801d01ce0d6c0ab8dad2bee0c543b980f081cf05140078543001a021c041826909fa18743158089003a034c3168071067e131c4df850b0dde0d6435d81572d4257dc18a818d01b2069434787150b6a13c424f95a7267633ac1c888270b22272407389808b6b5aec33044c7801e003404382690c3a18ac044801d098d13c6239897909e229322bfc7b30a1a1a1427d454381a610c228fc043125a57dc09b868e898f0d841f0c8430ff106b615e82c10526212a089c0f3093d03b607689f50e1103c6105850c81a7003c216800f0112))) (q (ReplayFast.packedGroup 6 0x6631280090b5e181400e833f001e117c1f6846d05b61a846f5896503e211a420586ef0cfe1a0c38380ed06b60d6414b81db2b4a13cc07b8159062a0b94b388b4d101a18bc0db8ea5003219a48de92b50cba4b1200cca07003203c20dbc6f3036d03deac181e71d4a0f541be8a630cba070c07b41e79a9a06da0edc6ed0dde0924134897108720ad434f41d5ab06070c13e80f7904646f2076c625001e002400e84690d421bbc22f85af1bd61a0c376840b05b611b414b80f703aa03b41f0835c81db00242d78625001e11b423486a10dde1bb46f5868308be0a5c07b81d505b6560c006833f0cfa03b20eac6a105b600746d483e902ae081c09186e5068d03de12480f70b9225c2004c6250011025e1ce8a01012e46f20dbca29257e16f489d41b382124042096c67506da04b204bc0971fcd02e60ac95f7062d002600480b8812f042482a40098c4a0024007809f0b6211b422f8da90f5e055c1f48297041217dc00e89510852126c0d182a68013034c00e838b0c7e025c37c81690df20c540ab881f0f8a002400e80d908e64cec13a8339052e020c043889b093e0874b58409786ea0f8a004c0d302ae1be40f3800d03aa06dc234843503b6002428585452c6e118c237863f062a025c50c80af892e2ad204bc2970df2003421a850b003a18ac30e87e90f8a26fc1c5863f071e025c2c482e1084e4dfcb354097803a063404b80af29f606ca1c7c68f16ce213a0f3c6f9103e06dc0ab846308de076c0ea827504da0ce414b80830932079c15987fa8717188430b89bf0f590d1e0948346870b118c29785488557488c1789260822b286427e811484b337ac341884f143211a412c86f30e4909660ab82ab03b6075412c8434832716840c9437da1b20bec90f43639ee60bc491040678ebe019a045c02501150cee1d58ea2866305bc243431d81125cba171c2450f1109663c589a482330e9408c423b87de27420d2c7af1265048e285833081870e8439840b981720034061812308da10ea091c0c301720034083ccd11a9e2ad205cc2e3020e055c061801d017211b414b861d081616c406980c508860d5403693cb00b210ac21086f5031a0a0c343895e8173041c0ab80b901a5041e171846d034a07bc061840b003a17740ac801b026e048c11d810706c24e6412c4107820e07ba12cc06d0c4d068e29081a310c5069612c8469001e069212cc259010e02e408380d284b311bc14b80b90c5a11a4061801d04b209ac0c6831d08661eccb10806d265a10742e483fa863b353c5418f728577150419d4259886a173c13741ed8bb629d45b141b395560c72058c20f042e02c20d5ca730c3612a453987a90c35068e25481a2834b508c0ab80d2824706940f6410782460562061c2bb085206ac22f8469003a143406180d306c6110c083850c83570aec214801d0a1a06ac061d69f0bba04cc6fb80c309f506ae15d850d08be102c214842f08da06cc0d5825886db04440878f8e835718ac30e801d06aa0f1414b826f088606ac3b88eaf29f20e1445a85c9096d09660b482ba83670aec217809f08d2560c236862d09fa096411181b2862f04cc27d42bb8c5a003c15d82e3062e28945f68116867310b413a40c1ad520302171c2bb001e0b8c18bd42302ad0b8e15d82e30c5a1ecc00783e3265a071409b811709461d341e596330c921aaa171c00f0446031c1f142bf92924e7c1648ad88577003c06942b98a820ce2152c23109a109862c486c302e1096667589f8822f38dc93740c98192045a069c0d314821ee2111ca252c662d5210fc7730c3107160e283050801083658a81a983523c2a0e2c3ff080106a636b86db261d05a6217827481a70c0c180830521c9031e6768acc818b187c35640af883e191424c409f801e18b422f80d305220984057860508d2087c0d480c702d20eb416781e907f2152c0e2830f018a096484e809f210907a6215869e82d306a430280af01a60a44316800f08be0e44234821f07760da4a4f816903d209920b4c47d06ca05a42838e030f56346a0b4d16b122e478a063c1a90c0a02bc06982910c5a003c22f839108d2087c19f947307f20b5406383ad276a1b2444c81690a425a1c42c884d279e2b7c3c68cc6818f02bc06981a9052218b4007845f08d20fe420585b107760a9421180c706b907a61b2889902d2083438f94f2818f007411f80c68353181405780d3052218b4007845f08d2087c2058ceb28e60ae41d681e9276a06a20f4c62d001e102c30280af04c2034c148845f08d2087c15c8ceb0b62007430e89bf052a1b2415f8375072233aca398265067e0d641be81e90446082415d826905c6141c088810f1f060c3c7c842e391321e640b442bf803a0dd4148874b04ae031c0c6820912161a3a15cc0d3052233ac007846908be02bc00e85b107760dd411f80c70845087e3a4839119d651cc10f83ad1a964ed4364889e843f0e441dd949f28e63114106c7390a6e1c6a069c00f015e0ae4ac1846d0c5a034c0e18365043d034e007846d015e0ae4ac1862d067e034c27e842f0365034e007861d04c200742d8837512a218b4007846d052e02bc15c958301a6117c130860506b233aca7d937f054e110c132820d2afe14dc28387ab0c350ae6234800e843f087c8dc42a586520b8434541b387aa06cc44040c78c5a0a4414a825704aa) (q (ReplayFast.packedGroup 6 0x3c03d407fa8e61fa43e2881f0d4e25e441d84c908b501a6004829508e61874315801d0c4a003c017806701ee165c148947300b209d404380692d761a0c03dc1a30cd901a614a8473052251cc312800f103e20ec03f854903c601a2033c02f00120164312800f04ea021c041826d052a0a4400e806700f6032437c84310b121a04b0f9399078239e405694a680f71894315806708c600bc0048059001e09b4124821904ea021c041861d00f61bac2408965010a099c22883c080f700744df81a50f8a33ac2718909104e0fc40ab83152d4257dc6bf8a2b0a0e2da425484da80cf002414a8473005e0164312800f04ea021c041801d0c56187413682912d76019c03bc48112ca1a0c055826680cf00740d28ceb09c501663508009052a00bc033807b012e568c02c80a508be0a4403b903525aa45bc8f48c9f006e222440b88c3241501de182902522c6468c8d285ab006e11fc03b40a5a3da40ac8fa91a723aa16ac01b86d7048e20443dd8e8f23e10166004802f00ce025cad1862508be0a5414883910c0a016405280af01d6068a052c0a50a1e49f2052c0c701d61d3202cc009005e019c04b95a300f6189402c80af074e038c182806d014a0bc492540e3860a4c1a02cd28107ca28bc2ee805900d9025e04b806711de0c1448440c981da063204bc07b00ce189400482910c0a025c06480af07660e9c182867901c651cc15f8f6705d5038e0d58af904ca255c1a887db03da176c2b1855b0279032604b807b00ce045c0338009005e3dcc3128291003a1874315874d28e60bac7b3841d043e04546dc80872da9025e033848f060a047203dc02f00ce05a4064890911de01ec04b8a1b19c5032603d8009005e019c0b4862505220e4430280c7015e045a063c4a328e61d02057c223018d025e36a858680f7019c00483a7076600bc19c8625052a0a44286830d00f651cc0ab84e3057e28bc14e886b06ca052c087900880f7055c03440678d42019c312800f08be00240178291013e0ecc1d3815700f6569404b806d1ed602946a5961907f102969da8058812f291cbb981a328e6257203dc0670c4a027c00483b3005e055c1ef83dd06aa0e9c1e2829104d2013421c86f528e60502033c6a10c4a003c004802f085e09bc12482190852117c04f83b3074e0d541ee83df00ce01340ab814080df4c1c182928080d3068c517402f801a00bc0048625052a0a4400e806907660ee4037861d0c56025c03d843b08ae0fb422f84690816038c15e82bb155628640d38497157101ee04b801d0c5601bc30e89bf00d200241dc83b3005e189414a829112ca12040578683143222c40b8837502da51cc28c807b2d3e086a04bc01d0c5601bc30e89bf00d200241d9802f0c4a0a5414880af14320dd4271809708be102cb5082b8812f0b3c1f8406f801201a41d683b9076600bc14a8605144a125c05240698c5a01a4312885280d301bc0178009052a181400e83a70f5e4f7403482050c3a18ac3f4896505f204a41c2812c80df00bc004829500de2894057406f812e1a84037409780120a54083406f8c0a002414a802f074e13f41ce849701fe01bc214830d125d01be0048295005e18141d384fd073a125c312843500de0c1404b40a5957e2abc53d8abd15621a4c38280c2805f189400c8009014a117c00682950522007406483b3005e027c1ae8f7d0dce0fb49cc840b087212042a0868306790326312801900120294006829508d2032455a412d873a0326372812c814b0ed43a7809e812f3fec837810923e90066312800e801318b400c86250012032404b845f26fe37ac34181a32651025e04b81b7003218fc00e80c92c660f2c31280090b5e03dc13a826d0106021c30e818d137e1a0433f86830516070c14b8283056a082c2b280a5043a1bcc1b1888b098a0e3419a82aa838703640ab827d007a0df439287bd14c5032606480970032002400e827504da021c0e1825b031a0c543b541c384ea020c136896504cd06de3508008834f46ac8d4855b234d032604b80190c4a00242d7801d0192117c1f682db0d4237ac4b2846d08d218fc33f86830e0e0a5c13a81c314ae39ac67581d48193025c00c8625001216bc16d86a11bd6259431f8683034e09d413680870dfa25cc3b58207019a39ac064827d19d600f20d3c09700121a8416d801d0b5e07c44b28deb0c4a0064375827504da0ce404180870492099c10c876b1b72079208ac26b2c3e10ca055c6bf0571029623180aa812f06dc00c8625001216bc00e800d05b60be43508deb12ca07c431f8683012e117c234846d08161c1c9bf8297050628ac50c84970a0e01ec9414097801237ac33f81b70d06244c312800d0032025c0ab80d9052e10ec35081451bd61a0c33f863f0d9600341e584fd0a16159432482b5109e01ec50c81150b1e2cc4277858b2c6a069a04bc00905b600742d781f112ca37ac00681b7099a025c0ed8293019a02920edc00d0c4a00242668deb036e1a0c00c86a10c7e0b6c00e85af03e20a5c1418a2b14320dd451a4097801a00244b286a1036e025c1498518812f006400486a1036e0f2c6f5867f0aca192427e8683122618fc3028297056a0964ac1809683870084172828c836f006431280090d4237ac31f868304c22aac50c919f05ea462207bc25704d9025e00686e5012d03b613685cf0861) (ReplayFast.packedGroup 6 0x3b221aed0d921be0c64869842f21ba156c21590d50432438c3298e4f1b1e402c4718461113a170486b40cba6da4d640654319807e38f440a886f0432100c871430788fe4352132c0250011086610c80090112360a10cce3721a5084e025804708f5069e2d385a1241104aea5f812b043209241e583c5034e09bc0448cea834f52fc09583cb078a3252095c35d02560994730412b8f820c1c6c880371cb2230c4078873034e38ec18c821904920f241e285b32c1e5b4c1af82132b4a04aa132caf704c90c1e10c8e590f8236443658222834f0f1c1e482f11c7237e41788e3915ee0c1c6e341218242069a183c3071cc1006600c82a086bb371c1ae8d5d061e39821aec2fb1c71087e24a847680fb01f43e8863a82a3087c501400b801605421a7c66715750d1e21488d8867b40f40bf8f8484f7059c13d40fb8b3603ea11dc47f0bca08ea19cc5bb1d1e043446e80011e2901e602a8078865f022421d422b86b2003203fc22b00fd0cae37a827481530f2c05443178d720e52186c69f04e90a5e1e389d6809b592402640e9872203a2090c2a102420a5a17cc805021219da175c04b26a50b96467836082430224149812085c318d417142c7845e0e7c78c83a8857f00244c242bb8ca61a22146c5a10b5a4b6a0f6c30f25dd035676080d5203644540f68faf0b4210ac217808921ee441c8868009222e03ec14642ab91ba21cc9b340fb8ca611fc70482ab11d103560f68faf01aa43f4215808921ee002407d911681ab117c06a91168573022400440d5a22a441c0f68faf1c9e10ac87b4079812a00b408580d500f107b6855911503da406c2369117220e37f440987b71c120a320f6d11501660ae488b807103d90ae620990f70caa166c084802d142a43f4883845d08524444886855b0ae10aae2dd88750f76225c20a85d309fe12aa07dc5e5222a441c2428e4680b7015401880fb048e3ecc191805b045a203c3cd8e812e2d0a562d0865305234e0c48a428d88c243f2145c2f1000903569bb887300aa11fc06a8418815f265405742838b7e51ea13ec7591a4509ae06682e283771dcc3bd87830375099617e8e3884c358fc146425b863a002212cc2fb204504d6580948315cd003e09a800e849f00dc70c93de844700dc207420b826e260cab942098dc213ca0f2c6d32c010016104803f006e48d4821800508da496a002c20924b2168400291310b7a492c32985d711c21edc01b9043007e48d492c924b1c120792104c005226249642de924b233a079e25a860a83b704447d94005a4b21684104800524b6079c8ce924b021e076a002c1e7233a496432d820b2476492c0878f31208600140f2420b8cb6492c0f3919d022210ac7ea4209abca48d20f3c65b233a4964a5f81e71faa37f4b978813106e492c32e82d105a60a8c1e68cea83cf079ca5f9259233a022421782692496494490d86f90cba1b6c58c41e7a97e467492c82091faa02240f38aba8413467492c8dfd278a204c91d88371f1a492c151865d05a1016e2d0805b1bf908162d0805b28b102e605c892e83e31f7447541ed824200220f4c0071f65079e32e924a83cb118491f41db88da410a0ead3df122a20442b9966083a7179c6ff41c38ce626320ddc15b0aca54dc0f841b7aa6e1a8c0f88681140506be2ff834f069a2d420d5c1af07b5069e00482a0825f1e14097405380a603ea0d2c5a70995063601b96131c1d05c6377959682a737cca8d8d8482934f2cae7957e828725acaff4025a97200340904015802a00940ac4141858e2ca445e413d84d2003209cc15b0656156207dc0312c55017e02f80fa81ff03fc8a592f681070844041412daace192419740d181a2055a091c3b3054103ce3d380f30d1a1f4a030c65d00c1047644e84b0822f171c630411580d21bda083c65d263503fe2dd85c522b103de2de824e81e71dd43be875681e3169c2d240ed9e825562071c49d0df1035e2d986ed0bf61ec2064c1bb24b60bec88b40c78b5a4fe2019c57d006502c6388942e815f087c27d40ad85ea0c2c7ea40ab9ff60bf47e540a59fa60bf4800409fa63e0bf492b40979fa23ffa043d31d05fa494a042caa70e52289a041c217028603ca03fc22509d101ee3cb856c80ef16b42d091ce80d336dc449406785ea425202cc2532acd00be0a48cd909521fb2007c1d302a50026316802f00120a5414883910c0a007402c800f00ce09d413681692b46020c04386f92836115c234950508be20ac24c806901ee58cc9b08209042e56f45fb8871031a0eec34181b9034601dc4458ea5035e01ec26d8341069a228c71a8b5880f7411c8d3928505962ada03bc9b5144501a6004802f001e019c02c816908be007437c8275010e020c1368295052201da033c00f0b6200bc02c8009052a0a44302801d067e0d6c312845f013e1bb41f686ef0c3a12044b2867f0d06019c234840b0a4e0f2ca3984e10c5e01a41c3843904d2035c0d180f080d302c40914067805e01641ad801d0012003c312809f09021bbc1f686ed0d22117c1ac833f05220e4430281e90eca10e4041808704d211a44f58ceb148e222c75281af2926216c4818067010a126c07994cb027219a439b406784322a3c726400f805e0164004829505220074312861d0c56003c13a8083010e019ca3980f70b2e01a4231859900fe0be43418a4d062a))))) (q (q (q (ReplayFast.packedGroup 6 0x38dc8e88f31238904b634182ed00421d4409f812d04c235a4a39820284c31a0c17480e906660af4101caab07e104b6122868305d21d4409f82ed004203e43a3873d025a0fc405f80e902720ccc13640f98e8e1cf425c89b301f104b6aa6812d1ad204e2081c4fd0dbd036e15180db0c8500ce1b380332aa900e601c8102840300e440141f78072080a0fac0390f91076e01c8924839f00e446b40e98e8e1cf40ad4067807e00ec84d403d807a03a403341af85c628aa0bdc2b304c100e601c94a911b100e601c896712a63be443981ae807300e44a98ef908da118443b893f039e24f201cce37007103be9c89614807307d44a3896703ee05ec077894f038200e42d985530a9e15442a6840b179626745ef8bdb089a27b473140ef8aa6153467a845d007216cc6de949d083a03bc24c8eaf003a1a044d6417b837208044698265129e10bc4aa81db117621cc0bd834684cb00e422e85450a8e10a41f685530a9e15442a68d011d5e34b2100c1f7007213f4100894f04ca255425e89350a8e0fb2132c0390aa6153c2a8854d085615142a38d011a5a0fb47684201837208044aa895304ca22ec0ed426590e63be421588d8840307dc2a6817f16f907d64a381f512ce10ac4aa89530402253c0ab81b903b614fc460420188d2117449f893d1e5a14fc44441f591b2259c4a98ef910f221dc3e188bf1106111449e845d129e07d40dc81da83eb012c2a782eb0aea24d4713894c83b7153c2a6853c839f220c796403983b600e44a381cf08d6259a0e7c1db1222073c49f85a30072251c01f840510ce4ddc79684651279076e48881cf127e253c0ed89670a7622fc4368d8a83b700e44a3894f039e24fc48884610fee24f201cc911039e24fc0ed894f007224d429d88bf11da0c2c1e782fd066e252c1bd894c83b724440e7893f007224d40fa89670402076c49e42018b4621fa0fac45d03ea24f20edc2fd03b507d62a98ec911121f7c01c8935006e0c3cb0a81f503ed00e601c8967040224f4452845d129d08062a98ec9110a1f0cb0d4039807214220fac1b905d5073e0e7826483b70f444a641cf8526119c236894b127a259c2259377035f219c6c5417b8aa6154420b405580aa076a0bac2332b5d057e6728cdb19ba32f41548c9882330c741ba407595be2b4c5838b010a725daa015cbf100ea00ac072c31d297e33aa03ac02b063a2b145a4822d00ea1ebc6d6835b06de2ea47118c7b074e052c6408539039e317cbb584fd1eca3152015c02b1692046407280750b262fc2072c0750f5e00ac19f944901ca2fc45d48c8118f62d2403a85391bd2231c1b793e1074e06c462f4119869a31a2072c31d158a01d463d84a9094a31f41fb8c7280570c74562807518f600ac25484a518fa0afc639402b80562ea45a4815704f100ae0158c69076601d4015888f18d100ae5a4831d158a31ec11681af07a6218444887ff10ba210403a80db0012046462f80e5062231dc35e802b19021e9c38685eb02b500ae5a4831d158a01d41888c770a161af4004822d035e0f4c42c884d10c2224442e88470fe61c1406c802b1c0207d463e869102f500ae382831d158a2d2411685310a6631e416f815f040e085c0ba8d7318aa05141d182d7030a00ac1bb96bd064201cc0cf820086230c745a48ac5001206bc280837d0cce31f216fc45300ea0c7456280db0a1635b45fb8ef7109210346398479087a355a072cc5f079a2d2403a831d158a036c5d4815705be052c25f81b118ee086463c85310d7a0eec38887a70eaa056c34886990d3626cc62e863918e6315463e8b37081a039208ccc7b063a2b145a4822d035e0f4c43087ff10ba1fcc1888ba902ae052c10c83af1902028c29c811902161f1a188c31d16922b1463d8009045a06bc1e988611122233442e88410fe601d41d6959d19020364188869107aa14c470082ef18fa13f47a143d5969201d418e8ac503de4cfc0a2883d18ee12ec2858bf71dee31f42068b3718e50c46b408c7928de151416a81ef028a0c420d7c39f07422ea4ace8c8080eb52fc1ea8c6918fa0c7456281af18f601d43b641af835e0f5663e8b49063a2b145f88c7f18f612a41ea8e231ffa32043118ba887ab0d544918c54858b0b145be43cb811234221e4c40d08710d061a6834116ad0f1e7af8d2883630e64516416f8d7a1924a02841d0ebe05bc0d8876480f3430c863807921890f16854830f24190f0617d800487570424494437f86520dfa1d4c157043106ee0a58218825704ac0dd43a38256155a104c12b041103ce09580f2827304ac09c412d825604b206bc12b01ad008e095802282ef04ac0bb439d825620221c7c12b101901ae095806a871b04ac2c2438b82561592050c12b014106c609581b0870f04ac270438582560e8a0d0c12b034105e6095817882b704ac0ad437d859612a45d3436d9046380c34b8d2086cb0bc418190b886c70bc418190ae86bf0c1406a435d87320862183cf270ba9089611295b485f30a0414c40a38a72028a0e7c14b0a720e9417c8a5d021e073a0dac6dd03690b7e0b387a50a025b8a009c01305be28aa10cc21921c107a608581e911d5086686c83071f3637f4183821921c63e6c32988110f76356c18cc5730d110a5614a950b27bd0c1e18c90d30432438c86c835d08ba11ac86b900b1c12239c9bb842b060e) (ReplayFast.packedGroup 6 0x4832155c2152625014e0188dfd00a6103c407834b1ff10aa610184df1c6e4bc214ec5a719250a6628586f8852718cc1b841b1846215a49f181b081eb5adc14e4063827a03d2008ca690022011403180288197179c6ff80cb11cd085e1d9821685230a640ef829a82a700b40a9428b9a4633d4b478cde84db0c2c99940ff873203fa04dc3a50135090e2d393a881f3006c2894021807e03e2009c021002508ee1a682c681af090c06b423990421df4a57421d808e5a8210dc0d90245085e06c812084234e9402382e082e316cc0b8420983ce356423f82aa83df1f94a0141d59d4e4d92023c25b008e012c0ea82a083c3348c1658cde83ab5aec23d418d84060f920c4cd7f274a0872083c1572b3a0b6a030c10700c105569918af102aa10bc0f0415582aa00ec03c803715e24c8c00086cb0856403c80b85bb0b42176446e88730836135426b9013099e0bc4803415595e24c8c00086cb031206340ea842b02aa078401d80372026405c80790190efe135c32985bb095a106a0f0c03b2ed1075615c9322831b2bc4217932283134c8c0c4842f15e106269918af108564c8c5788189031a08ac9e594bf00021b2c0aa8089034611f424c845f1a92351c06485bb0832168432984ac831b0e3c37383ed08561c4409c8524831352fc57893230f9e16cc340808902aa00744d681a281e703cc19641138e0a0b5c1cd837681ff065caba40d38b4e075200fc2b9003d020e31e88e8804b1f04150401f85421f04012801f01a616ccacb8025031901a61c4849b0d021a0c041401f84320094215842f08ae01a400f845f093252fc0f0401f8856009410c8069085e03fc02286f90b66115caed801f08c212640f0401f88ae576c37c801f08ee06240f0849f0226113c1088217137e27ec07141e18112068a0c4c069043103fe217802508ae0864215808908d21174aed8499034601a6181925e804b00940ab80250112086400480ed0cce56aa012c13d031200943338068804b11b401281ee80d30624034842f085603b407f82191072077475292a5040a4afa07fc0ed00d210ac21780452d4257e43b28ea525664a9495f922125822f0c89d80ff257a168433d805d047611849554189ab3a01a4217842b011211a40768667001a0d6c10d81892bf20784104421b87da11ac104c7651d4a2f0a0c4c66703861f3c67582c108d6212a034c42b085e01140c496a100d201b4acc80c483130114217842b003e0824afc831502ae13d4036959d03110826217842b003e110c2d995372da608240368a08831b086418187248127063411c821b23ea0fc42d9818d2142024c133c68300361a9210dc18d0e7d030601687b50fae03020c6c21b23da47c40c686cb0da647d4127c2910d4106360c6824f232506361f8818d08d247bc8f885a105fa47d4236845f2056477c04a8267101e20449bb88a10f7602642ec91eb0ae6399caf9426787e20634236902b006e230c8f8418d831a1104127c4df07e106361f8869123e647c42d0814504ce47bc235810508ba40ac8c991df04da02542f2818d049e03c448a82270f2a0bd4417426787e2012c133828b052356740ab428b87e216cc352867f0a621a8417882f5234e46e41c785b30d4a19fc2ca82db07da012cb4f965102ae0c541c2821d03be087cb13426da3be47cc81593df012a1ad210dc21b137609b48fa821b21421bbc11c82fb0d42006c8c942798b665b4a136c73f04370fc410d84df0881086e10d90a101a2469c1f8804b05e2099eb50919284370fc42d9814504360bec8d38171232503460ab959d1af9009600480d1004909960ab8cfd00f109860ab807884a30bf48cd408d8a16023421b41db83b60944934846d04c1076e7b9928f03b63f6c940928d04c2118493c85e52cf610ac9394261a3524124940810f251a19740ed8fdb04b610ac94792731b1e12bc47188e124f21f7444e87b708ba000c25886110a724a2a128c3fd1ee5076e946825b251e4a04038843b052a37f482488130f6e38240ed4245acba0ea2030c06124050886184830b01a9080e182828a8303569c0c041c1a0de00dc98788c310221eec98886550b4e0a42005c7dd0fd6070400541db88c249e207dc5a1060d01f641981da80f338dc860909700f23e6486390cd085610bc04490c3219201f400490ce80fb19746c780fb11c6431444e845d08c2432c804855b1d5901e603c90cd218e0444038865d094209d41a74079a19a431c088865d08da117c80490c500f2025431d807d0fb21eec44b856f0962141421490c883e317bc15d41b382225582003c10b0b4e383c7d98815000e07c20b6c7cb0492269a0aec5890cfe0884133413f8a5605744b28718820b012c34185750a8e2ee205fc105017d04e63b286812b8d04b611f838c81f300c459140e98b0604440d940a186060d7a047c87d10ee205c441844680370c743a7808f00363d52047c01b0ea21a0c12285b3075e0bb4174813f00421a8c07c847680670854809401b875e567434182ed076a0a3c174816d00363d7412280330b66118404780e9135a036c11f80a080671a0c17683b5051e00843a8813f05d21d1c39e824508e2157c07c803301d204e419982bd04da2aac12840338d060bb414783b50ea211c43a3813f0042157c096824505d203e40b6801b2d5e1e0c6b4849128e600cc05f80670b0e)) (q (ReplayFast.packedGroup 6 0x18544d3802b049218cc16487ca80a3018c25487a1079a2d94028833f06b60dac619405180a204a4028807909520f345b2965711921fcc619834302ce30040c3807b0212024a03dc677187a0ed4368405180f212a41e68b6500a200ac1b7861504f6028c28096571192231c3f993e1030e024c1c88109038e065ca7c808c80a301e425487a1079a2d9436583c30c660b2406e807b106223ec3e5940d00a2197c18d85e70b3616f40518e5f032a065c13f85d90f762092051c343194901ee06e82c9095223343f396570306046a028c57b059218cc3d787cb04920ec4427820707ce099c2bd85b30fc5004e0ab83cd16ca018c5e9814b00a201e41a18c3719521854015827d0c6605b40ab8bd3079a2d940a5805100f230dc1a18ca90c2a00ac06e83c30d7e344c0b387af106207dc0cb8199198e346c00993cd0af659cc72081cb0bf22594226864a807300e41608c3680a30d6c61b40399b5200e4028836f1739014601c8da902ae01d4031805100f600ac2c9862d079a2d940a582190732303c4de8be50a6207ba03dc051007236a40ab859329f203d41ae8c0e80a300e46d483cd16ca055c1b781bb187900e603a8da9074e055c01c82c1173900e603d8063079a2d940518039076a332a01cc39100c612a43d083cd16ca065c0a588ad00a214c401c83b5195900e61e68b6502960e441a1816505ae01e401c835b212a052461a40a380f63da4046cc9702960d0c03c835b181d01ee1ab850b126d01d61e68b651b5201fc0318b01153e1e840468b070a72055c3c0807b0432028c57e83a715be01d40d8835709fa24da051c5390f420f345b2850103620e9c56f408d8b262ad203dc3a5153d018e61c807b19c204040318d29011a34ac7118d2306aa2dfc4918caa811b028c031c07b19c204040318bd50b260dbc6958d23074e5084664407b8392023403d80a38e42018c1e386a102ae56ac06a407b811a34a403d885d0fe621643cf8b7f077a0f3418e8b0300c62f541138a491a56028c12d81572b560d841cf82bf048a0ebc66481972e5207d405a80b702c2058c3da88e70c2244147b5810b16b9028e031814e811b018c0468d2b029e2dfc0318bd506b2055cad58cab073e03fc10c83af199102363908d231a56018c5ea81d1014501ee3cf80632dfe2f52031cb7f1a46018c0468ffd1b5234a418e8b03045a567469580bb00f623243cb8c3906aa1f34655408d9b523daa031cce1069a0c7461c87a51606064467b80df0176567469583a12b5252047808eef10c214c42998d2909fa3a944488d1d04620234198800900c605d44b180b300e207aa031c31d160633ac06c806303d711e421b843d081a355a0c8c191042e3382091c31d0012048a0c8c3cd043608a405d81911a3a14cc1d0948083230f3405d831d16061514a5094a529b233246388ea5072d02ee18e8b032b3a34ac0808ce11a46068c5bf821b032230e468a81ff2cb231c405d85310401064618e8b031a4608940d1810119c2567469581670a02064410d95b1107a04440a280bb0a6214cc0f58d1d089a08e20c8c31d16061fbc3f988ab119206441558d1c844b08a45bf810119c20c740d18c3903fe0eb41128cc90a620d341614225863a03641d983b900120eb46708d2b08ee332421e844d05e6347210dcce103930d345bf4101863a040461c842506b6068c0a78b7f0f5e0cfc9ee82071dee34540b38ea51a465124ad58343039232ac038891e82032dfc694831d043656746918f6b03462f54ad5815706a201e40808cab06aa30e2080cb7f06a21e7418e8b03045a1f340b282250ffa04043f7421b9a562dfc694831d1a46188c10d8bd4840314cc100421b8012086a100d4d91a39074669585390f2e0c74581823516fe56a444a81d1069a21740fc810b0fe63eaa0e4cb7f063a2c0c11a81870fde1fc43f993e11192040467b81a301be5bec791807b0dc6159c3b387911a5234ac67085310c5a34f46d683b504020dbc5f2871118222f52080c8c911560c745818235032234741558d2b2b3a2f544b4853503321d9c2b381c9020207d20c8c8c9063a2c0c11a94a5089a00ac1e180dd040206446f38d2b14ba0bbc5ea85310472536473193311a29053e0ab95ab00f1023614c850b103a348c5bf808d1a561a440a78965069a5a042fe8d1c811b2dfc285881d1a560a64348941b1a465b6c2d995a907420d34430968129022244443832f1a3a14c467b8b0306625a74ab1843d14ae355c206808c85830d6c4a2423196fe08c416085b32b3a34ac2998d1d1ada1a920ffc4fd04623dac75282c12b3a07fc1e581a283ff1af477b96eb07da07fa160c7cf063a0b0444381a285831be419f835b19c2567469595eb10c22244466831d16060e8458487cf2b92520468e8531110e5a74198956319ee10f452b80df07921222114d59d1a5503fe0cb834d04520e7c0b282d7064a0f5c3b0876310a203fa15fc0dd01be00ac02c8cf6854b202c83741bb874a06ea03fc07f054a25da15ec7a707d50aee0ab878100f10ae625393f4855714cc17742a998d63efa0e0c1c1012500fe01f929506060aa406a403f8112007401f82ab22be09a4008403fa5e200fc906813d22be4c7c2de81e726210aae217842b26324bf498f829d26220ae406a920d1ab2237443985dd05550ae698f842b25fa16ec988803b03ce) (q (ReplayFast.packedGroup 6 0x124c22d408189fa1be2029c25b00a6177409e84fd0482012c040941b02ae0564b5d818903be0e1423b80b30535020612781c1031a077c27c4053827a1a44029813d09fa1a4437c8c3b0126012c04086050cce02240c6820b09f2094c7fe8cea8103167409e8305250e0204707846d208d02062ce806590221eec747842b24e10056020809b00ca454c00a91570da617748a6867104b645548a996bb22a2024c33786550c99019603280810da6096c2d0804b012602d432a809d277e088c83640b58b7a175407d88dd000200dc9ac80f72c960c4c17e820b22ea0a3c81d408184b600546b781c080cb0054987821d0101014e9878305250900562ee804b2d4202d400a8053085602ec2d08db111ba0bc44399241042a48da029c0bb0b42014c06040158bba16cc02596a109fa003c0ab96bb020e5a7c00a831503be04fc0a88385025201b4ace86a50cfe02dc032842b04e102de12d838f08ee12546b440b58bba16cc27e804b22a6096c00796bb02ae041cb4f8015062a04fc06c8151070a407c23b81bf006e116c08684931bb1026e020804b013602d405b91352d420bc489740b7816a012c05b92852d4202ee1789246816f02dc21780b500965a8405d8fd901830bc47e540bb816e16f405a8429006202ec08685a1028a0d1402d9270817716f42d0959126b2203cb4540b7816a012c22c81da816b096c05a9303229e4c142de80931c86032c4729183102e0a3c9ef9066816b055c06c825b01a2070204dc0410096137cb5d815702b2026c1c240b3ad62124c1d681808137055c06c825b0136027617e92488137177404d82fd2481026e0258159024e0c5423b809b05fa44ba04dc09b05fa491204dc691054a1c9c9ef80f1101e0bf443988a1098211f424983b7246d019689a81db24fe484426e9270808f16f40c94041a97e024c04d804120ba011c96d828d1872024c15185612d9a204c40883cd106e1eec1688d930bae15bc08491410b6e1b2c7f78253171a0d249334041808e0a8c96d809304b64b747a480411872019413491410b7a390c46e88e526b2205c9ba88c280cb01941479299008e0a0496d809304b63d2496e859b05463fbc018968b106a20443dd85d7079a15cc40081a480cb024c023825b1e924b74151917d0a36090a023c06525325e3c12d806505424a6406c804705ea15d4915406584b60274032847b08ea0a6c08b963b154e0e0491582f103ae499c1c7941080cb096c96e80b3013a010403282690f1e48ac0eb843b05f603448744065851e45f496d809301964502020c0b3013a499c13a806500820c0c17890e904d648aa059c093013630e2051c31d19d50276965809304b63d2496d828d2cfe081447290e9102e15843e0905c8137096c7a4409186060bc485d408d966a0d3460e407f8f82048203dc3b50d4101d602381a080b32aac04940519f3a0bec7e24039806e15e2004c0092b3a00e2004c03901b22df4028801319be2c040f08009198e349c493885b120621644268a070072018c3d180590a6215140f187351a36181414f94b680b32df402883152ca2004c66f8009140e349c01c81b9198e2c040f0801d00c6249c42c884d00b2027412d847708f6084c03f844f0812346c4df898f195201d40d74059924e21644268a43186e01ec0fd80dd01be044c0158cf500b232a203dc92710b2213443087e70e0a08cca66811b005a01cc03d82d9018206d4048837880f7572cb5e819b036901460098cdf160207840048cc71a4e249c42c884d10c21f9c5038039037208cc521806301b201440a6814700f654a417f8d1b2b965af42a281fb04b601fca66811b00e606d203fc31f013901ee028814d124e216c4818859109a1c140dc87a301861ccc30482fb279e14f46d288c080a30d344938859109a217442087f3046601e40288c5d00ea32a2028ca430d2a0bf4ae581f90336067c0c28155048e01ccb1240398026337c0048cc717a600e46548b7d02ae0d340a5807500f100e607f8b7c8013004c0318b0119be1e8c0f08b7d069a06ac42c93e7007200aca068277062e21843ff800917a6055c0a5807904320ebc693809b1a361c74028807586b230da028c2d517a6018c0098cdf0f462c040f0834d035621843ff8d270136346c0ab814b043221744238ca927965594a608050801300240318b010026337c3d181e116fa0d340d5885927ce00e4015940d04ee0eb4a8140398026337c01c839f072a37b45e940398072018c0098cdf0f462c040f08b7d069a06ac430889110b208cc1de8a430d9601d40b3954703460a2c67a8631121e0dcc06f8963166e122c208859b012a00b40fa8e8f11ba4ddc3da819d089101d668980510a163d9a01cc2810072344c2858b7d0026337c1a6831700a23bdc0b7841d041e05cc08a88f480a3018c0098cdf0f462c040f081ab10c2224436581a3051633d44878963166e166c0a1403996fa32a40b280630026337c3d18b0103c20d340d5885d108e216435b9565064e092401c8bd3047601c41378c3680730b5466f87a3077a4f4c69380391b46346a01cc703039e18c4aa38cf4802701d41e68b651b5201fc0318039002601445e78a95173a595c46293e71192211c25487a1079a2d941ad807b176a0d0cae2832700e20232028cda9079a2d9403f80750072004c0ab814b00a10236124827280f7) (ReplayFast.packedGroup 6 0x2d671b91d081630544295845d02c902b6056807e80cb0a54967405987e63c1c10a401180224684935825b24da01046338295208a03641308655007651640f388130ae61efa008c0590022019400880bb0ca619648d640398b4e00e203cc65301063822032c42f03b64a142cd8065002a10ac93880790672135426b81c52caa49fa03cc6cb041a16ccacb932880cb02c403c92850b360194a2c40b180f21b2c10685b3016101960329284816319b418480f9003d004602c825b250e4a4c008927b085649d42dd91af1dd21184825401184b64a4c94380110b4246bcad192750b760822008c05904b64a1c215927508fe004489b855d054606148d740599fb2096c02c8fde8147166c71040599fba194c13a80f6808f5674009805904b6011c1ac80f280b3004c12d82bc808f567408c801302ae070a00ed5ab1d4a428a009c69b2b3a1e9c00980b5008e02c43a8801d01460534328401d816214c405a87a7008e004c1c784b92b3a0304132806d003a380402c40b1816a1e9c02380130972030400980b5008e0e2c12d87a70eb656740ad86bd071e12e40ed839102ae09940368a9500f221940a5818d10ba2de44239721075e0622051c14d030d011e34d8699027e096c05a87a7026a14c43ad83910026036ca5f80a300c600ac31787832b3a1c8458e815d00121e84058804707b20a4c0a0810d10c221642cd80dd299a1f9c9f3811b02a60ab2023c391174e13f429a949517ae385443088590b3622449f380e3008e044ca8b81cd1709011ea4a885927ce21843f38bd7116e011c3e540b18d321a6ca5f8063001204d4298801301b600ac09f825b2b3a1c840838f6319aa033c52d8b37087a103409c80b0826b004c34c869b01b652fc0518063005604fc317959d0d961c840c18b1d02ba0024a418135019e5a3468b8cd514b62cdc2cd85e51d1e53a430941838d321a6ca5f806301b600ac09f80132b3a0e440c1810d13262f045e48233030e1e8c2538bd303231f942b541838722004c34c869b01b652fc031802b027e56741cf8651142e041c66a84a7030600220a6c4b902b60a5c144814c83071f944f040b580265674389873d0306061c39d877d0cd602d20c1c15703050636b858b5683132d840a58bba830f0e4c1cf8bba80b319ac0314035a97e0162005c035001505ae71b90ec829f3cd40b590a682731af40ee814f0a16083c3aa852d02710616a5f802b18720b24085416f82de4c2208cc0ef002752fc00940efa97e0462016cc3907b2218442f87e7112223dc614810b290654ac52d891d005a30f404a853301de1122029cdfd2a16014a0b5c16b0125060e67e8651043105d617a90ae82e732147a6416fa97e1ddc61c4059863a0162004c31d0011007618e82ba80270c740094011863a00740084069803a01a20b6c01d12dd04d618e8134815f00740574167803a06da017c31d005d059600e852e82c70c741674161803a13d20aec31d0345056600e882c82a3007438c414f803a1c320a6c01d137d051e18e978a828b0c7453e4143863a2b3209fc01d135904b618e962c82570c7457c4127863a08fa08bc31d151900a600e8028822b0c745494113863a2bca086c31d153d042e18e8ab4820f0c745734103863a2c2a080c31d157103fe18e8abe81fb0c7458c401d863a0072048c091105103ee03f80b9003e096cb1192a081e30c0c10c407f9fca03c412d8feb024211847f185e500fd03dea5f8c3881e33f84b1180b881870bec10c407f81721684329860f11e2205ca2c807f043103061a08b650686326205dd4bf00c502e605d801f017102ee05d825b259102ee05c86051fd203b434482a10bca118495740b99c6e4a7a05bc17f043102d60768062815708d4a9793f4814f38dc020409b84b611ea044ce3701364044044830f20dd022612d8088813b16cc1334089854241742d9809b2022099c044409ba0ba005482884df05ea40ea044c2fb207502162dd85bd227d01de8ed83b72249017e71b805d80ba02148e786cb00ee47142dd85d911ca205c181909b0f82383c814405d810a473c8e280412342096c8e8865300ba03f44d080891f6d017604291cf238a010402e909b04b6134c8e8405d810a473c12d897f238a16ec365804123a2194c2e988dd26b221cc21a800d027a0d6c88e8e4f00ba0edc28e824d205211f48e382a3014e036402f812c810b52fc12d8f4900c502062d5829c80df021414d828718e901b60ab82c500f1014e2cd938303490056020801500a601b412d813d00de3fcc98293030b36024c7a3968b0d1220442b987bb1c8501be068815703be10a426f813d04b60cfc0a2806f1ff64bd4987829d00b501be214825b01560a9417e9247249248dc209809280db010400a806d09be0634120804b0b66099c095806f0dd6055cb4f800f062a59440ec959d026628ac0ae86a480df16cc120812b085210bc02580b880db010400a805300da16cc133924300a60bc40ed406d80820054037805380a61b2c27e804b00da014c0d4804b027a026a029c04b00a6020404dc5dd09fa055cb288159070a026c04e810307660d8204ec5cf175a4fcc131409b89fa10e2040c25b00a6020404d804b02b204dc0c6409b89fa012c036c5b30d4617740d6806c810313f412080810872506c2ee804b02ae5aec083969f03120c540ef8477070a)))) (q (q (ReplayFast.packedGroup 6 0xbc4919922d207248c436d865501a501ce0388363002101b603880110606426a020d2312072088c8954037a1da1b6c8754035860203c2016c3650315009e0138309077d009e0ba82188013009c10b8b9d001200b401a8c190732002401680351832065c07f80f7189612a43d081b9166a1b940a588ac806b002401680ff01ee312c25487a1139e06e459a812d004e53e41d38085005500b60858b35005a046461d8623186d00b607b8093095230da013cb350012009c0778c37183a0d3460e822f01ee2ecc43088cd00e6042a013c25b01ee009c08c8a2506ce4d8a013c009004e162c0498027183a002407b84a9074203fa013c0f7004e30dc254810a804f023401381b9011a002459a8cd102521b2c07b8c1d045e524c42f88f7006a00b46258101138a0104615402d81ee08bc3d1802d021602ac6144009966a023c60e834d2b3a00241b380a700d9002660e834d01ee04b408c804700122ecc1c888610ffe2e743d3825b006e12fc61a40a7966a023c60e834d005e567407b80a702fe052c3b68114814f023cace8b35183a0d34130408f811e303c1da825b2b3a5c3407b833b019e03d40a7408f876a56740ab80f504320e645ce40858dca0642039c6e528050106020863126b501960408246800f001c3e0812302ad001e0038065000209d2003c06500e60d64000825b000e142cb28815701ca03640a28177054101ce000800705ca0392032c0ef000d00367fe800c80bf0bec7e74035883a569c01a405d85f63f2a020c0df0c621e8c1658233077a218442c885f0fce224447b82b9091a5a2403985bb0c12181c46a85d90e0223740e788730d66106a01bc013055d00be71b8010801b046c1a6802e8007003402040019c6e096c2178041001a00040388011085e010400180d904b610b402e80652e12023c711805f089a04ac973803725d101962328011011e03ac02fc11b06a203f2001c00100e238dc0088003085e096c23d842d00be00367bd800d239d017e02f8c8f010a20443dd967f00ca4162042c2471c1e0c0457896bb209d017e64790611c1e204c41b91cf00be043c07180f906a60b4a006c65d0181000e21780a68003003421780a704b610b42178001008623fc2c38d8f11ca205c057800700cd0006217842d000609a412d8f7b04b6323c71b87c100020a3c08b80850226079c470803b0f6e43bc10c861104421c846be4117a1da0c2405c40019e1a021408981e711ba0004af0803b26b2592c83f40d183da43b2001c26904b611ec068845504b6323c19f84fd15e238dc1238f49102a204c40887dd106e1edc3dd811325da4184308810f0ae20b4cae68002822702142eb40d184b6010c47f85871b1e239400c88172d762bc4057cc8f048d020e0418dfe80ab015404980d10092102421481130dde0334a9b8279015e1432089c05508da0ff405d8f4d061e0c2c0a7801501d9034602a846108d60124236842f081205a40b780d9030a050c71180ee80d3053c05d4055885e01a4031846d0176321432e86591fee16ac02a406980d205a408b4069809210a42d9846101a201a4089405580aa10a497d413f827e10e20a2c291056609ba0a1c6e506da09bc12b825502b104fe0a1825b027e323c71b825b0086024c32980071f6e426c14a8dfd061240a440991b3051e1edc9d491648287001c85383090172261c2ef8141803635f209fc093027e05c4067825b008602ec3298986827f096c0038063027304e481a830f200904e60498043052a177a027cf47009d0076a5f801c805b52fc0164009a97e002209ad4bf2b5504aea5f8282805f52fc017411ba97e5ab208bd4bf02c5044ea5f815c821b52fc7524107a97e051a082d4bf0289040ea5f814281fb52fc09540f9a97e045a079d4bf0205038ea5f80fc819f055c12d80d90542076406c825b0536096c06781e30541033ea5f959d0d42259412d809b0b66012c06b86a50746087c15b96f880c752fc04987c100c6033c2ef40db852a4012067c25b0183194c02140b584b6010ca5f80930ca6018a04ad0fb210643d440d9092811f52fc0ea4037a59a166c23e8d8f11ba2394439881726ce091a003c007085e1f04216825b008638dc81491cf238a00dc7988092800f096c3e0800680ef09b4396805985ea0012003c0070d22016447c84df11b5016600382fd0086016426f80772331016600386910086169c04993df102a1f7443780591c9638340dc8211136101669ef881510de16a47db400780860164003920b00ef0a54049400781a252fc13a8c390086024c00382a880b352fc021903501a240c413a8c390ca6024a021c059016a036c7e0804300ee483406891af05e25a848cd407781b63f0405a8043019d016606d8fc11c6e474402c842b23b5016606d8fc11c6e47442068059241a030422e846b0126479c819847f006e025418291af027a023c03b40c19c6e474405a80c10bba47e2060c4b3240a10340604059a3fe38dc8e880db1f8210ac07180590182481202cc0e323f2036c7e08e3723a202d421591db08ba11ac08291e72066466c01b809502620164892813d05e246ba071ce3723a2177405a40db81b640cc0d392091bfa20543ee81e90125036e3e080b4819f5a8412840c1a3fe024c2ad91db23f2135ca5f8d131da2057205ac91b016a0f14acc80b5078a16cc00996991235) (q (ReplayFast.packedGroup 6 0x96c14d800b1196095c15a80d706c1002e0009323118620443dd88130f6e203c0928277001a00dc02b826f0b42096c00582fb003200cc7ca80350caa4eac33d81311f4258ec1b482dd0626587cb3f80108033000499188c310221eec006803700ae1a442d0833f00b6006400d800104de096c19f961f061a4e6479a80e9020a040c079810704b9006e2d0833f00b6096c01f90f48033096c00d8042801700ac1e180012646230c40987b7102a1f7413782490006002c01980231f623e146ff80192c0217842f182b10db21b3c03e400b80024c8c46188110f76000c00594110d960c34191856f231e195491c400b80024c8c46188110f7620543ee800300160104082817f067a0eac9264041800642ec01fc6550632390a005d195204642548cb817f001500de2d0825b0006000401b80c903e63ddc1fc80d503ca5a2a006c01f000e003472a80010042230c40987b7102a21bc2d0825b01360a3c01f82fb080a000c51c888d03a6422a01fc001004216842028003147222340e99172807338dc01c401f800e0004137825b00aa00fc3778d7d003e1d1c1c38429017e04fa01fc0012646230c40987b7000600dc06483f901aa195417e900701a61a4c3084039800600040284035800600047d282fb1f9900ce00180011f5900be001800100ba3e8a016c0030002063a011c0030002017c7d340178006000403f830905ea3e5a008c00300023e7c17d8fc6800b000c1858058800700240028011000209d4137891f04b6008c016800302fa005a016c121000a000413a891f000609ba011c5b3013a00b2002c009000a004412d802302fa00bc00bc01100aa020403180010442031403f801703660a9a011c25b05420016008825b043a02740028033000209d413785cd07220ca412d833f00de0a6c553828505661b3417385810d0e04ec27b9339015228340118149017618340af8035066a0184a40403584b6013a019c00104ea09bc194837f04b601bc14d82b5073900be2d9802c803f2ee4009951c8033037407080bc802f02dc03f40118012007c00b825b0022000446582f91bf10046008825b003e00bc09b88b9003100be063800100420884097824700fe086440a886f289d005e00b8008805b565c0239698802f096c00f8017026e22e4150401780020084008825b003e09bc647878f048e204471b87bb002e0c2484d90e721de577487640178172005c95095dd252d007e10e801f000210ea00fc00d0282004600082750011003671b8a3104b63dec05d400387ba0f7c1d3804c800300043e080028003000412d800d003e0c24034400d8002003405c830902d50036033825b000200d4038802f001a004432a80ba8023096c71b90ee801b323c000807100760c24a2c8815102221bc3dd80fb0caa03dc6c982692aae44e2001c25b05420006038800107fa096c001842b002a00b4067801102ae0eb41488181001900b60018d6f000201140018071005a080c017800f2d7604f421585dd000e096c14d840908ee055c496860107660e14099816d06c202cc07380b0805b0114b5040038002096c016809d000620fc034825b05f64cac05d4003800200b402b8003013a00cc01c842b08c211ac217804504b601040a780f704d20a3c3918095007e0584086405784f2004c1f6403fa102032c8474039816a261a019c001000600b404e842f04b610ac01f806d029e03dc13480332216405c889883f007215c487c855b08ba443a019c25b029e168403980330ac20a54408805721e500ce2d0825b029e10bc0449003202a403c6c98f3111ba05544398279006501ce80c9105142643d2036c03f04b60bec020910b207e20fc92b80390ae2297c2ad845d24a5010617d803b0b42230c40887bb0082195407b82051b2609a48964041a492356491c403f84b6010c4c38093052a09648024037861e0f02016c25b005a00160028062805b096c0168005800a02ea016c25b0271006e06d8092800b05cc1878f348007000412d83fd00e200441788303085e000c0168091216e1b6c336829500f2401c23090b28007000403883fd0022027405040019c6e000412d8003003600dc03680cf018e04f4b9e803f1ade01043b7800505fa41949778e0f0caa120a002c0050da648c201fc23d007d010602082fd20ca4bbc111914680db033c48040379c6e00040018071005e0bc401b825b246648b4036828f22e6179c91886db0caa020a036c001000601c401782f1006e096c04240379c6e463200dc00304b6006c01b80731c6e22342aa806d0caa2394470828f102e1edc46182432bc101ce12d801b0006323c01b8af1048e20443dd8e3700db323c44685550caa03dc6c98269147500de00185108037000c71b80728007145c71b806d011a006c350808f00da00dc046813d04b61b2c1158df9051e0eb40538003026a422c83f80cb21d9000e12d8002814f43bc976843f2289023612d808d017500de000825b00e200bc18190ef0b4e023c036803721da19542b7828f11c2193c845408f80da029c047801b04b61a841158aa71bf1023e12d808e814f01b4000825b00e200bc18190ef201a169c70788110f7643b401b8dc080db145c033ce3704b6010c2d38067048e01b440887bb239e096c09e911d0006364a036ce3700d9023e05d8e37011b034432a90ef061e00fa042c0710022) (ReplayFast.packedGroup 4 0x2c12d80250039002e005825b001a004400380cf0f820f342d08003000237ec00c88c3086e204c1958837054620d4166865503fa04240524011802200360058001123e09bc00687c107ba012c007806b04b6048c1d3829b00ea18d40bd400d803e002c000893b00f600da005c25b0006002c0068017019e198200bc003000200f42218027002e00840148e3d0046204432a87bb00350036005825b0006000400680550056033c03b8005015a189c2358dfd0c8203b431b88150222156c08e402b8016096c00ec029003a008a014c2f50185008e0019227061242ea00ec0171bfa20443dd8003007a00c42218655003715bc7468052801b0484005c001001a002c21d401980062402008c25b0072000401088c310221eec40a886f0006372c51c803f1119002e00587c10016012c000826f0022004e12d829b056608dc1c2812702f1004612d800b019e039400183fd008623e414a80148017003401b85b3000209bc001800b009211ac230828f01b2033400888cb04ae0954014808b0776004c1b0401180ae168412d800100220bec0a78019006600d47c98fa91f424ea44548098803316cc6fe88110f7615bc365816701ca0072008c003000200440198f971f9200bc01d80a280230394001804322c246440f880928017003401b800104de))) (q (ReplayFast.packedGroup 3 0xc0008011002738dc1c1401184b6003400780cf018e38dc0008dfb048e20543ee801103d20052008c00304bd003e006800b000638dc2aa400d8016096c001800107fa003400380cf012e00c40328815113a004400b8019001e11ac00a80870cb20444479400f801a012c000826f04b6004c48f83dd001e01ac09183a7053618d40bd81a08033000c04f4013801a033c025800104de004c00580e50021005e00189608023000c4c4400d8016096c0018987005a005c2d3800d2d16204c23087b7107e318c52f400d84b6002c00b80110019005e001946a802300b400185a727be20543ee81e9107d003600182f68017) (q (ReplayFast.packedGroup 2 0x2e40678004800f096c006800f019e004400380168023000c0008012800f096c006800f019e031c0188247102a21bc4828011001e0a3c067800d04b6000c4d8800708ca047c00a40078006001cb9e89b1018e00c41238815113a06f400c80150cb223ca00cc1110029005e71b800304950046007800d019e) (ReplayFast.packedGroup 0 0x4800104ea002c003800314c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37227 : (runProg 6 (evenMask 217) (s37227,get4 s37227 0) p37227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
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
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h26 h42 h76 h82 h86 h88 h90 h100 h102 h104 h106 h112 h116
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,Z6883,(R u1 Z3 1)⟩,⟨(R u15 Z737 15),Z4496,(R Z7560 u88 88),(R u15 Z737 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5240 u20 20) u42 42) u106 106),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2745 113),Z6252,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u100 Z174 100),Z3663,Z7063,(R u100 Z174 100)⟩,⟨(R u86 Z1051 86),(R Z4739 u76 76),(R Z7668 u104 104),(R u86 Z1051 86)⟩,⟨Z1980,(R (R Z5493 u42 42) u106 106),Z1980,Z1980⟩,⟨(R u113 Z2946 113),(R Z6424 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z357,Z3843,(R Z7154 u104 104),Z357⟩,⟨(R u26 (R u18 Z1299 18) 26),(R (R (R Z4885 u42 42) u106 106) u112 112),Z7811,(R u26 (R u18 Z1299 18) 26)⟩,⟨Z2249,(R Z5828 u112 112),Z2249,Z2249⟩,⟨(R u63 Z3125 63),(R Z6574 u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z581,(R Z4124 u20 20),Z7451,Z581⟩,⟨Z1482,(R (R (R Z5040 u42 42) u76 76) u106 106),Z1482,Z1482⟩,⟨(R u113 Z2527 113),Z6022,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),Z6712,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,Z6936,(R u65 Z28 65)⟩,⟨(R u79 Z757 79),Z4542,Z7583,(R u79 Z757 79)⟩,⟨(R u100 Z1799 100),(R (R Z5264 u20 20) u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u86 Z2792 86),Z6302,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R (R Z7088 u88 88) u104 104),(R u65 Z221 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z4763,Z7695,(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨Z2029,(R (R Z5625 u42 42) u106 106),Z2029,Z2029⟩,⟨(R (R Z3014 u90 90) u106 106),Z6480,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3880,(R Z7315 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1362,(R Z4906 u76 76),Z1362,Z1362⟩,⟨Z2319,(R (R Z5846 u42 42) u106 106),Z2319,Z2319⟩,⟨Z3177,Z6610,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z633 15),Z4178,(R Z7502 u88 88),(R u15 Z633 15)⟩,⟨(R u26 Z1513 26),(R Z5070 u20 20),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6066,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u63 Z3272 63),Z6740,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z6969,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4658 u42 42) u106 106) u112 112),(R Z7612 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1886,(R Z5300 u20 20),Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R Z6363 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3749,Z7108,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1180 u88 88),Z4800,Z7725,(R Z1180 u88 88)⟩,⟨(R Z2108 u42 42),(R Z5683 u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3056 127),Z6520,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4006,(R Z7355 u104 104),(R u65 Z452 65)⟩,⟨(R u26 Z1395 26),(R (R Z4936 u20 20) u76 76),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z5869 u112 112),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3212,(R Z6640 u104 104),Z3212,Z3212⟩⟩,⟨⟨Z689,(R Z4234 u20 20),(R Z7520 u88 88),Z689⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5141 u42 42) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2608 49),Z6106,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3323,(R Z6804 u88 88),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3618,(R Z6998 u116 116),(R u65 Z116 65)⟩,⟨Z964,(R Z4710 u112 112),Z7639,Z964⟩,⟨(R u102 Z1957 102),(R Z5450 u112 112),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2884,(R Z6398 u88 88),Z2884,Z2884⟩⟩,⟨⟨(R u15 Z314 15),Z3795,(R Z7125 u116 116),(R u15 Z314 15)⟩,⟨Z1274,(R Z4845 u112 112),(R Z7760 u116 116),Z1274⟩,⟨Z2204,(R (R Z5735 u42 42) u106 106),Z2204,Z2204⟩,⟨Z3096,Z6551,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z513 15),(R Z4078 u76 76),(R Z7398 u88 88),(R u15 Z513 15)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z4995 u42 42) u76 76) u106 106),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2469,Z5982,Z2469,Z2469⟩,⟨(R u63 Z3232 63),Z6674,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z715,Z4440,(R Z7541 u88 88),Z715⟩,⟨Z1651,Z5184,Z1651,Z1651⟩,⟨(R u49 Z2701 49),Z6148,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3392,Z6829,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3464,Z6889,(R u1 Z9 1)⟩,⟨(R u79 Z744 79),Z4504,(R (R Z7564 u88 88) u116 116),(R u79 Z744 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5245 u20 20),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨Z2764,Z6264,Z2764,Z2764⟩⟩,⟨⟨(R u100 Z186 100),Z3670,Z7071,(R u100 Z186 100)⟩,⟨(R u86 Z1058 86),(R Z4745 u76 76),(R Z7672 u104 104),(R u86 Z1058 86)⟩,⟨Z1999,(R Z5499 u112 112),Z1999,Z1999⟩,⟨(R u113 Z2955 113),Z6436,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z365,Z3860,Z7163,Z365⟩,⟨(R u26 (R u18 Z1305 18) 26),(R Z4890 u112 112),(R (R Z7827 u104 104) u116 116),(R u26 (R u18 Z1305 18) 26)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5833 u112 112),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3138 63),Z6582,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z588,Z4144,(R Z7489 u88 88),Z588⟩,⟨Z1495,(R (R Z5047 u76 76) u112 112),Z1495,Z1495⟩,⟨(R u113 Z2531 113),Z6032,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6720,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3524,(R Z6949 u88 88),(R u65 Z34 65)⟩,⟨(R u15 Z761 15),(R (R Z4624 u42 42) u106 106),Z7587,(R u15 Z761 15)⟩,⟨(R u100 Z1846 100),(R (R (R Z5285 u20 20) u42 42) u106 106),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u86 Z2797 86),Z6316,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,(R Z7093 u88 88),(R u65 Z232 65)⟩,⟨Z1136,Z4767,Z7704,Z1136⟩,⟨Z2050,(R (R (R Z5634 u42 42) u106 106) u112 112),Z2050,Z2050⟩,⟨Z3018,Z6490,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z414 1),Z3884,Z7321,(R u1 Z414 1)⟩,⟨Z1369,(R Z4918 u76 76),Z1369,Z1369⟩,⟨Z2343,(R (R Z5850 u42 42) u106 106),Z2343,Z2343⟩,⟨Z3195,(R Z6620 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),Z4186,(R Z7507 u88 88),(R u79 Z647 79)⟩,⟨Z1529,(R (R Z5095 u42 42) u106 106),Z1529,Z1529⟩,⟨(R u49 Z2549 49),(R Z6074 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3292 127),Z6744,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3578,Z6977,(R u65 Z68 65)⟩,⟨Z917,(R (R Z4663 u42 42) u106 106),(R Z7616 u104 104),Z917⟩,⟨(R Z1896 u38 38),(R (R Z5308 u20 20) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6370 u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3760,Z7113,(R u86 Z281 86)⟩,⟨Z1192,(R Z4809 u112 112),(R Z7730 u116 116),Z1192⟩,⟨Z2128,(R (R Z5690 u42 42) u106 106),Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z6534,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4030,(R Z7363 u104 104),(R u26 Z465 26)⟩,⟨Z1401,(R (R (R Z4959 u42 42) u76 76) u106 106),Z1401,Z1401⟩,⟨(R (R Z2397 u106 106) u112 112),Z5890,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3217,(R Z6646 u104 104),Z3217,Z3217⟩⟩,⟨⟨Z693,(R Z4242 u20 20),(R (R Z7524 u88 88) u104 104),Z693⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5165 u42 42) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z6116 u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,Z6810,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3633,(R Z7018 u104 104),(R u65 Z127 65)⟩,⟨Z1004,(R Z4718 u112 112),Z7647,Z1004⟩,⟨(R u102 Z1967 102),(R (R Z5457 u42 42) u106 106),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R (R Z2909 u88 88) u104 104),Z6404,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z328 79),Z3811,(R Z7130 u104 104),(R u79 Z328 79)⟩,⟨(R Z1283 u90 90),Z4853,Z7764,(R Z1283 u90 90)⟩,⟨Z2219,(R Z5743 u112 112),Z2219,Z2219⟩,⟨Z3107,(R Z6557 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u15 Z524 15),(R Z4098 u76 76),(R Z7406 u88 88),(R u15 Z524 15)⟩,⟨Z1447,(R Z5009 u76 76),Z1447,Z1447⟩,⟨Z2477,Z5996,Z2477,Z2477⟩,⟨(R u63 Z3237 63),Z6682,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z719,Z4452,(R Z7545 u88 88),Z719⟩,⟨(R Z1656 u88 88),(R Z5209 u20 20),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u49 Z2712 49),(R Z6160 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3399,(R Z6836 u116 116),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R Z6894 u104 104),(R u65 Z20 65)⟩,⟨(R u79 Z748 79),Z4512,(R Z7571 u104 104),(R u79 Z748 79)⟩,⟨Z1783,(R Z5253 u20 20),Z1783,Z1783⟩,⟨(R (R Z2777 u22 22) u38 38),Z6280,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z199 1),Z3686,(R Z7079 u116 116),(R u1 Z199 1)⟩,⟨(R u86 Z1111 86),(R Z4750 u76 76),Z7681,(R u86 Z1111 86)⟩,⟨Z2015,Z5506,Z2015,Z2015⟩,⟨Z2965,Z6448,Z2965,Z2965⟩⟩,⟨⟨Z372,Z3866,Z7169,Z372⟩,⟨(R u26 Z1311 26),Z4897,(R Z7832 u104 104),(R u26 Z1311 26)⟩,⟨Z2300,(R (R Z5838 u42 42) u106 106),Z2300,Z2300⟩,⟨(R u127 Z3153 127),(R Z6592 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z618,(R (R Z4162 u42 42) u106 106),(R Z7493 u88 88),Z618⟩,⟨Z1500,(R Z5055 u76 76),Z1500,Z1500⟩,⟨(R u113 Z2535 113),(R Z6046 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3264,Z6730,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3542,(R (R Z6956 u88 88) u116 116),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z765 15),Z4638,(R Z7594 u116 116),(R u15 Z765 15)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5291 u20 20),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u63 Z2814 63),Z6336,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z244,Z3727,Z7098,Z244⟩,⟨Z1155,(R Z4773 u20 20),Z7711,Z1155⟩,⟨(R (R Z2056 u36 36) u38 38),Z5640,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u63 Z3025 63),Z6496,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),Z3943,Z7331,(R u1 Z426 1)⟩,⟨Z1381,(R (R Z4926 u20 20) u76 76),Z1381,Z1381⟩,⟨Z2348,(R Z5857 u112 112),Z2348,Z2348⟩,⟨Z3199,(R Z6630 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z658 79),(R Z4206 u20 20),(R Z7511 u88 88),(R u79 Z658 79)⟩,⟨Z1536,Z5100,Z1536,Z1536⟩,⟨(R u113 Z2573 113),Z6082,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3299 127),(R Z6793 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3593,(R Z6985 u104 104),(R u1 Z90 1)⟩,⟨(R Z943 u17 17),(R (R Z4670 u42 42) u106 106),Z7626,(R Z943 u17 17)⟩,⟨(R u102 Z1901 102),(R Z5312 u20 20),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2866,(R Z6378 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u102 Z288 102),Z3764,Z7117,(R u102 Z288 102)⟩,⟨(R (R Z1205 u20 20) u22 22),Z4827,Z7740,(R (R Z1205 u20 20) u22 22)⟩,⟨(R Z2134 u106 106),Z5705,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3082,Z6539,Z3082,Z3082⟩⟩,⟨⟨(R Z481 u42 42),Z4046,(R Z7379 u104 104),(R Z481 u42 42)⟩,⟨(R u26 Z1410 26),(R Z4964 u76 76),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5942 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3222,(R Z6651 u104 104),Z3222,Z3222⟩⟩,⟨⟨Z697,(R Z4252 u20 20),(R Z7529 u88 88),Z697⟩,⟨Z1624,(R (R Z5173 u42 42) u106 106),Z1624,Z1624⟩,⟨(R Z2645 u116 116),Z6130,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3353,(R Z6815 u116 116),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3641,(R Z7028 u116 116),Z141⟩,⟨(R (R Z1020 u82 82) u116 116),Z4726,(R Z7653 u104 104),(R (R Z1020 u82 82) u116 116)⟩,⟨(R (R u102 Z1971 102) u104 104),Z5463,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u49 Z2920 49),Z6411,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z3817,Z7136,(R u79 Z340 79)⟩,⟨(R u26 (R u18 Z1290 18) 26),Z4858,Z7768,(R u26 (R u18 Z1290 18) 26)⟩,⟨Z2230,(R (R Z5817 u42 42) u106 106),Z2230,Z2230⟩,⟨Z3116,Z6562,Z3116,Z3116⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4108 u76 76) u112 112),Z7412,(R u79 Z555 79)⟩,⟨Z1467,(R Z5030 u76 76),Z1467,Z1467⟩,⟨(R u49 Z2510 49),(R Z6003 u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3248 127),(R Z6692 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z723,Z4460,(R (R (R Z7549 u88 88) u104 104) u116 116),Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5215 u20 20) u42 42) u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z6168,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3433,Z6847,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z6899,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R (R Z4528 u42 42) u106 106),Z7576,(R u79 Z752 79)⟩,⟨(R Z1788 u36 36),(R Z5257 u20 20),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u102 Z2787 102),Z6290,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u1 Z207 1),Z3691,(R Z7084 u88 88),(R u1 Z207 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z4756,(R Z7690 u104 104),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R Z2024 u104 104),(R (R Z5601 u42 42) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2992,Z6460,Z2992,Z2992⟩⟩,⟨⟨Z377,Z3875,(R Z7308 u88 88),Z377⟩,⟨Z1350,Z4901,Z7848,Z1350⟩,⟨Z2304,(R (R Z5842 u42 42) u106 106),Z2304,Z2304⟩,⟨(R u127 Z3164 127),(R Z6602 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4170,(R (R Z7498 u88 88) u116 116),(R u15 Z622 15)⟩,⟨(R u26 Z1506 26),(R Z5062 u20 20),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2541,Z6060,Z2541,Z2541⟩,⟨(R u63 Z3268 63),Z6736,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3551,Z6961,(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R (R Z4650 u42 42) u106 106),Z7603,(R u79 Z786 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R Z5295 u20 20) u42 42) u106 106),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),(R Z6350 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z268 u22 22),Z3741,(R Z7104 u116 116),(R Z268 u22 22)⟩,⟨Z1174,(R (R Z4780 u20 20) u112 112),(R Z7716 u104 104),Z1174⟩,⟨Z2099,Z5650,Z2099,Z2099⟩,⟨(R u127 Z3045 127),(R Z6508 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z441 65),Z3978,Z7343,(R u65 Z441 65)⟩,⟨Z1390,(R (R Z4932 u20 20) u76 76),Z1390,Z1390⟩,⟨Z2364,(R Z5863 u112 112),Z2364,Z2364⟩,⟨Z3203,(R Z6635 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z671,(R Z4224 u20 20),(R (R Z7515 u88 88) u104 104),Z671⟩,⟨(R u86 Z1546 86),Z5127,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2595 49),(R Z6092 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3319,(R (R Z6799 u88 88) u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3614,Z6992,(R u1 Z102 1)⟩,⟨Z951,(R Z4696 u112 112),(R Z7631 u116 116),Z951⟩,⟨Z1911,Z5440,Z1911,Z1911⟩,⟨Z2875,(R (R Z6390 u88 88) u116 116),Z2875,Z2875⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3773,(R Z7121 u104 104),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u26 Z1241 26),Z4836,(R Z7750 u104 104),(R u26 Z1241 26)⟩,⟨Z2192,Z5729,Z2192,Z2192⟩,⟨Z3088,(R Z6543 u104 104),Z3088,Z3088⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4056 u20 20) u76 76),(R Z7389 u116 116),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨Z1429,(R Z4986 u76 76),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5970,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3226,Z6660,Z3226,Z3226⟩⟩,⟨⟨Z709,(R Z4356 u112 112),(R (R Z7536 u88 88) u116 116),Z709⟩,⟨Z1630,(R (R Z5177 u42 42) u106 106),Z1630,Z1630⟩,⟨(R (R Z2671 u20 20) u36 36),Z6140,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3373,(R Z6822 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3647,(R Z7054 u88 88),(R (R Z164 u20 20) u36 36)⟩,⟨Z1037,(R Z4733 u76 76),Z7662,Z1037⟩,⟨(R u102 Z1975 102),(R (R Z5489 u42 42) u106 106),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u49 Z2929 49),Z6418,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3830,(R Z7149 u116 116),(R u79 Z346 79)⟩,⟨(R u26 Z1295 26),Z4881,Z7790,(R u26 Z1295 26)⟩,⟨Z2240,(R (R Z5821 u42 42) u106 106),Z2240,Z2240⟩,⟨(R Z3121 u116 116),Z6567,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z569,(R Z4116 u76 76),Z7443,Z569⟩,⟨Z1471,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1471,Z1471⟩,⟨(R u49 Z2518 49),Z6012,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3252 127),(R Z6704 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4470,(R Z7555 u88 88),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5220 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),Z6242,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3451,(R Z6867 u104 104),Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,Z6885,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R Z4498 u112 112),(R (R Z7561 u88 88) u116 116),(R u15 Z741 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5241 u20 20),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,Z6256,Z2750,Z2750⟩⟩,⟨⟨(R u100 Z177 100),Z3665,Z7066,(R u100 Z177 100)⟩,⟨(R u86 Z1052 86),(R Z4740 u76 76),(R Z7669 u104 104),(R u86 Z1052 86)⟩,⟨Z1983,(R Z5495 u112 112),Z1983,Z1983⟩,⟨(R u113 Z2947 113),Z6428,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z359,Z3847,(R (R Z7155 u104 104) u116 116),Z359⟩,⟨(R u26 (R u18 Z1302 18) 26),(R (R Z4886 u42 42) u106 106),(R (R Z7824 u104 104) u116 116),(R u26 (R u18 Z1302 18) 26)⟩,⟨Z2252,Z5829,Z2252,Z2252⟩,⟨(R u63 Z3127 63),(R Z6575 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z585,Z4138,(R Z7469 u104 104),Z585⟩,⟨Z1490,(R (R (R Z5041 u42 42) u76 76) u106 106),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z6024,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6713,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,(R Z6946 u88 88),(R u65 Z29 65)⟩,⟨Z758,Z4546,Z7584,Z758⟩,⟨(R u100 Z1800 100),(R Z5265 u20 20),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u102 Z2793 102),Z6310,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3699,(R Z7090 u88 88),(R u65 Z225 65)⟩,⟨Z1129,(R Z4764 u112 112),Z7696,Z1129⟩,⟨Z2038,Z5629,Z2038,Z2038⟩,⟨(R (R Z3015 u90 90) u106 106),(R Z6482 u116 116),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3881,(R (R Z7317 u88 88) u116 116),(R (R Z403 u88 88) u104 104)⟩,⟨Z1363,(R Z4910 u76 76),Z1363,Z1363⟩,⟨Z2326,(R (R (R Z5847 u42 42) u106 106) u112 112),Z2326,Z2326⟩,⟨Z3185,Z6612,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z634 15),Z4180,(R Z7503 u88 88),(R u15 Z634 15)⟩,⟨Z1516,(R Z5071 u20 20),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6068,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3273 63),(R Z6741 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3572,Z6970,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4659 u42 42) u106 106) u112 112),(R Z7613 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1892 u38 38),(R (R Z5303 u20 20) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6364 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3756,Z7109,(R (R Z273 u22 22) u38 38)⟩,⟨Z1181,Z4802,Z7726,Z1181⟩,⟨Z2121,Z5684,Z2121,Z2121⟩,⟨(R u127 Z3057 127),(R Z6524 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4018,(R Z7359 u116 116),Z455⟩,⟨(R u26 Z1397 26),(R Z4953 u76 76),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨(R u102 Z2382 102),(R Z5870 u112 112),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3214,(R (R Z6642 u104 104) u116 116),Z3214,Z3214⟩⟩,⟨⟨Z690,(R (R Z4238 u20 20) u112 112),(R Z7521 u88 88),Z690⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5144 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),Z6108,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3324,(R Z6805 u88 88),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3619,Z6999,(R u65 Z117 65)⟩,⟨Z966,(R Z4712 u112 112),(R Z7640 u116 116),Z966⟩,⟨(R u102 Z1958 102),Z5451,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6399 u88 88),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3799,Z7126,(R u15 Z315 15)⟩,⟨Z1277,Z4847,Z7761,Z1277⟩,⟨Z2211,(R (R Z5736 u42 42) u106 106),Z2211,Z2211⟩,⟨Z3097,Z6552,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z517 15),(R Z4092 u76 76),(R Z7399 u88 88),(R u15 Z517 15)⟩,⟨(R (R Z1444 u76 76) u90 90),(R Z4999 u76 76),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2472,Z5988,Z2472,Z2472⟩,⟨(R u63 Z3233 63),Z6676,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z716,(R (R Z4444 u42 42) u106 106),(R Z7542 u88 88),Z716⟩,⟨(R Z1653 u88 88),(R Z5187 u112 112),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2705 49),Z6150,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3393,Z6831,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3465,Z6890,(R u1 Z12 1)⟩,⟨(R u79 Z745 79),Z4506,(R (R Z7565 u88 88) u116 116),(R u79 Z745 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5247 u20 20),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R Z2774 u38 38),(R Z6268 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z188 u76 76),Z3680,Z7072,(R Z188 u76 76)⟩,⟨Z1063,(R (R Z4747 u76 76) u112 112),Z7678,Z1063⟩,⟨Z2001,(R Z5503 u112 112),Z2001,Z2001⟩,⟨(R u113 Z2956 113),(R Z6438 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z366,Z3861,(R Z7164 u116 116),Z366⟩,⟨(R u26 (R u18 Z1306 18) 26),Z4891,(R Z7828 u104 104),(R u26 (R u18 Z1306 18) 26)⟩,⟨(R u100 Z2276 100),(R Z5834 u112 112),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3140 63),Z6584,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z589,Z4146,(R Z7490 u88 88),Z589⟩,⟨Z1496,(R (R Z5051 u76 76) u112 112),Z1496,Z1496⟩,⟨(R u113 Z2532 113),Z6038,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6721,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨Z35,Z3525,(R (R Z6952 u88 88) u104 104),Z35⟩,⟨(R u15 Z762 15),Z4630,(R Z7590 u104 104),(R u15 Z762 15)⟩,⟨(R u100 Z1848 100),(R (R Z5288 u20 20) u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6322 u104 104),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩⟩,⟨⟨(R u65 Z237 65),Z3716,(R Z7094 u88 88),(R u65 Z237 65)⟩,⟨Z1141,(R Z4769 u20 20),Z7707,Z1141⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5635 u42 42) u106 106),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u63 Z3019 63),Z6492,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z415 1),Z3885,Z7322,(R u1 Z415 1)⟩,⟨Z1371,(R (R Z4922 u20 20) u76 76),Z1371,Z1371⟩,⟨Z2344,(R (R Z5851 u42 42) u106 106),Z2344,Z2344⟩,⟨Z3196,Z6624,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),Z4188,(R Z7508 u88 88),(R u79 Z648 79)⟩,⟨Z1530,Z5097,Z1530,Z1530⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6075 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3294 127),(R Z6745 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3579,Z6980,(R u65 Z70 65)⟩,⟨Z936,(R (R Z4664 u42 42) u106 106),(R Z7617 u104 104),Z936⟩,⟨Z1897,(R (R Z5309 u20 20) u112 112),Z1897,Z1897⟩,⟨Z2855,(R Z6372 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u102 Z282 102),Z3761,Z7114,(R u102 Z282 102)⟩,⟨Z1202,Z4810,(R Z7734 u104 104),Z1202⟩,⟨(R Z2130 u106 106),(R (R Z5692 u42 42) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3071,Z6535,Z3071,Z3071⟩⟩,⟨⟨(R u26 Z471 26),(R Z4034 u112 112),Z7365,(R u26 Z471 26)⟩,⟨Z1404,(R Z4960 u76 76),Z1404,Z1404⟩,⟨Z2401,Z5918,Z2401,Z2401⟩,⟨Z3218,(R Z6647 u104 104),Z3218,Z3218⟩⟩,⟨⟨Z694,(R Z4248 u20 20),(R Z7526 u88 88),Z694⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5168 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),Z6120,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z6811 u104 104),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3635,(R (R Z7019 u104 104) u116 116),(R u65 Z128 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4720 u112 112),(R Z7649 u116 116),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u102 Z1968 102),Z5458,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),Z6406,(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z331 79),Z3813,Z7132,(R u79 Z331 79)⟩,⟨(R Z1285 u90 90),(R Z4855 u112 112),Z7765,(R Z1285 u90 90)⟩,⟨Z2223,(R Z5747 u112 112),Z2223,Z2223⟩,⟨Z3109,(R Z6558 u116 116),Z3109,Z3109⟩⟩,⟨⟨(R u15 Z531 15),(R Z4100 u76 76),(R Z7407 u88 88),(R u15 Z531 15)⟩,⟨Z1452,(R Z5010 u76 76),Z1452,Z1452⟩,⟨Z2478,Z5998,Z2478,Z2478⟩,⟨(R u63 Z3239 63),Z6684,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z720,(R Z4454 u112 112),(R (R Z7546 u88 88) u104 104),Z720⟩,⟨(R Z1657 u88 88),(R Z5210 u20 20),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2713 49),Z6162,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3418,Z6837,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,Z6895,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),Z4522,Z7573,(R u79 Z749 79)⟩,⟨Z1785,(R (R Z5254 u20 20) u112 112),Z1785,Z1785⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6282 u116 116),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z200 1),Z3688,Z7080,(R u1 Z200 1)⟩,⟨(R u86 Z1112 86),(R Z4751 u20 20),(R Z7685 u116 116),(R u86 Z1112 86)⟩,⟨Z2016,Z5507,Z2016,Z2016⟩,⟨(R u26 Z2978 26),Z6452,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨Z373,Z3868,(R Z7170 u116 116),Z373⟩,⟨Z1341,(R Z4898 u112 112),Z7842,Z1341⟩,⟨Z2301,(R (R (R Z5839 u42 42) u106 106) u112 112),Z2301,Z2301⟩,⟨(R u127 Z3154 127),Z6594,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4163 u42 42) u106 106),(R (R Z7494 u88 88) u104 104),(R u15 Z619 15)⟩,⟨(R u26 Z1501 26),(R Z5058 u20 20),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2537 113),Z6050,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),Z6733,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3543,(R Z6957 u88 88),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),Z4640,Z7595,(R u15 Z766 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R (R (R Z5292 u20 20) u42 42) u106 106),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u63 Z2815 63),(R Z6338 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z247,Z3733,Z7099,Z247⟩,⟨Z1167,(R Z4776 u20 20),(R Z7713 u104 104),Z1167⟩,⟨Z2083,(R Z5643 u112 112),Z2083,Z2083⟩,⟨(R u63 Z3030 63),Z6500,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z3959 u112 112),Z7332,(R u65 Z434 65)⟩,⟨Z1382,(R (R Z4929 u20 20) u76 76),Z1382,Z1382⟩,⟨Z2351,(R Z5859 u112 112),Z2351,Z2351⟩,⟨Z3200,(R Z6631 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z659 79),(R Z4208 u20 20),(R Z7512 u88 88),(R u79 Z659 79)⟩,⟨(R u86 Z1540 86),Z5101,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2575 113),Z6084,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R Z3316 u112 112),(R Z6794 u88 88),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,Z6987,(R u1 Z91 1)⟩,⟨Z948,(R (R Z4672 u42 42) u106 106),(R Z7627 u116 116),Z948⟩,⟨(R u102 Z1905 102),Z5432,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2871,(R Z6382 u88 88),Z2871,Z2871⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3765,Z7118,(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R Z1208 u20 20) u22 22),(R (R Z4831 u42 42) u106 106),(R Z7745 u116 116),(R (R Z1208 u20 20) u22 22)⟩,⟨Z2135,Z5706,Z2135,Z2135⟩,⟨Z3085,Z6540,Z3085,Z3085⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4050 u76 76),(R (R Z7380 u104 104) u116 116),(R (R Z506 u76 76) u90 90)⟩,⟨Z1413,(R Z4965 u76 76),Z1413,Z1413⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5956,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3223,(R Z6652 u104 104),Z3223,Z3223⟩⟩,⟨⟨Z703,(R (R Z4342 u42 42) u106 106),(R Z7530 u88 88),Z703⟩,⟨Z1627,(R (R (R Z5174 u42 42) u106 106) u112 112),Z1627,Z1627⟩,⟨(R Z2668 u36 36),Z6131,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3357,Z6816,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z146,Z3642,(R Z7031 u116 116),Z146⟩,⟨(R (R Z1021 u88 88) u116 116),Z4728,Z7655,(R (R Z1021 u88 88) u116 116)⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R Z5481 u42 42) u106 106),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u49 Z2921 49),Z6412,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z3823,(R Z7138 u104 104),(R u79 Z341 79)⟩,⟨(R u26 Z1292 26),(R (R Z4876 u42 42) u106 106),(R Z7777 u104 104),(R u26 Z1292 26)⟩,⟨Z2236,(R (R Z5818 u42 42) u106 106),Z2236,Z2236⟩,⟨(R Z3118 u116 116),Z6563,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4110 u76 76),Z7413,(R u79 Z556 79)⟩,⟨Z1468,(R (R Z5032 u76 76) u112 112),Z1468,Z1468⟩,⟨(R u49 Z2514 49),(R Z6004 u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z6696,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4464,(R (R Z7550 u88 88) u104 104),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5216 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),Z6234,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3434,(R Z6864 u104 104),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z6900,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),Z4530,Z7577,(R u79 Z753 79)⟩,⟨(R Z1789 u36 36),(R Z5260 u20 20),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2788 86),Z6292,(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨(R u1 Z211 1),Z3692,(R Z7085 u88 88),(R u1 Z211 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z4757,Z7692,(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2025 u104 104),(R Z5604 u112 112),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3002,(R Z6468 u104 104),Z3002,Z3002⟩⟩,⟨⟨Z378,Z3876,(R Z7309 u88 88),Z378⟩,⟨Z1355,Z4902,(R Z7849 u116 116),Z1355⟩,⟨Z2312,(R (R (R Z5843 u42 42) u106 106) u112 112),Z2312,Z2312⟩,⟨(R u127 Z3165 127),(R Z6603 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4172,(R Z7499 u88 88),(R u15 Z630 15)⟩,⟨(R u26 Z1507 26),(R Z5065 u20 20),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2542 49),Z6062,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3269 63),Z6737,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3553,(R Z6964 u104 104),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z787 79),(R (R Z4652 u42 42) u106 106),Z7604,(R u79 Z787 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R Z5296 u20 20) u42 42) u106 106),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),(R Z6354 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z269 u38 38),Z3742,Z7105,(R Z269 u38 38)⟩,⟨(R Z1176 u88 88),(R Z4781 u20 20),(R Z7717 u104 104),(R Z1176 u88 88)⟩,⟨(R Z2104 u42 42),Z5651,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3049 127),Z6512,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z3982 u20 20),Z7348,(R u65 Z446 65)⟩,⟨Z1392,(R (R (R Z4933 u20 20) u76 76) u112 112),Z1392,Z1392⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5864 u112 112),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3208,(R Z6636 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z680,(R (R (R Z4226 u20 20) u42 42) u106 106),(R Z7517 u88 88),Z680⟩,⟨(R Z1549 u90 90),(R (R Z5131 u42 42) u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2597 49),Z6096,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3320,(R Z6801 u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3615,Z6993,(R u1 Z103 1)⟩,⟨Z952,Z4698,Z7632,Z952⟩,⟨Z1923,Z5441,Z1923,Z1923⟩,⟨Z2877,(R (R Z6392 u88 88) u116 116),Z2877,Z2877⟩⟩,⟨⟨Z300,Z3774,Z7122,Z300⟩,⟨(R u26 Z1242 26),Z4837,(R (R Z7751 u104 104) u116 116),(R u26 Z1242 26)⟩,⟨Z2197,(R (R Z5732 u42 42) u106 106),Z2197,Z2197⟩,⟨Z3091,(R Z6544 u104 104),Z3091,Z3091⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4064 u76 76),Z7390,(R (R Z510 u90 90) u106 106)⟩,⟨Z1438,(R (R Z4987 u76 76) u112 112),Z1438,Z1438⟩,⟨Z2465,(R Z5974 u88 88),Z2465,Z2465⟩,⟨Z3227,(R Z6664 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z710,Z4424,(R Z7537 u88 88),Z710⟩,⟨Z1631,(R Z5179 u112 112),Z1631,Z1631⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6142 u104 104),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3375,Z6824,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3649,Z7056,(R (R Z165 u20 20) u36 36)⟩,⟨Z1038,(R (R Z4734 u20 20) u76 76),Z7665,Z1038⟩,⟨(R (R u102 Z1976 102) u104 104),(R (R (R Z5490 u42 42) u106 106) u112 112),(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2932 49),Z6420,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z349,Z3831,Z7150,Z349⟩,⟨(R u26 (R u18 Z1296 18) 26),Z4882,(R Z7794 u116 116),(R u26 (R u18 Z1296 18) 26)⟩,⟨Z2241,(R (R Z5822 u42 42) u106 106),Z2241,Z2241⟩,⟨(R Z3122 u116 116),Z6568,(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z578,(R Z4118 u76 76),Z7445,Z578⟩,⟨Z1478,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1478,Z1478⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6016,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3253 127),(R Z6707 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4482,(R Z7557 u88 88),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5221 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),Z6244,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3452,(R Z6868 u104 104),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3462,(R Z6887 u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z742 79),(R Z4500 u112 112),(R Z7562 u88 88),(R u79 Z742 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5243 u20 20) u112 112),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2753,Z6260,Z2753,Z2753⟩⟩,⟨⟨(R u100 Z180 100),Z3666,(R Z7068 u88 88),(R u100 Z180 100)⟩,⟨(R u86 Z1053 86),(R Z4743 u76 76),(R (R Z7670 u104 104) u116 116),(R u86 Z1053 86)⟩,⟨Z1984,Z5496,Z1984,Z1984⟩,⟨(R u113 Z2952 113),Z6430,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z363,Z3854,(R Z7156 u104 104),Z363⟩,⟨(R u26 (R u18 Z1303 18) 26),(R (R Z4887 u42 42) u106 106),(R Z7825 u104 104),(R u26 (R u18 Z1303 18) 26)⟩,⟨Z2261,Z5831,Z2261,Z2261⟩,⟨(R u63 Z3128 63),(R Z6576 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z586,Z4140,Z7482,Z586⟩,⟨Z1491,(R (R Z5043 u76 76) u112 112),Z1491,Z1491⟩,⟨(R u113 Z2529 113),Z6026,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z6718,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R Z6947 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z759 15),Z4550,(R Z7585 u116 116),(R u15 Z759 15)⟩,⟨Z1808,(R Z5266 u20 20),Z1808,Z1808⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6311,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,(R Z7091 u88 88),(R u65 Z226 65)⟩,⟨Z1130,Z4765,Z7700,Z1130⟩,⟨Z2039,(R (R Z5632 u42 42) u106 106),Z2039,Z2039⟩,⟨(R (R Z3016 u90 90) u106 106),(R Z6484 u116 116),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3882,(R Z7318 u88 88),(R (R Z405 u88 88) u104 104)⟩,⟨Z1364,(R (R (R Z4914 u42 42) u76 76) u106 106),Z1364,Z1364⟩,⟨Z2338,(R (R (R Z5848 u42 42) u106 106) u112 112),Z2338,Z2338⟩,⟨Z3189,Z6616,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z645 79),Z4182,(R Z7504 u88 88),(R u79 Z645 79)⟩,⟨(R u26 Z1519 26),(R Z5072 u20 20),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u49 Z2547 49),Z6070,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3274 63),Z6742,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z6972,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z4660 u42 42) u106 106) u112 112),(R Z7614 u104 104),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1893 u38 38),(R Z5304 u20 20),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),(R Z6366 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z275,Z3758,Z7110,Z275⟩,⟨Z1190,(R (R Z4806 u42 42) u106 106),(R Z7727 u116 116),Z1190⟩,⟨Z2122,(R (R Z5688 u42 42) u106 106),Z2122,Z2122⟩,⟨(R u127 Z3061 127),Z6528,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,(R (R Z4022 u42 42) u106 106),Z7360,Z459⟩,⟨(R u26 Z1398 26),(R Z4954 u76 76),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨(R u102 Z2383 102),Z5872,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3215,(R (R Z6643 u104 104) u116 116),Z3215,Z3215⟩⟩,⟨⟨Z691,(R (R Z4239 u20 20) u112 112),(R Z7522 u88 88),Z691⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5145,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2610 49),Z6112,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3325,Z6808,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3620,Z7000,(R u65 Z118 65)⟩,⟨Z967,(R Z4714 u112 112),Z7642,Z967⟩,⟨(R u102 Z1959 102),Z5452,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6400 u88 88),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z318 15),Z3800,Z7127,(R u15 Z318 15)⟩,⟨Z1280,Z4851,Z7762,Z1280⟩,⟨Z2214,(R (R Z5737 u42 42) u106 106),Z2214,Z2214⟩,⟨Z3100,Z6555,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4094 u42 42) u76 76) u106 106),(R Z7401 u88 88),(R u15 Z518 15)⟩,⟨(R Z1445 u76 76),(R (R (R Z5005 u42 42) u76 76) u106 106),(R Z1445 u76 76),(R Z1445 u76 76)⟩,⟨Z2475,Z5992,Z2475,Z2475⟩,⟨(R u63 Z3235 63),(R Z6678 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z717,Z4446,(R (R Z7543 u88 88) u116 116),Z717⟩,⟨(R Z1654 u88 88),Z5190,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2706 49),Z6152,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3395,(R Z6832 u104 104),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3467,Z6891,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z746 79),Z4508,(R Z7566 u88 88),(R u79 Z746 79)⟩,⟨Z1765,(R Z5250 u20 20),Z1765,Z1765⟩,⟨(R Z2775 u22 22),Z6272,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z194,Z3682,(R Z7075 u104 104),Z194⟩,⟨Z1075,(R Z4748 u76 76),(R Z7679 u116 116),Z1075⟩,⟨Z2002,(R Z5504 u112 112),Z2002,Z2002⟩,⟨(R u113 Z2958 113),(R Z6440 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z367,Z3863,Z7166,Z367⟩,⟨(R u26 Z1307 26),Z4892,(R Z7829 u104 104),(R u26 Z1307 26)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5835,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3151 127),Z6588,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z590,Z4158,(R Z7491 u88 88),Z590⟩,⟨Z1497,(R (R Z5053 u76 76) u112 112),Z1497,Z1497⟩,⟨(R u113 Z2533 113),Z6040,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3262 127),Z6726,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3536,(R Z6954 u88 88),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),(R Z4634 u112 112),Z7592,(R u15 Z763 15)⟩,⟨(R u100 Z1853 100),(R Z5289 u20 20),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6323 u104 104),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3724,Z7096,(R u65 Z238 65)⟩,⟨Z1153,(R Z4771 u20 20),Z7708,Z1153⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5637 u42 42) u106 106),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3023 63),Z6494,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z421 1),Z3886,Z7323,(R u1 Z421 1)⟩,⟨Z1375,(R (R Z4924 u20 20) u76 76),Z1375,Z1375⟩,⟨Z2345,(R Z5853 u112 112),Z2345,Z2345⟩,⟨Z3197,Z6627,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z656 79),(R Z4194 u20 20),(R (R Z7509 u88 88) u116 116),(R u79 Z656 79)⟩,⟨(R u86 Z1534 86),(R Z5098 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z6076 u104 104),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 Z3295 127),Z6746,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3589,Z6981,(R Z87 u82 82)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4666 u42 42) u106 106),Z7623,(R (R Z940 u17 17) u20 20)⟩,⟨(R u102 Z1899 102),(R Z5310 u20 20),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2859,(R (R Z6374 u88 88) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3762,(R Z7115 u116 116),(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R Z1203 u20 20) u22 22),Z4811,Z7737,(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2131 u106 106),Z5700,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3073,Z6536,Z3073,Z3073⟩⟩,⟨⟨(R u26 Z473 26),Z4038,(R Z7377 u104 104),(R u26 Z473 26)⟩,⟨(R u26 Z1406 26),(R (R Z4962 u76 76) u112 112),(R u26 Z1406 26),(R u26 Z1406 26)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5922,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3220,(R Z6648 u104 104),Z3220,Z3220⟩⟩,⟨⟨Z695,(R Z4250 u20 20),(R Z7527 u88 88),Z695⟩,⟨Z1606,Z5169,Z1606,Z1606⟩,⟨(R u113 Z2635 113),Z6124,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3351,Z6812,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3637,(R Z7020 u104 104),(R u65 Z129 65)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),Z4722,Z7650,(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨(R u102 Z1969 102),(R Z5460 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6408,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z3814,(R Z7134 u116 116),(R u79 Z334 79)⟩,⟨(R Z1286 u90 90),Z4856,(R Z7766 u116 116),(R Z1286 u90 90)⟩,⟨Z2224,Z5750,Z2224,Z2224⟩,⟨Z3110,(R Z6559 u116 116),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z550 79),(R Z4104 u76 76),(R (R Z7408 u88 88) u116 116),(R u79 Z550 79)⟩,⟨Z1464,(R Z5011 u76 76),Z1464,Z1464⟩,⟨Z2479,Z6000,Z2479,Z2479⟩,⟨(R u63 Z3242 63),Z6686,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z721,(R Z4456 u112 112),(R (R Z7547 u88 88) u104 104),Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5211 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2717 49),Z6164,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3420,Z6838,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,Z6896,(R u65 Z22 65)⟩,⟨(R u79 Z750 79),(R (R Z4526 u42 42) u106 106),Z7574,(R u79 Z750 79)⟩,⟨(R Z1786 u36 36),(R Z5255 u20 20),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6284 u116 116),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z201 1),Z3689,(R Z7082 u88 88),(R u1 Z201 1)⟩,⟨(R u86 Z1122 86),Z4753,Z7687,(R u86 Z1122 86)⟩,⟨Z2019,Z5508,Z2019,Z2019⟩,⟨(R u26 Z2983 26),Z6454,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨Z374,Z3873,(R Z7171 u116 116),Z374⟩,⟨Z1343,(R Z4899 u112 112),(R Z7846 u116 116),Z1343⟩,⟨Z2302,(R (R Z5840 u42 42) u106 106),Z2302,Z2302⟩,⟨(R u127 Z3162 127),Z6596,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z4164 u42 42) u106 106),(R Z7496 u88 88),(R u15 Z620 15)⟩,⟨Z1503,(R Z5060 u20 20),Z1503,Z1503⟩,⟨(R u113 Z2538 113),Z6052,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z6734 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R Z6958 u88 88),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),Z4646,Z7596,(R u15 Z767 15)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R Z5293 u20 20) u42 42) u106 106),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2820 63),(R Z6340 u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z249,Z3735,(R Z7100 u104 104),Z249⟩,⟨Z1168,(R (R (R Z4777 u20 20) u42 42) u106 106),(R Z7714 u104 104),Z1168⟩,⟨Z2095,(R Z5647 u112 112),Z2095,Z2095⟩,⟨(R u63 Z3031 63),(R Z6506 u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3974 u76 76),(R Z7336 u104 104),(R u65 Z437 65)⟩,⟨Z1388,(R (R (R (R Z4930 u20 20) u42 42) u76 76) u106 106),Z1388,Z1388⟩,⟨Z2352,Z5860,Z2352,Z2352⟩,⟨Z3201,(R Z6632 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z660 79),(R Z4210 u20 20),(R Z7513 u88 88),(R u79 Z660 79)⟩,⟨(R u86 Z1541 86),(R (R Z5120 u42 42) u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6088,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3317,(R Z6795 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,Z6988,(R u1 Z92 1)⟩,⟨Z949,Z4682,Z7629,Z949⟩,⟨(R u102 Z1906 102),(R (R Z5436 u42 42) u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2872,(R Z6386 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u102 Z291 102),Z3767,Z7119,(R u102 Z291 102)⟩,⟨Z1235,(R Z4834 u112 112),Z7747,Z1235⟩,⟨Z2189,(R (R Z5725 u42 42) u106 106),Z2189,Z2189⟩,⟨Z3086,(R Z6541 u104 104),Z3086,Z3086⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4052 u76 76),(R Z7381 u104 104),(R (R Z507 u76 76) u106 106)⟩,⟨Z1425,(R Z4980 u76 76),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5960,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3224,Z6654,Z3224,Z3224⟩⟩,⟨⟨Z704,(R (R Z4344 u42 42) u106 106),(R (R Z7532 u88 88) u104 104),Z704⟩,⟨Z1628,(R (R Z5175 u42 42) u106 106),Z1628,Z1628⟩,⟨(R Z2669 u20 20),Z6132,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3359,Z6817,Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z152,Z3644,(R Z7034 u116 116),Z152⟩,⟨(R (R (R Z1022 u82 82) u88 88) u116 116),Z4730,Z7658,(R (R (R Z1022 u82 82) u88 88) u116 116)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5485,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u49 Z2926 49),Z6414,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3826,Z7143,(R u79 Z343 79)⟩,⟨(R u26 (R u18 Z1293 18) 26),Z4878,(R Z7781 u104 104),(R u26 (R u18 Z1293 18) 26)⟩,⟨Z2237,(R (R (R Z5819 u42 42) u106 106) u112 112),Z2237,Z2237⟩,⟨(R Z3119 u116 116),Z6564,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4112 u76 76),(R Z7416 u104 104),(R u79 Z557 79)⟩,⟨Z1469,(R Z5033 u76 76),Z1469,Z1469⟩,⟨(R u49 Z2515 49),Z6008,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z6700,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4466,(R (R Z7551 u88 88) u104 104),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5218 u20 20) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z6236,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3437,(R Z6865 u104 104),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z6922,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),Z4534,Z7578,(R u79 Z754 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z5261 u20 20) u42 42) u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z6294 u88 88),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3694,(R Z7086 u88 88),(R u1 Z212 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z4760,Z7693,(R (R u86 Z1126 86) u88 88)⟩,⟨(R Z2027 u104 104),Z5605,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3012 u106 106),Z6472,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z390,Z3878,(R Z7310 u88 88),Z390⟩,⟨Z1356,Z4903,(R Z7850 u116 116),Z1356⟩,⟨Z2313,(R (R Z5844 u42 42) u106 106),Z2313,Z2313⟩,⟨(R u127 Z3166 127),(R Z6604 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4174 u112 112),(R Z7500 u88 88),(R u15 Z631 15)⟩,⟨Z1510,(R (R (R Z5066 u20 20) u42 42) u106 106),Z1510,Z1510⟩,⟨(R u49 Z2543 49),Z6063,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3270 63),Z6738,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z6966,(R u1 Z44 1)⟩,⟨(R u79 Z792 79),(R (R Z4654 u42 42) u106 106),(R Z7609 u116 116),(R u79 Z792 79)⟩,⟨Z1871,(R (R (R Z5297 u20 20) u42 42) u106 106),Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6358 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3745,Z7106,(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1177 u88 88),(R Z4782 u20 20),Z7718,(R Z1177 u88 88)⟩,⟨(R Z2105 u42 42),(R (R Z5656 u42 42) u106 106),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3050 127),Z6514,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3998,Z7352,(R u65 Z447 65)⟩,⟨Z1393,(R (R Z4934 u20 20) u76 76),Z1393,Z1393⟩,⟨(R (R Z2370 u38 38) u42 42),Z5866,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3210,(R Z6638 u104 104),Z3210,Z3210⟩⟩,⟨⟨Z686,(R (R (R Z4227 u20 20) u42 42) u106 106),(R Z7518 u88 88),Z686⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5135,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6099,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3321,(R Z6802 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R Z6994 u104 104),(R u1 Z104 1)⟩,⟨Z953,Z4704,Z7633,Z953⟩,⟨(R u102 Z1955 102),Z5443,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2878,(R Z6394 u88 88),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z308 15),Z3793,Z7123,(R u15 Z308 15)⟩,⟨(R Z1261 u17 17),Z4838,(R Z7752 u104 104),(R Z1261 u17 17)⟩,⟨Z2198,(R (R Z5733 u42 42) u106 106),Z2198,Z2198⟩,⟨Z3093,Z6547,Z3093,Z3093⟩⟩,⟨⟨(R (R (R Z511 u76 76) u90 90) u106 106),(R Z4072 u76 76),Z7391,(R (R (R Z511 u76 76) u90 90) u106 106)⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z4988 u76 76),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨Z2466,Z5978,Z2466,Z2466⟩,⟨Z3228,Z6668,Z3228,Z3228⟩⟩,⟨⟨Z713,Z4426,(R Z7538 u88 88),Z713⟩,⟨Z1644,Z5180,Z1644,Z1644⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6143 u104 104),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3378,(R Z6826 u116 116),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3651,Z7057,(R (R Z166 u20 20) u36 36)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4736 u76 76),Z7666,(R (R Z1046 u17 17) u22 22)⟩,⟨Z1977,(R (R Z5491 u42 42) u106 106),Z1977,Z1977⟩,⟨(R u113 Z2940 113),(R Z6422 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z353,Z3832,Z7151,Z353⟩,⟨(R u26 (R u18 Z1297 18) 26),(R (R Z4883 u42 42) u106 106),Z7796,(R u26 (R u18 Z1297 18) 26)⟩,⟨Z2242,Z5823,Z2242,Z2242⟩,⟨(R Z3123 u116 116),Z6570,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z579,(R Z4120 u76 76),(R Z7446 u104 104),Z579⟩,⟨Z1479,(R (R (R (R Z5038 u42 42) u76 76) u106 106) u112 112),Z1479,Z1479⟩,⟨(R u113 Z2525 113),(R Z6018 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),(R Z6708 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4484,(R (R Z7558 u88 88) u116 116),(R u15 Z734 15)⟩,⟨Z1712,(R Z5236 u20 20),Z1712,Z1712⟩,⟨(R u113 Z2743 113),Z6248,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3454,(R Z6881 u116 116),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,Z6888,(R u1 Z8 1)⟩,⟨(R u79 Z743 79),Z4502,(R Z7563 u88 88),(R u79 Z743 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5244 u20 20),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2755,Z6262,Z2755,Z2755⟩⟩,⟨⟨(R u100 Z183 100),Z3668,Z7070,(R u100 Z183 100)⟩,⟨(R u86 Z1057 86),(R (R (R Z4744 u42 42) u76 76) u106 106),(R Z7671 u104 104),(R u86 Z1057 86)⟩,⟨Z1990,Z5497,Z1990,Z1990⟩,⟨(R u113 Z2953 113),Z6432,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z364,Z3858,(R Z7157 u104 104),Z364⟩,⟨(R u26 Z1304 26),(R (R Z4888 u42 42) u106 106),(R Z7826 u104 104),(R u26 Z1304 26)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5832 u112 112),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3136 63),Z6580,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z587,Z4142,(R Z7483 u116 116),Z587⟩,⟨Z1494,(R Z5044 u76 76),Z1494,Z1494⟩,⟨(R u113 Z2530 113),Z6028,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6719,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R Z6948 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R (R Z4622 u42 42) u106 106),Z7586,(R u15 Z760 15)⟩,⟨Z1817,(R Z5267 u20 20),Z1817,Z1817⟩,⟨(R u102 Z2796 102),Z6314,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,(R (R Z7092 u88 88) u116 116),(R u65 Z227 65)⟩,⟨Z1135,Z4766,Z7701,Z1135⟩,⟨Z2040,(R (R Z5633 u42 42) u106 106),Z2040,Z2040⟩,⟨(R (R Z3017 u90 90) u106 106),Z6488,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z406,Z3883,(R Z7319 u88 88),Z406⟩,⟨Z1366,(R (R Z4917 u76 76) u112 112),Z1366,Z1366⟩,⟨Z2342,(R (R (R Z5849 u42 42) u106 106) u112 112),Z2342,Z2342⟩,⟨Z3194,(R Z6618 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),Z4184,(R (R Z7505 u88 88) u104 104),(R u79 Z646 79)⟩,⟨(R u86 Z1528 86),Z5091,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6072,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3291 127),Z6743,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z6975 u104 104),(R u65 Z66 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4662 u42 42) u106 106),(R (R Z7615 u104 104) u116 116),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨(R Z1894 u38 38),(R (R Z5307 u20 20) u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6368 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u86 Z276 86),Z3759,(R Z7111 u104 104),(R u86 Z276 86)⟩,⟨Z1191,Z4807,Z7729,Z1191⟩,⟨Z2125,(R (R (R Z5689 u42 42) u106 106) u112 112),Z2125,Z2125⟩,⟨(R u127 Z3062 127),Z6532,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z4024 u42 42) u106 106),Z7361,(R u26 Z462 26)⟩,⟨Z1400,(R Z4955 u76 76),Z1400,Z1400⟩,⟨(R u102 Z2394 102),Z5882,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3216,(R (R Z6644 u104 104) u116 116),Z3216,Z3216⟩⟩,⟨⟨Z692,(R (R Z4240 u20 20) u112 112),(R Z7523 u88 88),Z692⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5147,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z6114 u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3326,Z6809,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3632,(R Z7017 u104 104),(R u65 Z126 65)⟩,⟨Z969,(R Z4716 u112 112),(R Z7645 u104 104),Z969⟩,⟨(R u102 Z1960 102),Z5453,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),Z6402,(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z320 15),Z3810,Z7128,(R u15 Z320 15)⟩,⟨(R Z1282 u90 90),(R (R Z4852 u42 42) u106 106),(R Z7763 u116 116),(R Z1282 u90 90)⟩,⟨Z2217,Z5740,Z2217,Z2217⟩,⟨Z3101,Z6556,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4096 u42 42) u76 76) u106 106),(R (R Z7404 u88 88) u104 104),(R u15 Z519 15)⟩,⟨(R (R Z1446 u76 76) u90 90),(R (R Z5008 u76 76) u112 112),(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2476,Z5994,Z2476,Z2476⟩,⟨(R u63 Z3236 63),(R Z6680 u116 116),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z718,Z4448,(R Z7544 u88 88),Z718⟩,⟨Z1655,Z5191,Z1655,Z1655⟩,⟨(R u49 Z2707 49),Z6156,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3397,Z6835,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,Z6892,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),Z4510,Z7567,(R u79 Z747 79)⟩,⟨Z1782,(R (R (R Z5251 u20 20) u42 42) u106 106),Z1782,Z1782⟩,⟨(R (R Z2776 u22 22) u38 38),Z6276,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,Z7077,(R u1 Z195 1)⟩,⟨(R u86 Z1110 86),(R Z4749 u76 76),Z7680,(R u86 Z1110 86)⟩,⟨Z2003,(R Z5505 u112 112),Z2003,Z2003⟩,⟨Z2961,Z6442,Z2961,Z2961⟩⟩,⟨⟨Z369,Z3864,(R Z7167 u116 116),Z369⟩,⟨(R u26 (R u18 Z1308 18) 26),(R Z4894 u112 112),(R (R Z7831 u104 104) u116 116),(R u26 (R u18 Z1308 18) 26)⟩,⟨Z2295,Z5836,Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6590 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z591,Z4160,(R Z7492 u88 88),Z591⟩,⟨Z1499,(R Z5054 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2534 113),Z6042,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3263 127),Z6727,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3540,(R Z6955 u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),(R Z4636 u112 112),Z7593,(R u15 Z764 15)⟩,⟨(R u100 Z1859 100),(R Z5290 u20 20),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2806,Z6330,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z239 65),Z3725,Z7097,(R u65 Z239 65)⟩,⟨Z1154,(R Z4772 u20 20),(R Z7709 u116 116),Z1154⟩,⟨(R (R Z2053 u36 36) u38 38),(R Z5639 u112 112),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u63 Z3024 63),Z6495,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z3907 u20 20),(R Z7325 u104 104),(R u1 Z424 1)⟩,⟨Z1376,(R (R Z4925 u20 20) u76 76),Z1376,Z1376⟩,⟨Z2347,Z5855,Z2347,Z2347⟩,⟨Z3198,Z6628,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z657 79),(R Z4202 u20 20),(R Z7510 u88 88),(R u79 Z657 79)⟩,⟨(R u86 Z1535 86),Z5099,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2572 113),Z6080,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3297 127),Z6747,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z88,Z3591,Z6982,Z88⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4668 u42 42) u106 106),(R Z7624 u116 116),(R (R Z941 u17 17) u20 20)⟩,⟨(R u102 Z1900 102),(R Z5311 u20 20),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2860,(R (R Z6376 u88 88) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R u86 Z287 86),Z3763,Z7116,(R u86 Z287 86)⟩,⟨(R (R Z1204 u20 20) u22 22),Z4812,Z7739,(R (R Z1204 u20 20) u22 22)⟩,⟨(R Z2133 u106 106),(R Z5702 u112 112),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3079,Z6538,Z3079,Z3079⟩⟩,⟨⟨(R u26 Z476 26),Z4042,(R Z7378 u104 104),(R u26 Z476 26)⟩,⟨(R u26 Z1407 26),(R Z4963 u76 76),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5926 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3221,(R Z6650 u104 104),Z3221,Z3221⟩⟩,⟨⟨Z696,(R Z4251 u20 20),(R (R Z7528 u88 88) u116 116),Z696⟩,⟨Z1617,(R (R Z5172 u42 42) u106 106),Z1617,Z1617⟩,⟨(R u113 Z2636 113),Z6128,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3352,Z6813,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3639,(R Z7021 u104 104),(R u65 Z130 65)⟩,⟨(R (R (R Z1019 u82 82) u88 88) u116 116),Z4724,Z7651,(R (R (R Z1019 u82 82) u88 88) u116 116)⟩,⟨(R u102 Z1970 102),Z5462,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2912,Z6410,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z3816,Z7135,(R u79 Z335 79)⟩,⟨Z1287,Z4857,(R Z7767 u116 116),Z1287⟩,⟨Z2229,Z5751,Z2229,Z2229⟩,⟨Z3113,(R Z6560 u116 116),Z3113,Z3113⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4106 u76 76) u112 112),(R Z7410 u88 88),(R u79 Z551 79)⟩,⟨Z1465,(R (R (R Z5029 u42 42) u76 76) u106 106),Z1465,Z1465⟩,⟨(R u49 Z2509 49),(R Z6002 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3247 63),Z6688,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z722,Z4458,(R (R Z7548 u88 88) u104 104),Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5214 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6167,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3432,(R Z6841 u104 104),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z6898 u116 116),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R (R Z4527 u42 42) u106 106),(R Z7575 u116 116),(R u79 Z751 79)⟩,⟨(R Z1787 u36 36),(R Z5256 u20 20),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2783 86),Z6288,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u1 Z206 1),Z3690,(R Z7083 u88 88),(R u1 Z206 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z4755,Z7688,(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2022,(R (R Z5591 u42 42) u106 106),Z2022,Z2022⟩,⟨(R Z2986 u42 42),Z6456,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z375,Z3874,Z7172,Z375⟩,⟨Z1349,(R Z4900 u112 112),(R Z7847 u116 116),Z1349⟩,⟨Z2303,(R (R Z5841 u42 42) u106 106),Z2303,Z2303⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4168,(R Z7497 u88 88),(R u15 Z621 15)⟩,⟨Z1504,(R Z5061 u20 20),Z1504,Z1504⟩,⟨(R u113 Z2540 113),Z6056,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),Z6735,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3547,Z6960,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z768 15),Z4648,(R Z7598 u104 104),(R u15 Z768 15)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R (R (R Z5294 u20 20) u42 42) u106 106) u112 112),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u63 Z2826 63),Z6342,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z258,Z3739,Z7102,Z258⟩,⟨Z1171,(R Z4778 u20 20),(R (R Z7715 u104 104) u116 116),Z1171⟩,⟨Z2096,(R Z5649 u112 112),Z2096,Z2096⟩,⟨(R u63 Z3037 63),(R Z6507 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z3976 u76 76),Z7341,(R u65 Z440 65)⟩,⟨Z1389,(R (R Z4931 u20 20) u76 76),Z1389,Z1389⟩,⟨Z2358,Z5861,Z2358,Z2358⟩,⟨Z3202,(R Z6634 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z669,(R Z4222 u20 20),(R Z7514 u88 88),Z669⟩,⟨Z1542,Z5124,Z1542,Z1542⟩,⟨Z2594,(R Z6090 u116 116),Z2594,Z2594⟩,⟨Z3318,(R Z6796 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3613,Z6991,(R u1 Z101 1)⟩,⟨Z950,Z4692,(R Z7630 u116 116),Z950⟩,⟨(R u102 Z1907 102),(R Z5439 u112 112),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2873,(R Z6388 u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3769,Z7120,(R u102 (R u86 Z292 86) 102)⟩,⟨(R u26 Z1236 26),Z4835,(R Z7749 u104 104),(R u26 Z1236 26)⟩,⟨Z2191,(R Z5728 u112 112),Z2191,Z2191⟩,⟨Z3087,(R Z6542 u104 104),Z3087,Z3087⟩⟩,⟨⟨(R (R (R Z508 u76 76) u90 90) u106 106),(R (R Z4054 u20 20) u76 76),(R Z7382 u104 104),(R (R (R Z508 u76 76) u90 90) u106 106)⟩,⟨Z1427,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1427,Z1427⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5968,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3225,Z6656,Z3225,Z3225⟩⟩,⟨⟨Z707,(R Z4354 u112 112),(R Z7534 u88 88),Z707⟩,⟨Z1629,(R (R Z5176 u42 42) u106 106),Z1629,Z1629⟩,⟨(R (R Z2670 u20 20) u36 36),Z6136,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3372,Z6818,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3645,Z7036,(R Z163 u36 36)⟩,⟨Z1023,Z4732,Z7659,Z1023⟩,⟨(R (R u102 Z1974 102) u104 104),(R (R Z5488 u42 42) u106 106),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u49 Z2927 49),Z6416,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3829,Z7144,(R u79 Z344 79)⟩,⟨(R u26 Z1294 26),Z4880,(R Z7788 u116 116),(R u26 Z1294 26)⟩,⟨Z2238,(R (R Z5820 u42 42) u106 106),Z2238,Z2238⟩,⟨Z3120,Z6566,Z3120,Z3120⟩⟩,⟨⟨(R Z562 u76 76),(R Z4114 u76 76),Z7429,(R Z562 u76 76)⟩,⟨Z1470,(R Z5035 u76 76),Z1470,Z1470⟩,⟨(R u49 Z2516 49),Z6010,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3251 127),(R Z6702 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4468,(R Z7552 u88 88),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5219 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6240 u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3439,(R (R Z6866 u104 104) u116 116),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R Z6925 u104 104),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4538 u112 112),(R Z7581 u104 104),(R u79 Z755 79)⟩,⟨(R u100 Z1797 100),(R Z5262 u20 20),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u102 Z2791 102),Z6298,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3696,(R Z7087 u88 88),(R u1 Z213 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z4761 u42 42) u106 106),(R Z7694 u116 116),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R Z2028 u104 104),Z5606,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3013 u90 90),Z6476,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R Z401 u104 104),Z3879,(R (R Z7313 u88 88) u104 104),(R Z401 u104 104)⟩,⟨Z1361,(R (R Z4904 u20 20) u76 76),(R Z7852 u116 116),Z1361⟩,⟨Z2318,(R (R Z5845 u42 42) u106 106),Z2318,Z2318⟩,⟨Z3175,Z6608,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z632 15),(R Z4176 u112 112),(R Z7501 u88 88),(R u15 Z632 15)⟩,⟨(R u26 Z1512 26),(R (R Z5069 u20 20) u112 112),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2544 49),Z6064,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3271 63),Z6739,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3564,(R Z6968 u116 116),(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4656 u42 42) u106 106),Z7611,(R (R Z810 u76 76) u112 112)⟩,⟨Z1885,(R (R Z5299 u20 20) u112 112),Z1885,Z1885⟩,⟨(R u127 Z2841 127),(R Z6362 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3746,Z7107,(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1179 u88 88),(R Z4783 u20 20),(R Z7724 u116 116),(R Z1179 u88 88)⟩,⟨(R Z2107 u42 42),Z5660,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3051 127),Z6516,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4002,Z7353,(R u65 Z449 65)⟩,⟨Z1394,(R (R Z4935 u20 20) u76 76),Z1394,Z1394⟩,⟨(R (R Z2373 u38 38) u42 42),Z5867,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3211,(R Z6639 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z688,(R Z4232 u20 20),(R (R Z7519 u88 88) u116 116),Z688⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5137,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2606 49),Z6100,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3322,(R (R Z6803 u88 88) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,Z6996,(R u65 Z115 65)⟩,⟨Z961,Z4708,(R Z7636 u104 104),Z961⟩,⟨(R u102 Z1956 102),(R (R Z5447 u42 42) u106 106),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2883,(R Z6396 u88 88),Z2883,Z2883⟩⟩,⟨⟨(R u15 Z309 15),Z3794,Z7124,(R u15 Z309 15)⟩,⟨Z1273,(R (R Z4842 u42 42) u106 106),(R Z7753 u104 104),Z1273⟩,⟨Z2203,(R (R (R Z5734 u42 42) u106 106) u112 112),Z2203,Z2203⟩,⟨Z3094,Z6548,Z3094,Z3094⟩⟩,⟨⟨Z512,(R Z4076 u76 76),Z7397,Z512⟩,⟨(R Z1442 u90 90),(R Z4989 u76 76),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨Z2468,Z5980,Z2468,Z2468⟩,⟨Z3229,Z6672,Z3229,Z3229⟩⟩,⟨⟨Z714,Z4438,(R (R Z7539 u88 88) u104 104),Z714⟩,⟨Z1645,(R Z5183 u112 112),Z1645,Z1645⟩,⟨Z2700,(R Z6144 u104 104),Z2700,Z2700⟩,⟨Z3380,Z6827,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3661,Z7058,(R (R Z167 u20 20) u36 36)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4738 u76 76),(R Z7667 u104 104),(R (R Z1048 u17 17) u22 22)⟩,⟨Z1978,(R (R Z5492 u42 42) u106 106),Z1978,Z1978⟩,⟨(R u113 Z2943 113),(R Z6423 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z356,Z3842,(R Z7153 u104 104),Z356⟩,⟨(R u26 Z1298 26),(R (R Z4884 u42 42) u106 106),(R Z7798 u104 104),(R u26 Z1298 26)⟩,⟨Z2248,Z5825,Z2248,Z2248⟩,⟨Z3124,Z6572,Z3124,Z3124⟩⟩,⟨⟨Z580,(R Z4122 u20 20),(R Z7450 u116 116),Z580⟩,⟨Z1480,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1480,Z1480⟩,⟨(R u113 Z2526 113),(R Z6020 u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6711,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4488 u42 42) u106 106),(R Z7559 u88 88),(R u15 Z735 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5239 u20 20),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u113 Z2744 113),Z6250,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3456,(R Z6882 u116 116),Z3456,Z3456⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37227 ok37227)
