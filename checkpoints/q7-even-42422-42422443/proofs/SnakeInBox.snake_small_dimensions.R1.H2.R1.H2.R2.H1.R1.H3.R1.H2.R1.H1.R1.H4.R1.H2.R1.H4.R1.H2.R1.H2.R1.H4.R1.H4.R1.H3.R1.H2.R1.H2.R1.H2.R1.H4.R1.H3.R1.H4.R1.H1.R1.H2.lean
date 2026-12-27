import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1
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
private def s21305 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8265006115321614434320) (lf 57349) (lf 57349)) (node (lf 3154452497) (lf 1004410478170505224) (lf 3154452497) (lf 3154452497)) (node (lf 121510733455517) (lf 1044926379994693652) (lf 121510733455517) (lf 121510733455517)) (lf 3309867)) (node (node (lf 9887652997286160605188) (lf 9298122869240100470812) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1597507) (lf 891803992060379174) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 972870983906459690) (lf 66528037642281) (lf 66528037642281)) (lf 3539297)) (node (node (lf 14496825480) (lf 1008926169741606952) (lf 14496825480) (lf 14496825480)) (node (lf 12322848423038629232654) (lf 1044957722250641476) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2023543) (lf 1044956066809086012) (lf 2023543) (lf 2023543)) (lf 107214061027368)) (node (node (lf 319523) (lf 9298167921729048674362) (lf 319523) (lf 319523)) (node (lf 119311441748167) (lf 1044909887320457224) (lf 119311441748167) (lf 119311441748167)) (lf 2056439) (lf 1008922877850550356))) (node (node (node (lf 1597587) (lf 9150666003643397701648) (lf 1597587) (lf 1597587)) (node (lf 11289920813158002606098) (lf 882810539720867852) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1827035) (lf 115454224334868) (lf 1827035) (lf 1827035)) (lf 3178821)) (node (node (lf 5301985295) (lf 963864884028997672) (lf 5301985295) (lf 5301985295)) (node (lf 6912860231) (lf 909820589593149482) (lf 6912860231) (lf 6912860231)) (node (lf 16846250155) (lf 120952453562424) (lf 16846250155) (lf 16846250155)) (lf 3252619)) (node (node (lf 33537050976269) (lf 7896071249239915102252) (lf 33537050976269) (lf 33537050976269)) (node (lf 1728595) (lf 1004421477716131914) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259417176) (lf 8560280149878373056580) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 1080971124496269356)) (node (node (lf 126456052375686) (lf 8855419045659984740416) (lf 126456052375686) (lf 126456052375686)) (node (lf 6510288981) (lf 8560280116893024223240) (lf 6510288981) (lf 6510288981)) (lf 8658034785) (lf 1135043458626453624))) (node (node (node (lf 4764803079) (lf 8855211860285916020764) (lf 4764803079) (lf 4764803079)) (node (lf 94905178124558541550600218) (lf 122606686879764) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 876647) (lf 972892974139195412) (lf 876647) (lf 876647)) (lf 3293515)) (node (node (lf 1204243) (lf 864791188308672552) (lf 1204243) (lf 1204243)) (node (lf 7047159877) (lf 108858027065400) (lf 7047159877) (lf 7047159877)) (node (lf 16175194319) (lf 111057922768952) (lf 16175194319) (lf 16175194319)) (lf 3359103)) (node (node (lf 778267) (lf 7822284274044454305838) (lf 778267) (lf 778267)) (node (lf 8929206032956583854226) (lf 1044956066809110620) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8255332443) (lf 8117513259410799607882) (lf 8255332443) (lf 8255332443)) (lf 954870335600754742)) (node (node (lf 129205167038635) (lf 8265105231896812109908) (lf 129205167038635) (lf 129205167038635)) (node (lf 1794139) (lf 972854491232010252) (lf 1794139) (lf 1794139)) (lf 3162371) (lf 954842291477217296))) (node (node (node (lf 9731907717) (lf 7896071240443822080028) (lf 9731907717) (lf 9731907717)) (node (lf 532543) (lf 118753631862804) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 972868784883171366) (lf 7047274567) (lf 7047274567)) (lf 3490135)) (node (node (lf 1237139) (lf 1080969471201902632) (lf 1237139) (lf 1237139)) (node (lf 14698504331) (lf 127556167467068) (lf 14698504331) (lf 14698504331)) (node (lf 7718199347) (lf 909835981346619452) (lf 7718199347) (lf 7718199347)) (lf 1080971122617221136)) (node (node (lf 8191210140627507527822) (lf 7822284278442500816950) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832804051) (lf 747672308961034248) (lf 14832804051) (lf 14832804051)) (lf 114852675792889672121417788) (lf 963877535526600768)) (node (node (lf 11611234445) (lf 9298276023513268551766) (lf 11611234445) (lf 11611234445)) (node (lf 68725987057755) (lf 7969885229540465754124) (lf 68725987057755) (lf 68725987057755)) (lf 3277077) (lf 7084333429808762830864)))) (node (node (node (node (lf 155655) (lf 7822347307946563190800) (lf 155655) (lf 155655)) (node (lf 7583686673) (lf 909801897895477256) (lf 7583686673) (lf 7583686673)) (node (lf 139103322218709) (lf 4026990612) (lf 139103322218709) (lf 139103322218709)) (lf 3309875)) (node (node (lf 11610988683) (lf 8855446047466539712540) (lf 11610988683) (lf 11610988683)) (node (lf 680003) (lf 972868785353195558) (lf 680003) (lf 680003)) (node (lf 136905372803303) (lf 8117450191423830261802) (lf 136905372803303) (lf 136905372803303)) (lf 3211625)) (node (node (lf 6107389979) (lf 1135030259721961512) (lf 6107389979) (lf 6107389979)) (node (lf 16040714439) (lf 909835982755938374) (lf 16040714439) (lf 16040714439)) (node (lf 7986667575) (lf 8117459212916736180292) (lf 7986667575) (lf 7986667575)) (lf 113262784528424)) (node (node (lf 1409156) (lf 7896134310629814681664) (lf 1409156) (lf 1409156)) (node (lf 9076798002144061571270) (lf 8117450172732132589576) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2023663) (lf 981902379597906006))) (node (node (node (lf 4630585349) (lf 819740897712603164) (lf 4630585349) (lf 4630585349)) (node (lf 93696104730989123407757334) (lf 909804096918732812) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12987084341976450695256) (lf 7248248852) (lf 12987084341976450695256) (lf 12987084341976450695256)) (lf 3342661)) (node (node (lf 11745222791) (lf 1116987273641295912) (lf 11745222791) (lf 11745222791)) (node (lf 118211393151111) (lf 93465736896554) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314408036) (lf 972885277557686328) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3449251)) (node (node (lf 85837127663781805736280084) (lf 9298023798844391161900) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 102158438020456222141603906) (lf 1044957722653294666) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070709319761976) (lf 8117477228414757322822) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 878307492130979886)) (node (node (lf 7046766631) (lf 9298167925027583557696) (lf 7046766631) (lf 7046766631)) (node (lf 12691900407449987498068) (lf 76969840640012) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 8657838145) (lf 6862891436130552741904))) (node (node (node (lf 11208302727) (lf 7895990175650529263644) (lf 11208302727) (lf 11208302727)) (node (lf 137451705688218) (lf 14965735444) (lf 137451705688218) (lf 137451705688218)) (node (lf 1990887) (lf 990910671452045332) (lf 1990887) (lf 1990887)) (lf 3440975)) (node (node (lf 14161207443) (lf 1116992771199516712) (lf 14161207443) (lf 14161207443)) (node (lf 1477229060987322376) (lf 14966161464) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16040911055) (lf 115455969345592) (lf 16040911055) (lf 16040911055)) (lf 3506559)) (node (node (lf 1319063) (lf 9150449847353957941294) (lf 1319063) (lf 1319063)) (node (lf 48933972369477) (lf 127550597431391) (lf 48933972369477) (lf 48933972369477)) (node (lf 16980599003) (lf 8117540285406610391122) (lf 16980599003) (lf 16980599003)) (lf 1116999922186387510)) (node (node (lf 1053944578930204810) (lf 9150566961834990714964) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 104576584825608357357895706) (lf 882782497342455820) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293443) (lf 1080943082922639376))) (node (node (node (lf 5033517067) (lf 9150449837458353291292) (lf 5033517067) (lf 5033517067)) (node (lf 1581247) (lf 127556167467028) (lf 1581247) (lf 1581247)) (node (lf 16577798375) (lf 1044926379994873894) (lf 16577798375) (lf 16577798375)) (lf 3490139)) (node (node (lf 12282159251) (lf 1008919572671741992) (lf 12282159251) (lf 12282159251)) (node (lf 1810635) (lf 891820484734795844) (lf 1810635) (lf 1810635)) (node (lf 16577880275) (lf 1044943972181000252) (lf 16577880275) (lf 16577880275)) (lf 878297595318222876)) (node (node (lf 6509830173) (lf 9298023804341949300790) (lf 6509830173) (lf 6509830173)) (node (lf 14832804037) (lf 74770817679368) (lf 14832804037) (lf 14832804037)) (lf 1056887) (lf 1116999922857476160)) (node (node (lf 96218744414351) (lf 9298276025712291807322) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 7969903243938975268876) (lf 68725718605853) (lf 68725718605853)) (lf 3522845) (lf 8855220860888101011472)))) (node (node (node (node (lf 1138821) (lf 8265096187314162008080) (lf 1138821) (lf 1138821)) (node (lf 4362444817) (lf 1004423672310235144) (lf 4362444817) (lf 4362444817)) (node (lf 14832803997) (lf 115454224302100) (lf 14832803997) (lf 14832803997)) (lf 3522875)) (node (node (lf 11611021453) (lf 9298239962830412316700) (lf 11611021453) (lf 11611021453)) (node (lf 1728707) (lf 1044926379995160614) (lf 1728707) (lf 1728707)) (node (lf 16644907238) (lf 111055640952882) (lf 16644907238) (lf 16644907238)) (lf 3260781)) (node (node (lf 14698127515) (lf 7084333445201925619756) (lf 14698127515) (lf 14698127515)) (node (lf 1695889) (lf 1004423676470984774) (lf 1695889) (lf 1695889)) (node (lf 16712130743) (lf 909834884116725828) (lf 16712130743) (lf 16712130743)) (lf 123158389325864)) (node (node (lf 88859811120682653817520134) (lf 9298086860234290741312) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9076798001593970114710) (lf 8117459179931387346952) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1958079) (lf 1135024766928781398))) (node (node (node (lf 9463472261) (lf 954848888546983964) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974220062870) (lf 990868890211549196) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12987084341976450662432) (lf 1044942872669356052) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3260743)) (node (node (lf 1187857) (lf 864786790262095912) (lf 1187857) (lf 1187857)) (node (lf 1035945575395639430) (lf 122609640030258) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788191944845590572) (lf 945864778902454328) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3187075)) (node (node (lf 990879889489084556) (lf 9150666019036560490540) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 120410953392339) (lf 1004423677276291154) (lf 120410953392339) (lf 120410953392339)) (node (lf 17249018089) (lf 8560235114981610897478) (lf 17249018089) (lf 17249018089)) (lf 981891932828155950)) (node (node (lf 7046766601) (lf 8043735292514105196622) (lf 7046766601) (lf 7046766601)) (node (lf 136904298930391) (lf 8560036924712169029644) (lf 136904298930391) (lf 136904298930391)) (lf 17249050817) (lf 8855139796094808195088))) (node (node (node (lf 11208417415) (lf 7084369465202851627036) (lf 11208417415) (lf 11208417415)) (node (lf 68723839311931) (lf 107758515421204) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990851) (lf 120953527566356) (lf 1990851) (lf 1990851)) (lf 3195219)) (node (node (lf 10182981046450943836164) (lf 1080966172666970152) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 58829979639883) (lf 108858027065404) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 1044956066809086008) (lf 1974385) (lf 1974385)) (lf 878297594512916496)) (node (node (lf 1269911) (lf 8265105211006091182126) (lf 1269911) (lf 1269911)) (node (lf 46734814781461) (lf 7305541231908302716936) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846250203) (lf 990910672525819992) (lf 16846250203) (lf 16846250203)) (lf 954870335869190202)) (node (node (lf 3020251149) (lf 9298167936022699835476) (lf 3020251149) (lf 3020251149)) (node (lf 138003407790235) (lf 1044912086343712780) (lf 138003407790235) (lf 138003407790235)) (lf 3178765) (lf 6715389541134645952528))) (node (node (node (lf 13624369291) (lf 9298086840443081441308) (lf 13624369291) (lf 13624369291)) (node (lf 1581121) (lf 14966161428) (lf 1581121) (lf 1581121)) (node (lf 16040911015) (lf 8560235097389424853030) (lf 16040911015) (lf 16040911015)) (lf 3342685)) (node (node (lf 14429905047) (lf 1008922871206674472) (lf 14429905047) (lf 14429905047)) (node (lf 14832722061) (lf 945863680263340100) (lf 14832722061) (lf 14832722061)) (node (lf 2040051) (lf 990902974870536252) (lf 2040051) (lf 2040051)) (lf 927848736091652124)) (node (node (lf 1319069) (lf 9150666024534118629430) (lf 1319069) (lf 1319069)) (node (lf 65426915254355) (lf 972852292208754696) (lf 65426915254355) (lf 65426915254355)) (lf 974959) (lf 981897981551394894)) (node (node (lf 1071961176664260750) (lf 630578720997998600) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 68725718556701) (lf 8560262104693537964044) (lf 68725718556701) (lf 68725718556701)) (lf 3490079) (lf 8264961079325340647440)))) (node (node (node (node (lf 1204359) (lf 9150548910053085855760) (lf 1204359) (lf 1204359)) (node (lf 7583834153) (lf 76972189450252) (lf 7583834153) (lf 7583834153)) (node (lf 778331) (lf 7248216084) (lf 778331) (lf 778331)) (lf 3440961)) (node (node (lf 11611119757) (lf 837764092583575592) (lf 11611119757) (lf 11611119757)) (node (lf 14295801989) (lf 105014769418282) (lf 14295801989) (lf 14295801989)) (node (lf 7181262891) (lf 107756703416376) (lf 7181262891) (lf 7181262891)) (lf 3441009)) (node (node (lf 14698111115) (lf 9150404810258172526636) (lf 14698111115) (lf 14698111115)) (node (lf 1843345) (lf 108858899685446) (lf 1843345) (lf 1843345)) (node (lf 16577781943) (lf 945863681135755332) (lf 16577781943) (lf 16577781943)) (lf 878297596391964716)) (node (node (lf 127005875298439) (lf 8265105220901695832128) (lf 127005875298439) (lf 127005875298439)) (node (lf 66526426882133) (lf 8560199052099731406856) (lf 66526426882133) (lf 66526426882133)) (lf 8658067569) (lf 1080987068958376032))) (node (node (node (lf 13221601413) (lf 1080949679992406044) (lf 13221601413) (lf 13221601413)) (node (lf 66524816023593) (lf 1044957718492545036) (lf 66524816023593) (lf 66524816023593)) (node (lf 9445746397716005191840) (lf 990900775847247892) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162443)) (node (node (lf 9731956873) (lf 1080959575597105192) (lf 9731956873) (lf 9731956873)) (node (lf 4765294601) (lf 12818284600) (lf 4765294601) (lf 4765294601)) (node (lf 7584210991) (lf 108858899480632) (lf 7584210991) (lf 7584210991)) (lf 3416479)) (node (node (lf 120957017759884) (lf 7084387489496965791790) (lf 120957017759884) (lf 120957017759884)) (node (lf 120410953375891) (lf 990910671653404760) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153058410315186392) (lf 8560280150977884684358) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 1135014320159031342)) (node (node (lf 102816082665643) (lf 8855401038958056620110) (lf 102816082665643) (lf 102816082665643)) (node (lf 15101272277) (lf 76969840934924) (lf 15101272277) (lf 15101272277)) (lf 17248952545) (lf 819734300642836496))) (node (node (node (lf 1122313) (lf 9150422815860589019164) (lf 1122313) (lf 1122313)) (node (lf 68723839311917) (lf 111057050353684) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693637) (lf 91263492096038) (lf 7315693637) (lf 7315693637)) (lf 3359063)) (node (node (lf 1243039678521843716) (lf 954868679756480552) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 12175328513094792527882) (lf 115455096930364) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 13577380161132323242088) (lf 972885277557686332) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 954870333050617872)) (node (node (lf 1237135) (lf 9150593962542034059310) (lf 1237135) (lf 1237135)) (node (lf 51132995510293) (lf 74770817384456) (lf 51132995510293) (lf 51132995510293)) (lf 2072701) (lf 1080971125435793466)) (node (node (lf 4094009357) (lf 8855446079352376918102) (lf 4094009357) (lf 4094009357)) (node (lf 9224371956933029609626) (lf 7969876222341210996748) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221) (lf 8264916043329066860560))) (node (node (node (lf 24740957921293) (lf 9150539909450900865052) (lf 24740957921293) (lf 24740957921293)) (node (lf 96718788228421268288241696) (lf 122606687027238) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 1044926380263669798) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 118757994446984) (lf 1008923970718318632) (lf 118757994446984) (lf 118757994446984)) (node (lf 120959836651660) (lf 990899676537126980) (lf 120959836651660) (lf 120959836651660)) (node (lf 2072825) (lf 1044950569250865212) (lf 2072825) (lf 2072825)) (lf 1080971123422527516)) (node (node (lf 1581217) (lf 8855301948771138011194) (lf 1581217) (lf 1581217)) (node (lf 47834326425623) (lf 882780298319200264) (lf 47834326425623) (lf 47834326425623)) (lf 2105591) (lf 1135020368882270286)) (node (node (lf 4362461229) (lf 747672311309844488) (lf 4362461229) (lf 4362461229)) (node (lf 123709890978005) (lf 91263491948564) (lf 123709890978005) (lf 123709890978005)) (lf 3309863) (lf 7600923328666862616592))))) (node (node (node (node (node (lf 90117) (lf 8855301925681393827856) (lf 90117) (lf 90117)) (node (lf 7583686697) (lf 891817738707189768) (lf 7583686697) (lf 7583686697)) (node (lf 16980353243) (lf 93462246801428) (lf 16980353243) (lf 16980353243)) (lf 3211569)) (node (node (lf 9731940491) (lf 8265123215508996046876) (lf 9731940491) (lf 9731940491)) (node (lf 565315) (lf 1004411579695415334) (lf 565315) (lf 565315)) (node (lf 7584161833) (lf 1044928579018129450) (lf 7584161833) (lf 7584161833)) (lf 3162467)) (node (node (lf 1269787) (lf 1080983764853276712) (lf 1269787) (lf 1269787)) (node (lf 12322920488879339945998) (lf 107764958199876) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8121147507) (lf 120953527566396) (lf 8121147507) (lf 8121147507)) (lf 107214597963816)) (node (node (lf 352291) (lf 9298239979323086733370) (lf 352291) (lf 352291)) (node (lf 135804250415315) (lf 74774038937608) (lf 135804250415315) (lf 135804250415315)) (lf 2056431) (lf 1080980471888609364))) (node (node (node (lf 873778601320824964) (lf 9298239956233342550032) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 11289920815357025861650) (lf 882782499154460684) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1827031) (lf 118753161871380) (lf 1827031) (lf 1827031)) (lf 3227973)) (node (node (lf 9731956875) (lf 981879282806915112) (lf 9731956875) (lf 9731956875)) (node (lf 5302181895) (lf 1004423674591936554) (lf 5302181895) (lf 5302181895)) (node (lf 15772246187) (lf 127550328635448) (lf 15772246187) (lf 15772246187)) (lf 3375481)) (node (node (lf 51129237020685) (lf 8265006130714777223212) (lf 51129237020685) (lf 51129237020685)) (node (lf 50033618231379) (lf 990902975072010314) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710259286072) (lf 990899677409542212) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 1116999921515298860)) (node (node (lf 1035927981531652230) (lf 9298140903429819285568) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 66526963769429) (lf 1044909887589253128) (lf 66526963769429) (lf 66526963769429)) (lf 8658034753) (lf 702640709391581200))) (node (node (node (lf 4765048839) (lf 9150359765465805717532) (lf 4765048839) (lf 4765048839)) (node (lf 138001260044443) (lf 122606955347988) (lf 138001260044443) (lf 138001260044443)) (node (lf 942187) (lf 990907372917112852) (lf 942187) (lf 942187)) (lf 3342667)) (node (node (lf 3422724115) (lf 963870381587218472) (lf 3422724115) (lf 3422724115)) (node (lf 5973254153) (lf 122608834625592) (lf 5973254153) (lf 5973254153)) (node (lf 16175194287) (lf 972892974139195448) (lf 16175194287) (lf 16175194287)) (lf 3383707)) (node (node (lf 188431) (lf 7896071250339426730030) (lf 188431) (lf 188431)) (node (lf 8929206034056095482002) (lf 1044957723861254236) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255135803) (lf 945866979670638666) (lf 8255135803) (lf 8255135803)) (lf 981891933365026870)) (node (node (lf 129204227498123) (lf 8855401042256591503444) (lf 129204227498123) (lf 129204227498123)) (node (lf 51133398278219) (lf 990868890009927692) (lf 51133398278219) (lf 51133398278219)) (lf 3187075) (lf 963849490866176016))) (node (node (node (lf 79174032212100) (lf 8043645193033766928412) (lf 79174032212100) (lf 79174032212100)) (node (lf 516155) (lf 122610042732564) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 1044926379994841126) (lf 7047274535) (lf 7047274535)) (lf 3277145)) (node (node (lf 1237127) (lf 1116998268757737512) (lf 1237127) (lf 1237127)) (node (lf 120410416439435) (lf 127550328922172) (lf 120410416439435) (lf 120410416439435)) (node (lf 2023667) (lf 945864778902454332) (lf 2023667) (lf 2023667)) (lf 1116999919636250640)) (node (node (lf 1318945) (lf 8265006136212335362102) (lf 1318945) (lf 1318945)) (node (lf 14295916741) (lf 8117315064743311228936) (lf 14295916741) (lf 14295916741)) (lf 16980599005) (lf 981891934036115520)) (node (node (lf 11611226252) (lf 8855446081551400173658) (lf 11611226252) (lf 11611226252)) (node (lf 53332555816989) (lf 8560181039900245147660) (lf 53332555816989) (lf 53332555816989)) (lf 3293461) (lf 7822203192758487072784)))) (node (node (node (node (lf 155659) (lf 7896134284241535614992) (lf 155659) (lf 155659)) (node (lf 4362444841) (lf 945830694914506760) (lf 4362444841) (lf 4362444841)) (node (lf 16980386013) (lf 107756703383572) (lf 16980386013) (lf 16980386013)) (lf 3359031)) (node (node (lf 9731940485) (lf 9150593952646429409308) (lf 9731940485) (lf 9731940485)) (node (lf 1614019) (lf 1004421475300212774) (lf 1614019) (lf 1614019)) (node (lf 136355549880550) (lf 972870985248866346) (lf 136355549880550) (lf 136355549880550)) (lf 3178861)) (node (node (lf 10537361555) (lf 1117024657037197352) (lf 10537361555) (lf 10537361555)) (node (lf 8781650092016033906830) (lf 1004418178912763974) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130803) (lf 8560181070686570725444) (lf 16712130803) (lf 16712130803)) (lf 116561319460904)) (node (node (lf 1368103) (lf 8043708263219759530048) (lf 1368103) (lf 1368103)) (node (lf 8191327264458147414166) (lf 8560172030501967134728) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023647) (lf 1008923977362178134))) (node (node (node (lf 1409392645) (lf 837755296490520604) (lf 1409392645) (lf 1409392645)) (node (lf 104465886920854) (lf 945832893937762316) (lf 104465886920854) (lf 104465886920854)) (node (lf 12986944728738600517664) (lf 945863679390810132) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162439)) (node (node (lf 13892706439) (lf 1135001672419213352) (lf 13892706439) (lf 13892706439)) (node (lf 1035945575865442498) (lf 14965768242) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 110016824881924623630630956) (lf 990899676335603768) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3473785)) (node (node (lf 85837127663781805736280076) (lf 8855364991469339918380) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 102157552558725185994768402) (lf 111057922941002) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16712130793) (lf 909835983628353606) (lf 16712130793) (lf 16712130793)) (lf 927848737299611694)) (node (node (lf 57728185999399) (lf 9150666030031676768320) (lf 57728185999399) (lf 57728185999399)) (node (lf 123709622509781) (lf 972854491231715340) (lf 123709622509781) (lf 123709622509781)) (lf 17249050873) (lf 7084252365015470014480))) (node (node (node (lf 13355786375) (lf 8264925057125391384604) (lf 13355786375) (lf 13355786375)) (node (lf 1126004372998013082) (lf 6375833620) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1892547) (lf 1044953867785797652) (lf 1892547) (lf 1892547)) (lf 3457359)) (node (node (lf 14161240211) (lf 1135007169977434152) (lf 14161240211) (lf 14161240211)) (node (lf 1477237858288320520) (lf 107764957872188) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 16040911023) (lf 990910671452045368) (lf 16040911023) (lf 16040911023)) (lf 3539327)) (node (node (lf 1319055) (lf 9298023799943902789678) (lf 1319055) (lf 1319055)) (node (lf 48933972369429) (lf 127558314983528) (lf 48933972369429) (lf 48933972369429)) (node (lf 16980598971) (lf 8560280157574954451026) (lf 16980598971) (lf 16980598971)) (lf 1135014320695902262)) (node (node (lf 1053944579064422538) (lf 9298140914424935563348) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 138003542139091) (lf 891789696731414540) (lf 138003542139091) (lf 138003542139091)) (lf 3318163) (lf 1116971880478474256))) (node (node (node (lf 11476770955) (lf 9298023790048298139676) (lf 11476770955) (lf 11476770955)) (node (lf 1564859) (lf 127550328922132) (lf 1564859) (lf 1564859)) (node (lf 15638257863) (lf 7969876236634862157862) (lf 15638257863) (lf 15638257863)) (lf 3178845)) (node (node (lf 14429642899) (lf 1080977167783411752) (lf 14429642899) (lf 14429642899)) (node (lf 1663117) (lf 1004411581708681284) (lf 1663117) (lf 1663117)) (node (lf 16846315731) (lf 108858899480636) (lf 16846315731) (lf 16846315731)) (lf 878301993364799516)) (node (node (lf 4362346513) (lf 9150539923744552026166) (lf 4362346513) (lf 4362346513)) (node (lf 990910679573217476) (lf 882780298319167496) (lf 990910679573217476) (lf 990910679573217476)) (lf 1056879) (lf 1135014321366990912)) (node (node (lf 131403384971431) (lf 9298240000213807661152) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057749) (lf 8117477196528920117260) (lf 68725987057749) (lf 68725987057749)) (lf 3359007) (lf 9150368766067990708240)))) (node (node (node (node (lf 1204357) (lf 8855391997673941401616) (lf 1204357) (lf 1204357)) (node (lf 7583834157) (lf 1044940126038065160) (lf 7583834157) (lf 7583834157)) (node (lf 16980353181) (lf 118753161838612) (lf 16980353181) (lf 16980353181)) (lf 3326269)) (node (node (lf 95118293049477) (lf 9298275991627431346204) (lf 95118293049477) (lf 95118293049477)) (node (lf 1613893) (lf 91266713640998) (lf 1613893) (lf 1613893)) (node (lf 16644964585) (lf 127550328635442) (lf 16644964585) (lf 16644964585)) (lf 3309933)) (node (node (lf 12550627475) (lf 8855220876281263800364) (lf 12550627475) (lf 12550627475)) (node (lf 16175079631) (lf 1044943978019749958) (lf 16175079631) (lf 16175079631)) (node (lf 16577880279) (lf 7969939303522319876164) (lf 16577880279) (lf 16577880279)) (lf 131954482479144)) (node (node (lf 100617059360903) (lf 7896161332227578953792) (lf 100617059360903) (lf 100617059360903)) (node (lf 1777753) (lf 8560181037701221892104) (lf 1777753) (lf 1777753)) (lf 9445859000902036996286) (lf 1008926176385433690))) (node (node (node (lf 1122437) (lf 963856087935942684) (lf 1122437) (lf 1122437)) (node (lf 35737953558569) (lf 1004423672578670604) (lf 35737953558569) (lf 35737953558569)) (node (lf 15101305049) (lf 107759387836436) (lf 15101305049) (lf 15101305049)) (lf 3375433)) (node (node (lf 1140973581) (lf 954858784151683112) (lf 1140973581) (lf 1140973581)) (node (lf 8486466157489704943750) (lf 122610311200818) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429788193594314358828) (lf 972886377069330488) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3219847)) (node (node (lf 120957017759898) (lf 9298239971626505338924) (lf 120957017759898) (lf 120957017759898)) (node (lf 133605092925651) (lf 1044950569250971730) (lf 133605092925651) (lf 133605092925651)) (node (lf 17249018073) (lf 8117540278809540624454) (lf 17249018073) (lf 17249018073)) (lf 1008913530592428078)) (node (node (lf 1400875) (lf 8265096221399022469198) (lf 1400875) (lf 1400875)) (node (lf 15101272279) (lf 765688906493804556) (lf 15101272279) (lf 15101272279)) (lf 17249018097) (lf 9297861653864642740240))) (node (node (node (lf 13355901063) (lf 9150404801462079504412) (lf 13355901063) (lf 13355901063)) (node (lf 33539064438813) (lf 122608700391444) (lf 33539064438813) (lf 33539064438813)) (node (lf 133056612319426) (lf 765703199876530214) (lf 133056612319426) (lf 133056612319426)) (lf 3227987)) (node (node (lf 1243039678521843730) (lf 1116994970222805032) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 50033081278475) (lf 122608834625596) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211053) (lf 120953527566392) (lf 7584211053) (lf 7584211053)) (lf 878301992559493136)) (node (node (lf 1269903) (lf 9150548926545760272430) (lf 1269903) (lf 1269903)) (node (lf 51133264076869) (lf 8559919828922833928200) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846250171) (lf 1044953868054364248) (lf 16846250171) (lf 16846250171)) (lf 963877535123947578)) (node (node (lf 7315234859) (lf 8265123247394833252438) (lf 7315234859) (lf 7315234859)) (node (lf 9224371956933029675210) (lf 76973062193164) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3244301) (lf 7084324422609508073488))) (node (node (node (lf 13624500363) (lf 7896161312436369653788) (lf 13624500363) (lf 13624500363)) (node (lf 4362575929) (lf 860280998456541222) (lf 4362575929) (lf 4362575929)) (node (lf 16577781959) (lf 8560262118987189125158) (lf 16577781959) (lf 16577781959)) (lf 3318163)) (node (node (lf 14563860617) (lf 1080980466318344232) (lf 14563860617) (lf 14563860617)) (node (lf 1810629) (lf 1004418178778546244) (lf 1810629) (lf 1810629)) (node (lf 2072819) (lf 1044946171204288572) (lf 2072819) (lf 2072819)) (lf 954870333855924252)) (node (node (lf 10805813393) (lf 7600923351756606799930) (lf 10805813393) (lf 10805813393)) (node (lf 48934106587159) (lf 990866690986672136) (lf 48934106587159) (lf 48934106587159)) (lf 909407) (lf 1008919579315667022)) (node (node (lf 1071961176664227982) (lf 74773166194696) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12839492374438441861204) (lf 972854492574449676) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3522847) (lf 9150404794865009737744)))) (node (node (node (node (lf 1597575) (lf 8265123208911926280208) (lf 1597575) (lf 1597575)) (node (lf 7583637521) (lf 122604941901836) (lf 7583637521) (lf 7583637521)) (node (lf 778327) (lf 107756703416340) (lf 778327) (lf 778327)) (lf 3506497)) (node (node (lf 6346382602072256233604) (lf 864785690750451752) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 116561454579844) (lf 882810541734133802) (lf 116561454579844) (lf 116561454579844)) (node (lf 16040943819) (lf 108856349261880) (lf 16040943819) (lf 16040943819)) (lf 3457393)) (node (node (lf 14698373275) (lf 9150422824656682041388) (lf 14698373275) (lf 14698373275)) (node (lf 1974417) (lf 122608834936902) (lf 1974417) (lf 1974417)) (node (lf 16577650871) (lf 8117540277710028996676) (lf 16577650871) (lf 16577650871)) (lf 878307491996762156)) (node (node (lf 100067236438150) (lf 8855401031261475225664) (lf 100067236438150) (lf 100067236438150)) (node (lf 6510288983) (lf 7969939270536971042824) (lf 6510288983) (lf 6510288983)) (lf 8658067553) (lf 1117015865977405536))) (node (node (node (lf 1613957) (lf 1116978477548240924) (lf 1613957) (lf 1613957)) (node (lf 1531963) (lf 76973062479884) (lf 1531963) (lf 1531963)) (node (lf 843877) (lf 945866977925742612) (lf 843877) (lf 843877)) (lf 3195211)) (node (node (lf 9731940489) (lf 1116988373152940072) (lf 9731940489) (lf 9731940489)) (node (lf 7047159879) (lf 107764957872184) (lf 7047159879) (lf 7047159879)) (node (lf 7449731119) (lf 972888576092618808) (lf 7449731119) (lf 7449731119)) (lf 3473789)) (node (node (lf 270359) (lf 8855274920576303972398) (lf 270359) (lf 270359)) (node (lf 8929206034056162730178) (lf 1004423677678944344) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2056315) (lf 990900776921169990) (lf 2056315) (lf 2056315)) (lf 878304194132918326)) (node (node (lf 96218878664843) (lf 8265123242996786741326) (lf 96218878664843) (lf 96218878664843)) (node (lf 16711885013) (lf 891789696731381772) (lf 16711885013) (lf 16711885013)) (lf 17248952513) (lf 837748699420753936))) (node (node (node (lf 2751602697) (lf 9297996768450533867548) (lf 2751602697) (lf 2751602697)) (node (lf 68723839311901) (lf 122609103093780) (lf 68723839311901) (lf 68723839311901)) (node (lf 1603340847951945796) (lf 882796790993584166) (lf 1603340847951945796) (lf 1603340847951945796)) (lf 3408215)) (node (node (lf 1237015) (lf 963875879145439272) (lf 1237015) (lf 1237015)) (node (lf 12175328519691862294538) (lf 118753631862844) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175194345) (lf 990899676335603772) (lf 16175194345) (lf 16175194345)) (lf 963877532305375248)) (node (node (lf 1564823) (lf 9150666020136072118318) (lf 1564823) (lf 1564823)) (node (lf 119311307530437) (lf 972852292208459784) (lf 119311307530437) (lf 119311307530437)) (lf 68727732019261) (lf 1116999922454822970)) (node (node (lf 7315365933) (lf 9150593984532266614870) (lf 7315365933) (lf 7315365933)) (node (lf 9224371956382669815962) (lf 8560172032700990390284) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457297) (lf 8855211853688846254096))) (node (node (node (lf 9887652990688889487364) (lf 9298113862040845713436) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12953567392) (lf 105014501015590) (lf 12953567392) (lf 12953567392)) (node (lf 1908841) (lf 909820588183715882) (lf 1908841) (lf 1908841)) (lf 3473761)) (node (node (lf 14496825494) (lf 1080981565829988392) (lf 14496825494) (lf 14496825494)) (node (lf 1695823) (lf 1004423676336767044) (lf 1695823) (lf 1695823)) (node (lf 2040021) (lf 990910671452045372) (lf 2040021) (lf 2040021)) (lf 1116999920441557020)) (node (node (lf 1843361) (lf 9150449853951027707962) (lf 1843361) (lf 1843361)) (node (lf 103367511432038939215151174) (lf 891787497708158984) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2105583) (lf 963886874261880899)) (node (node (lf 3154485265) (lf 1004393985495842824) (lf 3154485265) (lf 3154485265)) (node (lf 15101305051) (lf 945847186716147732) (lf 15101305051) (lf 15101305051)) (lf 3162411) (lf 7822284257551779889168))))) (node (node (node (node (node (lf 155653) (lf 9150449830861283524624) (lf 155653) (lf 155653)) (node (lf 4362461201) (lf 891787499385962504) (lf 4362461201) (lf 4362461201)) (node (lf 14832853149) (lf 3758506004) (lf 14832853149) (lf 14832853149)) (lf 3195187)) (node (node (lf 95118293049483) (lf 9150566931048665137180) (lf 95118293049483) (lf 95118293049483)) (node (lf 581699) (lf 909818390569893926) (lf 581699) (lf 581699)) (node (lf 8121032745) (lf 93465736609834) (lf 8121032745) (lf 8121032745)) (lf 3342691)) (node (node (lf 3959660571) (lf 1080987063388209192) (lf 3959660571) (lf 3959660571)) (node (lf 12322920488879339913230) (lf 107759388057668) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 8121147479) (lf 127550597431356) (lf 8121147479) (lf 8121147479)) (lf 107214866432040)) (node (node (lf 417827) (lf 9298276008120105762874) (lf 417827) (lf 417827)) (node (lf 119311441748119) (lf 7305793433487435923464) (lf 119311441748119) (lf 119311441748119)) (lf 2056415) (lf 1117009268907638868))) (node (node (node (lf 872488965) (lf 774704900767809564) (lf 872488965) (lf 872488965)) (node (lf 31339772796967) (lf 1004410478438940684) (lf 31339772796967) (lf 31339772796967)) (node (lf 1827023) (lf 120952453562388) (lf 1827023) (lf 1827023)) (lf 3260741)) (node (node (lf 11745239183) (lf 1008900880973791272) (lf 11745239183) (lf 11745239183)) (node (lf 98531217821735768159698950) (lf 1044940128319766570) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498567338) (lf 891820483057057848) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408249)) (node (node (lf 51131384569877) (lf 8855301941074556616748) (lf 51131384569877) (lf 51131384569877)) (node (lf 63228026200147) (lf 1004423676739420234) (lf 63228026200147) (lf 63228026200147)) (node (lf 13872496543862660726840) (lf 1044942872938086468) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 1135014320024813612)) (node (node (lf 3825541159) (lf 8855446067257749012544) (lf 3825541159) (lf 3825541159)) (node (lf 8120901717) (lf 747674506507747340) (lf 8120901717) (lf 8120901717)) (lf 8657969249) (lf 6346382602065745772560))) (node (node (node (lf 9597689991) (lf 6862972507520915324956) (lf 9597689991) (lf 9597689991)) (node (lf 104466155389082) (lf 14965686292) (lf 104466155389082) (lf 104466155389082)) (node (lf 106994141370981130044981282) (lf 1044950569250865172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3359055)) (node (node (lf 5570207763) (lf 1008906378532012072) (lf 5570207763) (lf 5570207763)) (node (lf 7046995977) (lf 111063492804664) (lf 7046995977) (lf 7046995977)) (node (lf 16040943823) (lf 990907372917112888) (lf 16040943823) (lf 16040943823)) (lf 3408255)) (node (node (lf 86441664369572614215221262) (lf 8265006131814288850990) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1744981) (lf 120953527591004) (lf 1744981) (lf 1744981)) (node (lf 16980599027) (lf 8117540281008563880010) (lf 16980599027) (lf 16980599027)) (lf 1008913531129298998)) (node (node (lf 837765199746654346) (lf 9150548947436481200212) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 67626072694859) (lf 1044912086343680012) (lf 67626072694859) (lf 67626072694859)) (lf 3219847) (lf 981863889644093456))) (node (node (node (lf 2885787659) (lf 8265006121918684200988) (lf 2885787659) (lf 2885787659)) (node (lf 516151) (lf 120952655151124) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 972868784883204134) (lf 6912794663) (lf 6912794663)) (lf 3359067)) (node (node (lf 1499287) (lf 1135012667535654952) (lf 1499287) (lf 1499287)) (node (lf 8634058124478159274122) (lf 127558314950716) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2056435) (lf 972886377069330492) (lf 2056435) (lf 2056435)) (lf 1135014318145765392)) (node (node (lf 2214830097) (lf 8855301946572114755638) (lf 2214830097) (lf 2214830097)) (node (lf 14832836821) (lf 8560036922513145774088) (lf 14832836821) (lf 14832836821)) (lf 17249050845) (lf 1008913531800387648)) (node (node (lf 1433647) (lf 9150593986731289870426) (lf 1433647) (lf 1433647)) (node (lf 68725718605909) (lf 891789699281633292) (lf 68725718605909) (lf 68725718605909)) (lf 3326229) (lf 7895990169053459496976)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043708236831480463376) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3020234769) (lf 972852292678778888) (lf 3020234769) (lf 3020234769)) (node (lf 15101304989) (lf 108856349229076) (lf 15101304989) (lf 15101304989)) (lf 3424567)) (node (node (lf 95118293082253) (lf 9298167905236374257692) (lf 95118293082253) (lf 95118293082253)) (node (lf 1630403) (lf 990883183862710310) (lf 1630403) (lf 1630403)) (node (lf 136355549880550) (lf 118753161838642) (lf 136355549880550) (lf 136355549880550)) (lf 3195245)) (node (node (lf 10537361547) (lf 1135039055815114792) (lf 10537361547) (lf 10537361547)) (node (lf 1843407) (lf 1004421477447696454) (lf 1843407) (lf 1843407)) (node (lf 16712130791) (lf 891820485607211076) (lf 16712130791) (lf 16712130791)) (lf 117660831105064)) (node (node (lf 30239724216359) (lf 8855365002464456196160) (lf 30239724216359) (lf 30239724216359)) (node (lf 9076798002144061571222) (lf 882780301003620360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023615) (lf 1080981571400237142))) (node (node (node (lf 4630618117) (lf 864776894657396764) (lf 4630618117) (lf 4630618117)) (node (lf 135252682399910) (lf 972854491702034444) (lf 135252682399910) (lf 135252682399910)) (node (lf 106390194929471084095537184) (lf 972885277557686292) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3211591)) (node (node (lf 13892968591) (lf 819750793317302312) (lf 13892968591) (lf 13892968591)) (node (lf 963883583311200390) (lf 107764957872178) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13429734148749317144620) (lf 1044942872669356088) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3506553)) (node (node (lf 121506572230797) (lf 8855401020266358947884) (lf 121506572230797) (lf 121506572230797)) (node (lf 102158438002440724053245970) (lf 1004421478253002834) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130777) (lf 7969939304621831503942) (lf 16712130777) (lf 16712130777)) (lf 954870335063883822)) (node (node (lf 3825541129) (lf 9298239982621621616704) (lf 3825541129) (lf 3825541129)) (node (lf 136903762043093) (lf 7969741114352389636108) (lf 136903762043093) (lf 136903762043093)) (lf 17249050865) (lf 7822122127965194256400))) (node (node (node (lf 11208351879) (lf 8855220867485170778140) (lf 11208351879) (lf 11208351879)) (node (lf 35738222026797) (lf 14965768212) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 118754504278036) (lf 1990891) (lf 1990891)) (lf 3490127)) (node (node (lf 115459056910483) (lf 864793387331960872) (lf 115459056910483) (lf 115459056910483)) (node (lf 1477237858288304136) (lf 107758515421244) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 16040714415) (lf 1044953867785797688) (lf 16040714415) (lf 16040714415)) (lf 107215269134371)) (node (node (lf 1564833) (lf 8265096203806836424750) (lf 1564833) (lf 1564833)) (node (lf 51132995625029) (lf 630578718649188360) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315739) (lf 990907373990936658) (lf 16846315739) (lf 16846315739)) (lf 878307492936286266)) (node (node (lf 1417261) (lf 8855446078252865290324) (lf 1417261) (lf 1417261)) (node (lf 121510733439131) (lf 972854491232043020) (lf 121510733439131) (lf 121510733439131)) (lf 3326211) (lf 1134986279256391696))) (node (node (node (lf 11476787339) (lf 8043708243428550230044) (lf 11476787339) (lf 11476787339)) (node (lf 1564855) (lf 127558314950676) (lf 1564855) (lf 1564855)) (node (lf 15638257831) (lf 8560172046994641551398) (lf 15638257831) (lf 15638257831)) (lf 3244381)) (node (node (lf 12282159239) (lf 1117005965339246632) (lf 12282159239) (lf 12282159239)) (node (lf 14832722117) (lf 909834883244310596) (lf 14832722117) (lf 14832722117)) (node (lf 16980582643) (lf 945866977925742652) (lf 16980582643) (lf 16980582643)) (lf 878304192388087836)) (node (node (lf 6509830161) (lf 9150548930943806783542) (lf 6509830161) (lf 6509830161)) (node (lf 1761367) (lf 891787497708126216) (lf 1761367) (lf 1761367)) (lf 1056863) (lf 954876383787122766)) (node (node (lf 855780147877691534) (lf 9298276029010826690656) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 53332555767837) (lf 945832894810177548) (lf 53332555767837) (lf 53332555767837)) (lf 3408159) (lf 9297942718657935556624)))) (node (node (node (node (lf 1597573) (lf 8265105194513416765456) (lf 1597573) (lf 1597573)) (node (lf 7583670289) (lf 1044909887320743944) (lf 7583670289) (lf 7583670289)) (node (lf 9298167940976811344028) (lf 120952453529620) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3350935)) (node (node (lf 10537246853) (lf 783720896249823272) (lf 10537246853) (lf 10537246853)) (node (lf 6778691653) (lf 122606687453222) (lf 6778691653) (lf 6778691653)) (node (lf 7315742795) (lf 990899676335603762) (lf 7315742795) (lf 7315742795)) (lf 3342701)) (node (node (lf 14698111123) (lf 7084369473998944649260) (lf 14698111123) (lf 14698111123)) (node (lf 16174932113) (lf 1044943972181205062) (lf 16174932113) (lf 16174932113)) (node (lf 16577880247) (lf 8117513256112264724548) (lf 16577880247) (lf 16577880247)) (lf 136352529055784)) (node (node (lf 127005875364007) (lf 8855392024062220468288) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332287348821) (lf 891787500258377736) (lf 53332287348821) (lf 53332287348821)) (lf 2105473) (lf 1080983770423492698))) (node (node (node (lf 13221568645) (lf 981870486713860124) (lf 13221568645) (lf 13221568645)) (node (lf 66524816023607) (lf 1044940126306500620) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248821465) (lf 909835981346619412) (lf 17248821465) (lf 17248821465)) (lf 3424585)) (node (node (lf 1140957193) (lf 963865983540641832) (lf 1140957193) (lf 1140957193)) (node (lf 5973270597) (lf 127558314950706) (lf 5973270597) (lf 5973270597)) (node (lf 1957999) (lf 990900775847247928) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 990879889489084556) (lf 9298276000423524368428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 118211795902611) (lf 1044957723190165586) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712016089) (lf 8560262136579375169606) (lf 16712016089) (lf 16712016089)) (lf 1080971124630487086)) (node (node (lf 90068884478223274941366282) (lf 8855392031758801862734) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16711885015) (lf 765688909715030028) (lf 16711885015) (lf 16711885015)) (lf 17249018081) (lf 774698303698042896))) (node (node (node (lf 13356032135) (lf 8264979100320919928860) (lf 13356032135) (lf 13356032135)) (node (lf 68723570860061) (lf 108858027065364) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315726437) (lf 990883183661039654) (lf 7315726437) (lf 7315726437)) (lf 3277139)) (node (node (lf 1243039678052057092) (lf 1135009369000722472) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12175328519692063694914) (lf 111063492804668) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7584211049) (lf 127550597431352) (lf 7584211049) (lf 7584211049)) (lf 878307490117713936)) (node (node (lf 1564827) (lf 8265123225404600696878) (lf 1564827) (lf 1564827)) (node (lf 51133264076821) (lf 630578721870413832) (lf 51133264076821) (lf 51133264076821)) (lf 16846119099) (lf 981891933633462330)) (node (node (lf 59927477723179) (lf 9150566962934502342742) (lf 59927477723179) (lf 59927477723179)) (node (lf 8191345281055680184474) (lf 7305793435686459179020) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260685) (lf 7822194185559232315408))) (node (node (node (lf 1155085) (lf 8043735265026314502172) (lf 1155085) (lf 1155085)) (node (lf 4362543137) (lf 105014500933670) (lf 4362543137) (lf 4362543137)) (node (lf 16577781927) (lf 972868786225610790) (lf 16577781927) (lf 16577781927)) (lf 3375457)) (node (node (lf 14563942537) (lf 1117009263874179112) (lf 14563942537) (lf 14563942537)) (node (lf 1613965) (lf 972885278027612228) (lf 1613965) (lf 1613965)) (node (lf 1990869) (lf 972892974139195452) (lf 1990869) (lf 1990869)) (lf 963877533110681628)) (node (node (lf 12953329821) (lf 7896071256936496496698) (lf 12953329821) (lf 12953329821)) (node (lf 48934106488855) (lf 1044909887320424456) (lf 48934106488855) (lf 48934106488855)) (lf 115457138689183988937637950) (lf 1080977173353726030)) (node (node (lf 8781505959233624260750) (lf 122604673466376) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12839366271999406669852) (lf 1044912086612508684) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3162407) (lf 7084387473004291375120)))) (node (node (node (node (lf 1204363) (lf 8855446040869469945872) (lf 1204363) (lf 1204363)) (node (lf 7583834129) (lf 860278797688422412) (lf 7583834129) (lf 7583834129)) (node (lf 778319) (lf 108856349261844) (lf 778319) (lf 778319)) (lf 3522881)) (node (node (lf 3154255887) (lf 927836086473162792) (lf 3154255887) (lf 3154255887)) (node (lf 1630279) (lf 882798991828877354) (lf 1630279) (lf 1630279)) (node (lf 16040943787) (lf 111055640952888) (lf 16040943787) (lf 16040943787)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 7600923344060025405484) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16175079569) (lf 945866978798223434) (lf 16175079569) (lf 16175079569)) (node (lf 2039929) (lf 8560262135479863541828) (lf 2039929) (lf 2039929)) (lf 954870334929666092)) (node (node (lf 126456052433063) (lf 9150548936441364922432) (lf 126456052433063) (lf 126456052433063)) (node (lf 66526963769431) (lf 8560262102494514708488) (lf 66526963769431) (lf 66526963769431)) (lf 8658067521) (lf 1135030264486920288))) (node (node (node (lf 1105927) (lf 1134992876326158364) (lf 1105927) (lf 1105927)) (node (lf 33539064487979) (lf 105014500835348) (lf 33539064487979) (lf 33539064487979)) (node (lf 876645) (lf 972888576092618772) (lf 876645) (lf 876645)) (lf 3244363)) (node (node (lf 10805715081) (lf 1135002771930857512) (lf 10805715081) (lf 10805715081)) (node (lf 5973270537) (lf 107758515421240) (lf 5973270537) (lf 5973270537)) (node (lf 16175194347) (lf 990902974870536248) (lf 16175194347) (lf 16175194347)) (lf 3506557)) (node (node (lf 270351) (lf 9297996778346138517550) (lf 270351) (lf 270351)) (node (lf 8043744303020015894674) (lf 1044957723592818776) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389615707) (lf 1044943972449714246) (lf 8389615707) (lf 8389615707)) (lf 878307492667850806)) (node (node (lf 129204361732267) (lf 8855419053356566134862) (lf 129204361732267) (lf 129204361732267)) (node (lf 16711950553) (lf 909804095509299212) (lf 16711950553) (lf 16711950553)) (lf 17248821441) (lf 864770297587630096))) (node (node (node (lf 9740061023700435124228) (lf 7600923335263932383260) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 68723570745373) (lf 115455096930324) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892455) (lf 891803990382542886) (lf 1892455) (lf 1892455)) (lf 3424599)) (node (node (lf 3691175955) (lf 981890277923356712) (lf 3691175955) (lf 3691175955)) (node (lf 14698537163) (lf 120952655151164) (lf 14698537163) (lf 14698537163)) (node (lf 17248952553) (lf 1044942872669356092) (lf 17248952553) (lf 17248952553)) (lf 981891930814890000)) (node (node (lf 1826967) (lf 9298239972726016966702) (lf 1826967) (lf 1826967)) (node (lf 14564368595) (lf 1044909887320129544) (lf 14564368595) (lf 14564368595)) (lf 68726792364093) (lf 927848738507571264)) (node (node (lf 7315234829) (lf 9298167937122211463254) (lf 7315234829) (lf 7315234829)) (node (lf 1810525) (lf 882782500026875916) (lf 1810525) (lf 1810525)) (lf 3178773) (lf 9150359758868735950864))) (node (node (node (lf 9887652997286160605194) (lf 8043744272225569259548) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 140750441922720) (lf 882796792805621798) (lf 140750441922720) (lf 140750441922720)) (node (lf 8121032805) (lf 972870983906426922) (lf 8121032805) (lf 8121032805)) (lf 3490145)) (node (node (lf 14496743560) (lf 1117010363385823272) (lf 14496743560) (lf 14496743560)) (node (lf 61028197556295) (lf 1044942878508122180) (lf 61028197556295) (lf 61028197556295)) (node (lf 2072789) (lf 1044953867785797692) (lf 2072789) (lf 2072789)) (lf 1135014318951071772)) (node (node (lf 12953329809) (lf 8265096210403906191418) (lf 12953329809) (lf 12953329809)) (node (lf 103367511432038939215151126) (lf 972852292208787464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105567) (lf 963886881576763476)) (node (node (lf 7583686701) (lf 882810539452432392) (lf 7583686701) (lf 7583686701)) (node (lf 139103322218715) (lf 972868784883023892) (lf 139103322218715) (lf 139103322218715)) (lf 3244331) (lf 7896071233846752313360))))) (node (node (node (node (node (lf 90119) (lf 9298023783451228373008) (lf 90119) (lf 90119)) (node (lf 7583834159) (lf 1004411577682149384) (lf 7583834159) (lf 7583834159)) (node (lf 15101305045) (lf 4026941460) (lf 15101305045) (lf 15101305045)) (lf 3227955)) (node (node (lf 10537246859) (lf 9298140883638609985564) (lf 10537246859) (lf 10537246859)) (node (lf 614467) (lf 945847187588923430) (lf 614467) (lf 614467)) (node (lf 108807751488355205487820840) (lf 7969876238833885413418) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3424613)) (node (node (lf 6107144219) (lf 1117015860944044072) (lf 6107144219) (lf 6107144219)) (node (lf 13893198023) (lf 122608700719172) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7969885260326791331908) (lf 8121147447) (lf 8121147447)) (lf 107215269134376)) (node (node (lf 1417349) (lf 7822347334334842257472) (lf 1417349) (lf 1417349)) (node (lf 119311441649815) (lf 7969876220142187741192) (lf 119311441649815) (lf 119311441649815)) (lf 2056383) (lf 1135023667417153620))) (node (node (node (lf 1409359877) (lf 783712100156768284) (lf 1409359877) (lf 1409359877)) (node (lf 93696104730989123407855638) (lf 891789698409218060) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843297) (lf 127550328635412) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 11745222795) (lf 1080958476085461032) (lf 11745222795) (lf 11745222795)) (node (lf 127008023109831) (lf 1044957720505810986) (lf 127008023109831) (lf 127008023109831)) (node (lf 68727060930605) (lf 945863679390810168) (lf 68727060930605) (lf 68727060930605)) (lf 3424633)) (node (node (lf 51131384569869) (lf 9150449846254446313516) (lf 51131384569869) (lf 51131384569869)) (node (lf 50033483997203) (lf 1044946171204460618) (lf 50033483997203) (lf 50033483997203)) (node (lf 113643749955258445145505848) (lf 7969903275824812474438) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 878301994572759086)) (node (node (lf 2751782921) (lf 9150593972437638709312) (lf 2751782921) (lf 2751782921)) (node (lf 8120967257) (lf 76969572204556) (lf 8120967257) (lf 8120967257)) (lf 8657969217) (lf 6420169578360718196752))) (node (node (node (lf 10134560903) (lf 7084333436405832597532) (lf 10134560903) (lf 10134560903)) (node (lf 137451705688234) (lf 12818251796) (lf 137451705688234) (lf 137451705688234)) (node (lf 1925351) (lf 115455969345556) (lf 1925351) (lf 1925351)) (lf 3408207)) (node (node (lf 5570453523) (lf 1080963973643681832) (lf 5570453523) (lf 5570453523)) (node (lf 7047159817) (lf 12818677816) (lf 7047159817) (lf 7047159817)) (node (lf 16040943791) (lf 1044950569250865208) (lf 16040943791) (lf 16040943791)) (lf 3441023)) (node (node (lf 1319067) (lf 8855301942174068244526) (lf 1319067) (lf 1319067)) (node (lf 51133264076883) (lf 122610311331932) (lf 51133264076883) (lf 51133264076883)) (node (lf 16980599019) (lf 972888577434910794) (lf 16980599019) (lf 16980599019)) (lf 1080971125167358006)) (node (node (lf 1053937981860438154) (lf 8265123246295321624660) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 104576584825608357357961242) (lf 76973062160396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3285391) (lf 1008885487810969616))) (node (node (node (lf 5033271307) (lf 8855301932278463594524) (lf 5033271307) (lf 5033271307)) (node (lf 516143) (lf 122610311200788) (lf 516143) (lf 516143)) (node (lf 16040927463) (lf 990883183661121574) (lf 16040927463) (lf 16040927463)) (lf 3391835)) (node (node (lf 1761431) (lf 981897974504865832) (lf 1761431) (lf 1761431)) (node (lf 1663173) (lf 12818677820) (lf 1663173) (lf 1663173)) (node (lf 1990867) (lf 990900775847247932) (lf 1990867) (lf 1990867)) (lf 107212853018652)) (node (node (lf 4362346525) (lf 9150449851752004452406) (lf 4362346525) (lf 4362346525)) (node (lf 14564368581) (lf 765686707202113544) (lf 14564368581) (lf 14564368581)) (lf 140754468946140) (lf 1080971125838446656)) (node (node (lf 3154468903) (lf 9298167939321234718810) (lf 3154468903) (lf 3154468903)) (node (lf 51133398294557) (lf 7748542315054057996300) (lf 51133398294557) (lf 51133398294557)) (lf 3391773) (lf 8264925050528321617936)))) (node (node (node (node (lf 1106053) (lf 8265069165716397735952) (lf 1106053) (lf 1106053)) (node (lf 7583670313) (lf 990866691188293640) (lf 7583670313) (lf 7583670313)) (node (lf 16980353237) (lf 111055640920084) (lf 16980353237) (lf 16980353237)) (lf 3359035)) (node (node (lf 10537279629) (lf 9150666010240467468316) (lf 10537279629) (lf 10537279629)) (node (lf 1663171) (lf 1004423674323501094) (lf 1663171) (lf 1663171)) (node (lf 16108036326) (lf 127550328602674) (lf 16108036326) (lf 16108036326)) (lf 3244397)) (node (node (lf 12550643867) (lf 1135043453861691432) (lf 12550643867) (lf 12550643867)) (node (lf 1974479) (lf 990900776048754758) (lf 1974479) (lf 1974479)) (node (lf 16712130775) (lf 8117477227315245695044) (lf 16712130775) (lf 16712130775)) (lf 119859854393384)) (node (node (lf 88859811084653856798556166) (lf 9150512907644345892928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9076798002144061472918) (lf 7969885227341442498568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1958111) (lf 1117010368419266646))) (node (node (node (lf 4630683653) (lf 927827290380107804) (lf 4630683653) (lf 4630683653)) (node (lf 135252682399894) (lf 1004421473555382284) (lf 135252682399894) (lf 135252682399894)) (node (lf 12987084341976450695200) (lf 990899676335603732) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3227975)) (node (node (lf 7600842263877932630150) (lf 837765192095219752) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1035941177349128326) (lf 122608700391474) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13429788193594314407980) (lf 107759387836472) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3539321)) (node (node (lf 87971467575436) (lf 8855446056262632734764) (lf 87971467575436) (lf 87971467575436)) (node (lf 102158438020455122562727954) (lf 990907373118521426) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 136905775456473) (lf 8117513257211776352326) (lf 136905775456473) (lf 136905775456473)) (lf 963877534318641198)) (node (node (lf 7046897705) (lf 9298276011418640646208) (lf 7046897705) (lf 7046897705)) (node (lf 14564384981) (lf 8117315066942334484492) (lf 14564384981) (lf 14564384981)) (lf 17249050849) (lf 8264843985735028801552))) (node (node (node (lf 13355835527) (lf 9297942725255005323292) (lf 13355835527) (lf 13355835527)) (node (lf 35738222026781) (lf 107764957872148) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 1044956066809085972) (lf 1925315) (lf 1925315)) (lf 3162451)) (node (node (lf 1243008891726479364) (lf 1008908577555300392) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1663051) (lf 122608700391484) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 118754504278072) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 107212047712272)) (node (node (lf 1826977) (lf 8855392014166615818286) (lf 1826977) (lf 1826977)) (node (lf 51132995624981) (lf 7231754255613330292744) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315707) (lf 8560280160873489334360) (lf 16846315707) (lf 16846315707)) (lf 927848738104918074)) (node (node (lf 4094009387) (lf 9150593983432754987092) (lf 4094009387) (lf 4094009387)) (node (lf 120410684874907) (lf 990868890009960460) (lf 120410684874907) (lf 120410684874907)) (lf 3260681) (lf 6420241635954756255760))) (node (node (node (lf 11476885643) (lf 8265069172313467502620) (lf 11476885643) (lf 11476885643)) (node (lf 1564847) (lf 7248535572) (lf 1564847) (lf 1564847)) (node (lf 16040911047) (lf 8560181054193896308774) (lf 16040911047) (lf 16040911047)) (lf 3277149)) (node (node (lf 14429642887) (lf 1135020364117164072) (lf 14429642887) (lf 14429642887)) (node (lf 13624713357) (lf 1004413780731969604) (lf 13624713357) (lf 13624713357)) (node (lf 16712098005) (lf 972888576092618812) (lf 16712098005) (lf 16712098005)) (lf 878307490923020316)) (node (node (lf 6510092321) (lf 9150593966940080570422) (lf 6510092321) (lf 6510092321)) (node (lf 48934106587207) (lf 909801896486043656) (lf 48934106587207) (lf 48934106587207)) (lf 1007711) (lf 963883583041880142)) (node (node (lf 1071961176664260774) (lf 9298276037806919712880) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 68725987057693) (lf 8117540246923703418892) (lf 68725987057693) (lf 68725987057693)) (lf 3440927) (lf 7084369458605781860368)))) (node (node (node (node (lf 1138823) (lf 8855401004873196158992) (lf 1138823) (lf 1138823)) (node (lf 4362412049) (lf 74774039224328) (lf 4362412049) (lf 4362412049)) (node (lf 794719) (lf 127550328602644) (lf 794719) (lf 794719)) (lf 3408193)) (node (node (lf 11610988677) (lf 819749693805658152) (lf 11610988677) (lf 11610988677)) (node (lf 11953940565910645915652) (lf 105014769369130) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315742763) (lf 990902974870536242) (lf 7315742763) (lf 7315742763)) (lf 3285391)) (node (node (lf 12550627467) (lf 8855256905078282829868) (lf 12550627467) (lf 12550627467)) (node (lf 1974497) (lf 1044957722384859206) (lf 1974497) (lf 1974497)) (node (lf 16577781975) (lf 8560235113882099269700) (lf 16577781975) (lf 16577781975)) (lf 138551552344104)) (node (node (lf 127005338427527) (lf 9150539929242110165056) (lf 127005338427527) (lf 127005338427527)) (node (lf 5973401685) (lf 7969903241739952013320) (lf 5973401685) (lf 5973401685)) (lf 8658067577) (lf 1117012567442522202))) (node (node (node (lf 1155205) (lf 1008892084880736284) (lf 1155205) (lf 1155205)) (node (lf 66524279136297) (lf 1044912086343999500) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272225) (lf 972886377069330452) (lf 15101272225) (lf 15101272225)) (lf 3457353)) (node (node (lf 10035172900632860393480) (lf 1008901980485435432) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7047012421) (lf 14966161458) (lf 7047012421) (lf 7047012421)) (node (lf 7584211023) (lf 1044943972181000248) (lf 7584211023) (lf 7584211023)) (lf 3391869)) (node (node (lf 120956816408716) (lf 7084369475098456277038) (lf 120956816408716) (lf 120956816408716)) (node (lf 133605361377491) (lf 115455969452114) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303956185305) (lf 972886378411655238) (lf 141303956185305) (lf 141303956185305)) (lf 1116999921649516590)) (node (node (lf 90068884532266470469812234) (lf 8265105228598277226574) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 136904298930389) (lf 972854491231961100) (lf 136904298930389) (lf 136904298930389)) (lf 17249018049) (lf 783705503087001616))) (node (node (node (lf 7305658333200028598407) (lf 8855274910680699322396) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35738221912093) (lf 122608834625556) (lf 35738221912093) (lf 35738221912093)) (node (lf 7047258181) (lf 1044926379994791974) (lf 7047258181) (lf 7047258181)) (lf 3342675)) (node (node (lf 10182981046450943836164) (lf 927847081589604392) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12175256455500754599946) (lf 111057050353724) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584194665) (lf 891820483057057852) (lf 7584194665) (lf 7584194665)) (lf 927848735286345744)) (node (node (lf 1826971) (lf 8855446057362144362542) (lf 1826971) (lf 1826971)) (node (lf 48933972254741) (lf 74770548949000) (lf 48933972254741) (lf 48933972254741)) (lf 9298289549712696230074) (lf 1008913531397734458)) (node (node (lf 59926403964941) (lf 9298140915524447191126) (lf 59926403964941) (lf 59926403964941)) (node (lf 9224371956933029675162) (lf 7748515293456293724172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453) (lf 7895981161854204739600))) (node (node (node (lf 15944059559941) (lf 8265096193911231774748) (lf 15944059559941) (lf 15944059559941)) (node (lf 8657575993) (lf 105014500982822) (lf 8657575993) (lf 8657575993)) (node (lf 15503777959) (lf 8560280133385698639910) (lf 15503777959) (lf 15503777959)) (lf 3408225)) (node (node (lf 10738647176) (lf 1135023662652096552) (lf 10738647176) (lf 10738647176)) (node (lf 1810573) (lf 1004421477313478724) (lf 1810573) (lf 1810573)) (node (lf 16980582613) (lf 990907372917112892) (lf 16980582613) (lf 16980582613)) (lf 1008913529384468508)) (node (node (lf 1319057) (lf 8265006138411358617658) (lf 1319057) (lf 1319057)) (node (lf 65426781003847) (lf 74774038904840) (lf 65426781003847) (lf 65426781003847)) (lf 2105595) (lf 1117005970372755534)) (node (node (lf 3154485289) (lf 860278797419986952) (lf 3154485289) (lf 3154485289)) (node (lf 12839492374438441861148) (lf 91263223513108) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3211559) (lf 9297996761853464100880)))) (node (node (node (node (lf 1597579) (lf 9150593946049359642640) (lf 1597579) (lf 1597579)) (node (lf 11216124835161132335144) (lf 105012756152332) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1843423) (lf 111055640952852) (lf 1843423) (lf 1843423)) (lf 3547567)) (node (node (lf 5301739535) (lf 954857684640038952) (lf 5301739535) (lf 5301739535)) (node (lf 5839118407) (lf 1004410480452206634) (lf 5839118407) (lf 5839118407)) (node (lf 16846250187) (lf 118753161871416) (lf 16846250187) (lf 16846250187)) (lf 3506545)) (node (node (lf 1286173) (lf 7822284272944942678060) (lf 1286173) (lf 1286173)) (node (lf 131956429406352) (lf 972888576562495562) (lf 131956429406352) (lf 131956429406352)) (node (lf 66527500640313) (lf 972885278900027460) (lf 66527500640313) (lf 66527500640313)) (lf 1008913530458210348)) (node (node (lf 126455515504774) (lf 9298122889031309770816) (lf 126455515504774) (lf 126455515504774)) (node (lf 8120901719) (lf 972852293551194120) (lf 8120901719) (lf 8120901719)) (lf 8658034801) (lf 1117024662070427760))) (node (node (node (lf 2617319431) (lf 7084324429206577840156) (lf 2617319431) (lf 2617319431)) (node (lf 94905178124558541550665754) (lf 91265840758804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942181) (lf 990902974870536212) (lf 942181) (lf 942181)) (lf 3260747)) (node (node (lf 720655664502898824) (lf 837769590141796392) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 7047012361) (lf 122608700391480) (lf 7047012361) (lf 7047012361)) (node (lf 16175194343) (lf 1044946171204288568) (lf 16175194343) (lf 16175194343)) (lf 3539325)) (node (node (lf 221207) (lf 7600923345159537033262) (lf 221207) (lf 221207)) (node (lf 8929188018558074372242) (lf 118754504335448) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389615675) (lf 7969939306820854759498) (lf 8389615675) (lf 8389615675)) (lf 927848737836482614)) (node (node (lf 102815948431499) (lf 8043744303011894837332) (lf 102815948431499) (lf 102815948431499)) (node (lf 1117015867454570708) (lf 945832893065134092) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 9482761497348356702400) (lf 927820693310341136))) (node (node (node (lf 9731907719) (lf 7822284264148849655836) (lf 9731907719) (lf 9731907719)) (node (lf 11658900736126696652828) (lf 122609640030228) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 7449944167) (lf 909818389160460326) (lf 7449944167) (lf 7449944167)) (lf 3473751)) (node (node (lf 5838921751) (lf 1008911876090232872) (lf 5838921751) (lf 5838921751)) (node (lf 15772377291) (lf 122610311200828) (lf 15772377291) (lf 15772377291)) (node (lf 140753663541480) (lf 107759387836476) (lf 140753663541480) (lf 140753663541480)) (lf 1008913528579162128)) (node (node (lf 1826959) (lf 7084387493895012302902) (lf 1826959) (lf 1826959)) (node (lf 121510330785989) (lf 747672308692598792) (lf 121510330785989) (lf 121510330785989)) (lf 14020102025499227422780) (lf 954870336271843392)) (node (node (lf 59927477723149) (lf 9150666042126304673878) (lf 59927477723149) (lf 59927477723149)) (node (lf 53332555817045) (lf 7453376395475658784780) (lf 53332555817045) (lf 53332555817045)) (lf 3227925) (lf 9297933711458680799248))) (node (node (node (lf 9887652997285959254020) (lf 8265105201110486532124) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 140750441922720) (lf 1004410480183771174) (lf 140750441922720) (lf 140750441922720)) (node (lf 8121098345) (lf 1044928579018096682) (lf 8121098345) (lf 8121098345)) (lf 3514795)) (node (node (lf 118757994446984) (lf 1135024762163740712) (lf 118757994446984) (lf 118757994446984)) (node (lf 43435743043599) (lf 1044942872669577284) (lf 43435743043599) (lf 43435743043599)) (node (lf 138555110080724) (lf 118754504278076) (lf 138555110080724) (lf 138555110080724)) (lf 107213926793256)) (node (node (lf 15101075617) (lf 9298140900131284402234) (lf 15101075617) (lf 15101075617)) (node (lf 103367511432038939215052822) (lf 990866690986704904) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2105535) (lf 981901280086278228)) (node (node (lf 4362461225) (lf 882780300131205128) (lf 4362461225) (lf 4362461225)) (node (lf 14832853205) (lf 990883183660941332) (lf 14832853205) (lf 14832853205)) (lf 3260715) (lf 8043645186436697161744))))))
set_option maxRecDepth 524288 in
private def p21305 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40610d81008cff09846ca467385063692334c4991b25187e0188d80836f060c0db41b5830606d2217c417085d08a61328228832306040c8418f8302063a16cc28705b1088e0c28222865b09846aa427984c209e214bc283052d0a96144832c850b0a14152432985120ca2195c28906550f2620c83c88607107418145ef8c3e17ba30ec61f0c39184630f8610828b19fc0a2464d8cfe193230ac67f0cd1003630a800c8c27185430945d98c2a17622e4c6730b91175e33985d68d371a7434d464b8d3a192a31bc69d0c6d116e354845a8cbb1aa432e46358d5218d234bc6b90d6d199e35c86668be31b0c2f845cd8d861732332c6c30cc9196636186588c8b1b0c322460f8d86183a305c6c30c1519be34b866e8cc71a5c331466d8d4219b231ec6a10c79174e35085d28c071acc30145c18d621702327c6b10c9d15d636585748d0f1b142ba46858d9215d22f9c6c70ae917c6360857488b71a1c22d44458d0a11120a2c5f1028917be2f981448bd717bc0a245cd8bd60512006c5cd001917262e4800c8b8317040064dff860e0b92120c26304810f1e20c83c686f7106c1bd437d88360df21bfc41b06fd0c0620e8300860b107418242d7850e0b5a16dc28705b50b5614382d4865f0a24197442d882e10b2214c417085110ae20b842a98870d5c6214ded82de37b26f0c26b1bc10a6e145829a9b57108c6d54db984d636e26d3c4991b4d08fe131823e9ad309bc6b44d6584d635920f7c26f03dd07d613781f48617109418543d388420f4a172c28f05c908b6136822c846309b4118433b85220cea123c26b048d0916135824486870a441a1433d85220cf2158c28d05610e462118390871f108c1c7438d88460e32115c26d045508be136822e855f0a3415742ab851a0aaa156c28d05590d0614883408713108c1c4438b88460e2a13dc26904f510e620f843887b710841ed43d788420f5a1eac42107a90f6621083d885670a341594dc38522370a6b9c26d1ae537f6026819e83e3066c0d0847103e117b62f681448bc719cc2f180d49ba3039c6e880f88cc319fc330460d8d5218326fdc4c309bd37e6087812e9bef05d413f42b380aa11dc1594df58152029c0114df3802a06226f8c44b0036067a6f7c26d0a2203941174ded882e16a42164deb841a083c4014de984de02946b44de780660622094c167049e041409440a38232028c0b0465b8b42106c6f283230cca199c36186b90cea196c6cd813b06f917a630f85e89bcb04242a18323078d378e0bb80f69bc3152c1234431882e10c214dc0350535377e211841f077d3196236849097fb2ff463281211759377625f84bd08a5376e13680e50455376620b85a11b3614846ebc6790d4f1aa43534dd5882e05a41f6842c96a7023409b448d891a2652421cb8116a604845ae448d93360c8c4d0425388da1232126c25310d2216412688429ba70434042812e9ba3108c6ae8dc50a2e0e3a48dc28f0946114a129c253124e093c48d4c6797fe2ebc0908c669b9f112c00d81a0849309ac1244dcd828e054407b4dcb829e057407b4dc99b7605c40a881329b8f37046e2c0490341370e21084230675370623a84710b2536fe0dc8246844306141104dbd86960d445c34dbb82e203da129c25304ae25ea6dcc54b049104e62d68138867f0a4419f4db782ee03fa6dac28d08d60aba6d9c46d033909f6134817904f9092e135824a97a7128c03981c883e709bc0f94bb584d205d413d4bb3976a2ecc0e98bd2976b076c0e78bb4990b07646424d11892e12646884db183de36be26584c708a534766d78d1d057e341a6d7c2c5057234d26d6c5810aee14e26d5c0e7071936a60168da49b4f060c03481b69b4b116414b46278ce6189a6d1c6730bc5368631485e58c2a17926cfc03b0311367622384490aad357623b8d5c9b370e8c2164d998b7a05fc13f4d978b6209fa6cac59d04f1364e03481b48203080c10c87e081fb03f40a48100844f09941134d9181d208ba6c7c1e11b1b00dc0c44d8b8cee179e35c85e69b13039c07f45458a8e15142294d878c3619f633f867c847f150c084823e9b0b09ac2a98139897a164a09bc137028e04e2341c4450d0612c26c1c06f0896111c0e581130045360605d80629aff152c2c946838d161ac43414d7d892a12b26bdc49703ae12b26bcc17101f535de15b8ca89aeb188c347c6a10d1d35ce28d80f1045d18e631c86b10c4135c626b84ac9adf05a40a2842d0bd61b0c33a45e18d2e17826b6c6390d6217426b5c52b0a62164a6b4c4c303e514de035809a8a5f122c259c52f0a6e164a257c051034110f6259843d095d359e24a84b09acb154c123468984de07c232ac425099a0c2a320c0e501ed17ee32085fa8c571ac431c45c38b8618aa316c6b10bf5181607381608b8f171c32a45c58b8a1a22300c5c50c5917de2fb86b30c09172e2e586009ac718e4320c6b10d1507b613781ec8b97172c32045f58d6217d2303c28b053517f630386a10bf9358633d85db8d3a176a077c0eb01de008a074c0ed01d2008a6afc0e301c2008a13fc26904fd357602a81a09ab7183c36186b4990b07740e88c84994f356c1a38353194d356e654834d19852e3e15b82c505822e3a6abcd570ece1b546acc2090e51355e6ab8735040a1b826abc207043a1b42621c34906a6310a6aac16f04f1) (ReplayFast.packedGroup 6 0x2c024e1ca6d1b960d6414d8b00937f0bcc580877b10e73bcc536477b90e61dec58082f310e7108421189bf168621cc59483c31de121ce5a18423084226fc20f89c107c621cc0a7815705d604c23bdc77b05d22ca23bdc4230ef615f40a78ef513860bdc5a58a391b5200b431485d91df6087413f89929df7077476a49d793ae0f8c4404ef9884610841f083ef10f93bde6d080d09deb163c2be84de9de70d44778ceeb16693bbe058831e9ddb05740a780f89dd7139c6e14ee980960ab2773c87b10eb0f8443a4ee58aaa046c1254ee3892a3ade22c8eb69dc3105c1f586b11bae148a76fc36305353b762d985389aff16b46bf4edb8086063a197c443065d3b6632785dc9daf15241e94ed580ce01ea16cc067092a0b62743c51b1d0d06fe0df811704893b4e2d182790d5e148a767cecf15353b4606384e1065d25fe0f386688d5f1874357485b92fe26041f1885a9d9f079c0d14ecd81ae178431282968bc7030c01785e29d9718a42f280d49d9317042ee4ec783c22872762c27303460694137826903ce22c275fc49709593ade14b8d750959257e12a895e96270d4414b4b0380ce0f0c16d4afd87d2359a509c0c301a927f605a807a8c1307ec10889468347068c135826f0c1209b40ce84470336005c0e589fd15360bd450949fd8c123adc135826f04da0674223819b002e072c75f89fd15fa0bd40f149fd93fa284e3048eb704de09b4135819d088e066c00b8a038396078a4fec6091d563afc2c8857f09be280c17a89fc9407280c17a8aac940709ac17a8b03159606c426b823d11a1068e3048eab0c123afc0d18b131406284a589cebf0c12068c16282b916253b0e273833e9d830d9c3034ebf84da18241378db29d7b157412f4ebb8a6a122a75cc51d09153ade136826f0336003c0c44a03856e0b145014eb5912a081444d4eb3846625aa758c4a300e6072a0d1c26d04de11dc02a81a294f7012c158449980d2126416d4a7780ce01fa53ac4d711c129ce27384fe947b056c0a680f6943b09ac1378eb093ef00ec303460994ee182453d8d8f14e609ac137826904e629d411e8939119a08040d687f5017627da304ca1d14f5178e11085e30c11287653b8a3d143a05340aa826f04d20484139812f105a211c10082030f560c6c4334d7188aa35c2758c06b03893abe27080c705493ab61b3829a9d5709b41378ea98092066a753c2630a7e17c273ac14b02a639d22b0c53f0ac139960118df51cc93a960bd80e7087215e41c74ea38a0a0e7c2904e4f8242312a32fc0a11c9d192e2bc858909bd04d60478173026915ae04f865f0cb2192c33a83050ad63a42750c17904f53a7e08d855507ad38762cd8e1c9d3b018402f80229d37102c2d785669d3314641184e978b360f842174e958b6a101c21c4e938b523a460b684309d1f142406f822882570fbc09548f787de23da746c3e907ce2742745cd331a360adc6a74e89824a049c5d54d7799ca336415b8cfc82fb05f413d49e188fe243a4eac3a7073627541f089e0996733346bb8cb29d0f03c41c84e858a0a148a064c0cb01920582741c17d04fd3a06135810f02c139fe1dc8606844f037c1134e7d8826159a0c9c0a9032607ca73dc3310719038626680e09cf314f42b04e778c9619ea73ac099025d39ce078838e9ce3039c1c74e1d9c3a10b2737cdf503e539b6148828f07a9038605681f2812b043c09940878822054407180e11c16025404342278a12089a735c2e102320f62718ce310c9139a608a81609ccf0ebc1c745e98bd204aa732c1bb0d11398e13185cd01b608ba730c2e907b5397e23b8055056136560568d948383154c0e0824a9adf35bc2164e5d81ca03ea71fc6670ced38e671f81b904fe051c0a58e389cb7160c35f4e598cb219d42184e5781ce0e4271bc1051c6d042e085810d004538de12a8e369b2f05f46cb46478cce191a72ac5790b02159a729c5d90d29394628985929c9f12ec181417582ea39362dd827e9bff37fc17c4e4b8af607ca724c61b0cfa10c271dc10f1c75391e2a483fd0acd3916082824f0255387e12a8e1e9c870fbc2cd842e9c8316c413e4e3f837215dc2bd824b02a61afa71ec40b0acd38ee0dc8e398d7e160c1254e378a7e0902302c4230c0938d623d8dfa9c6718dc33d4e318cba0dfa717c3b31b11025604a81308b8b17143464e2d83da07cc26381c89c57056407b4e2982f610e2252c1bd094903a607482309c4f02841824e258aaa0f6a711c39b1c430a7c28480df06fd387e29f83ef0b36387633b86970abd386e0bb80be9c3303941174e178a9e044c1254e15814a1afe0dc86888bd317a435f4e1382120f22708c049033d383e236819e9c1b14f41e44e0b82e204c2701ce030605382608d855507b1381e0b4842e9c0b02943444e03859e0be2700c0a51b3537ae6c3842e9bcb15241ec4dd9896e0a7c1824dbf853e0b2a364c6c900c536c6083853d06460f1a6d2c0a50372366e26186889b2b13343444d9382f636461dc84389b0314f41e34d6f8d2e19da6aac5f10ce91b2e2e686748d93011402381608d8f05143424087810e008a362c59b07de10b2361c4c303dd184630886808d8309b46c846b9882e35ba32dc5050cb51ade1d18dd88d6709bc6d846b18b42366a354c20b1bd5028e21080a28d4310646f241398a8e04e234ec26f1b7d)) (q (ReplayFast.packedGroup 6 0x5fa787c16f1dfd3c3614f837e912b3c34103821911293c3644d820312213c2e0ac80be9e130afc1628d0c9b0f37b46c3832c9c9316a4724832c9e0f249c10c88a89e0b10cc18f4d558a863552781c01d01353c067808209040e1f4a780c911043a1f3a77fc3a705db0bb421849bf84361e92040c5070a4d01f628389be80070204001807c9dfb012c6da4efb842208344704ef99df21f4c10c87b49df3086c10e889a9def375c2184ef3814a07b2778c67b0d361362777c20512253b9e24288a69dcb051c0a980be9dc305cc0974ed180960aba757c90d04b22382752c4cd15a50c261848ad29d370b145ee4e9581ae002c03f4e8d842e2492739c583048e09240f5806f038d39a61db8e949ccb11443604a7587be29d2589c02f16252ca62cb8b28825705a409540878292021a32dc39d0cb5371e7558dc6956b05a455a4d7f84d635fa722c02d052d359e22c8d669c870eec07d4db187c63a325a1c3e71b611ac620b86b083af075c5a14e2f87663a926e1c54b1d3536a60b48e42969705ec7174669850636a20c1c1830cd10cb62d4832c9687019424b81b4967b146c7394b358a6a3192596c46708d2164a594c3a31dc12c860dc8ee4962f10bc73b8304960305c407c4af78896122a572c411080a0d02569c46f055d2b0e027816088c7027c180418f88c6063a55ac3e308590cf61ce833c956319b432944c5898a114a553c09f0b7b12dc182417f82fe16f421c4a3985b2125417d8a39095901ae03581c8814705dc0518e9d084239a2545c5b704f929e66af80f694eb0e543508e3f085528be0b38e44867b1684742419b90b6053c0ab819b14f2270c5458a75145e2cb4179813108f6189c59d81230846108421282e7067a2c82545c2f514f3066c43c885a9487193c1524a1b86de3aba503c0c501862ac20cdc87b1436281c53c885b15e6066c5214a839dce21da53cc85b150629e2197c3c3065e2c0a541ca7510f62a2a53cc2b714fd29d615d885a94db0fa443f4a43857e280250dc2b710b5066e190858f02ba055c2c580330092062411780cd1b9e39940cd487d86aa0d3c596486d868a27da42dc86d10fa216c0ae814f06ce03e243ec9f710db216c43e82c5084610944364a0786ba3baa4fdc47b09bd216e17f8a83009205742be814f0b16216c13f822f15a6066c2be847b035e09cc58d8dfb14e925fe048806288bb05742c5822f08c2118c22e8dcb05fe3714541487d8846109450382b313f5216e211842515860acc53c41cf8306073c4bf424d849a0bdc42d487985760adc57b485b8c4e286a126c0c114e2115453388790b0a15f420f814f02ae108443e8a45049204cc5268567149209fc0c2855d049a216c52f823d0512138452184a314b612540ed868290fb299c5388627143603042c7858502be15f40a781e1012229342b3868909be09fc2ae84d7135a25741028822849b3bac1ae84fb14c6147c12646278182189c43e82e714a527261b08eea90fb21f415b8a568c4f189c4e482f314a60adc06049c99392189a51cc4d1063d27260608a5705fe27d417982c514a521f617f82c513e921e6211842508c6118452082b314ad21ce4e489cf07c621e2436ca7f05662baa3bdca8f05662c42313c62700ea27dc17c462780ea03040a7815714ce296c09886270ef6193c1a2815d029e29142268a5f06ba03ea3bdc4fb00ce10842e88a4d1492049c03f802d14a60d8c1b38a5f14c60f0c28f88848c4f0764526444d87863b4219ec3c310da0a7c43e42ed9bae149a068c6390ce503060608b43169611345808ab514da00bc1ac80c31d9619ca060ca6d089a2c0401780d10c521794060834514262ad2068c0c1068a2d2c2268b010ce600bc53640c1889a2c04439841f08420bb420a811f089a2c0417b8a39005a2d2c21186730c521794536837701a22cd4060833c85db0bdc51c8559089a2c0401682ed1652019c5a58459092a1dec57281df1dd612c459a868b0d2618ac31382db064619ca4ebc49507860b52226c44d166a270e1b18eea889b113459e887b86ce178614d8dca889b1dec0ae814f07260dbc58b80f905ff108c2128ee885e301fc2ea85e101b10bb61768a6c85df11341a142ed96960bbc51c802b09462a9c03282ff166a2ad406181d705e22c041768b43024601fc2ea85e101a20d1477542f185de28e4015842308420bfc59a8ab501861094141887b05ca0074178833c90f70a0c1778a3900560bfc59a8ab5018611346e182f1868a3b2c6d442ef956a030c5a582f105de2d0c580835908b200bc765829685ff0bfc1758a388d8f107c210887b13960f8c4e842ff85fe29b2251c421084a0de603984a305c90bfe5a582ff1de20dde01580c505120d4477b8da885ff048457242fd86f20ddc17f82fd0d8d26fe35385268ef726fc1798b01138628e43bd834516960ba45948ef5050636a431485d9005a107c2128eef1df5270e17b89bf883e108c2108b43137e274c4eb887f07d2270c4ee49d78ef629b41a28157023e382c17a8b4b160200bc22c82970c52179406880c3156926fe5368b4302ae26fc705811f0ef60d1420f8425011e0c7c17a82eb09a22d2c5808b29005e116414b84950c4218a4311862b0bca1a3c06884a900160f8416d49bf968626fc4e1c4fd0ef526fe77c84230842275a3bdc77b137e270c5a14ef185ce) (q (ReplayFast.packedGroup 6 0xdea42ac98104a2096c42a49819302093c4464de1837237827a8c53d020e0fa41e3498589e636ba308cda90c2238da42cc98504a2096c42c49859126093c4c2433d8b420e7477b833c9e9f1ea44034f4d87460fac70e49a987221d820c8c04303211ea63d487ab04aa1fd24acc5a31351207e4ac881e8f53094412d87a89e970ecc07d494d841225327a4c3e110c53d1e0b784309ac335842174f4589e63772176c5a10a0a0e741764bb39766092279fc25b1e47141c11a8f0a9c7b160c2bd8e3c9e33010c79f4f1782da3c9a787c5a31e1d25664ac8205134d24462c18589122126a62cb89a88ac30fbc2b04f159e2e0b2a13cc5a304f125de432897704aa26a2789c5a10b462692785c5a31e4534361a88ee29917333c26b8ccc973f34345cf4c7598ea079c6454f07893a072a425c84b10c93bc623782aa9dcf052478549a3935a219c12a897890d721ac1f189a29d0308a47a349d9874e0e7c4ec89509aab3554773879a9aab0e9c740499393260e7c6aa4ee787361e3a740c39f0f1539de0f182490395212e44482071095364669c82b91a4127664ec8207133103c66c880f10af639dc261827d0d51013e02782ae9cef36442bd827d03ed244e282829f12260dfa739c48511c1375e24e81c69b23364403081889b230c6c2bd81771b1a3a0c05f80a51129362e483839b11f935561cb8996932726741d28992990b0e4c73889df874e0e6c4ef4c4b82ee039c07b47218ed61d743b086ef0e9a165c20e85050e412ece0a8822e9263105c6aa8ab4925f0f8c08386b882570fbc6c5812a8a6f00dc29b492d990a2eca107c20f0ece082c389420f841e084c383467f853e19fc218492b88ce123a492c17b1b2119fe73b8e2681e319fc7a080f112430c6c0fb491d923a03f2357c47b114519fe078857b04fa2252305c16704b619fc357860a81db08bc11680ed033d247607383be922f043c1244899882204da391cdd70a491c86753853f04aa1c7e35a855e8d0f106c5a1853d0cce1a1a264c47f0a4d131626484c48a530ebc294460b8b2e148a2fbcc4d09ae312a19bc47f11450cce2fb822284530a44146838882871c8c229410d8e3e114a078c4c301e23d047468925021a0c64497410d8986133449584b50b5205bc086892d07360a7c21886790cea19743228e23060a245c0a18f0d0a0a37bc498410d82de16a426187211b5e229c2c4833312623b9c11c8eff0a0e386448b40f189863d0407883191d1903c619b8f4101e2086408684f1124d04362668f4101e2086448e89230906130c265848f021a0aac4908f19045206b46f38b92845314141d385a51dfe149c09e86ad0c9a3762086cf4101e2086449183a70b4a120c2618e8d02ee02942c8858f01ce181444c8f13046e141c0408eff0d4604ec0b4860b107e08a4740810d031638b244cc5891c3103c67a08337099a226c452889d02de03c419988a10736347433c865d1c4637bc78943338b12039c1da84e7071903c64528f41113605bc2d384cd113a0cdc26184cb091e12d47838ee7074e347433c86750cba1a9c322866511463c4c072889901e20ccc78a8ef1114103c645284c3099a227c07883bf1e91228e11a8080866f3d0426384cb1e8a114c10c871a81e3131c07883371133132c2c48ea504610cde2c480f11d0e0c8419b8231114639cc1ef88990a8604241e34f499152228478a8ee7073e34d2199ce8705220ccc6d74ee788fe3b9a7a3c0ef071d15a61ce84310cf218343538e8f03520202294c3331b55149629485690a493d1637f8dae9e870c5c4914eb5822204c2733c2510a7e157a718c1690f5535be0738e6692230f6c0a883908f9f028406f87ce8ac335bc2b047cf853e142471842cd890a0b320fcc5a1086107de48881f90f9e082c0fb87e08f9f1f4c0ff87ce83f324443da87b703f21ef2488ceb5041a085c10089109d6b3ad410881fb11613d062bd827c9e5f037c1be4d8b9b1610b278ec59b07d610b2780c14707ad38c671883049de30c1428281431e193bbe1f7825b1b0d37ae6168c37056e312a196c5a91bd60cb268ec5a508612e3e23f8ef088130ee420484389227050c18247db9a3a2e3a304c6091e021f6c7778924912b3cbc78e8895124a07fc4894ef1874e169477884309e7f11941424f3d8236044c1a04f3b81e208c25f2c2b917c936462038d909e73168479c4d3d9746349415c8d3c9e7305b41d384311ac3358405b4edb88ca3b6a79bc60b0451380e33e864d085210c41ee813d1c053cd60b3825b0cfd185e33386169e6703241a04f318822382a797cf1d112a229a796c0a51c353c465c182bf19d534367888d0d057a347a788c2b9058634da77cc3b91e2126fe77c820f137d3be63d1821510493a363548ef9114e3a343ed4ea59e4a01547524f2b846e2592794c8e1046a231a304c609042608540fe87e096bf3ca45ba81a916bd3ca60d881a718c53bee23f88ba8d533bec3548213042a1ef2793c5a11dfd3c7678e821303fa083c4584f1d9e3a23840fc88b89e4b01540cf4f2384f21abc2934f218a0e2ca25c7cb9d171e2e1a78fc053070e0ac2304c609100607e43f44f1d841607dc4a34efb9df61aa43e44e4982de392278dc29f1b7e0dfc32c86329e333c5410c891d053e248278acf1511393c5e71984309e2b0a7c4504f13922a086444b4f11880e) (ReplayFast.packedGroup 6 0x32a4661835118252886223848a94232cf47528f24938714441174921821604ba3bdcddd09bd17063bd8aad0b823b3c54d826b04de2b2c11e88ae90b70c1c77e45c19d8e17043bd8acb04d605340aa826f04d204bc7bd477b8346069455d45c1834609b413485c1040207fc101818d12ca0c6c3f745c195963b1c510814d02aa09a4527812f15760484139882c88bb09bc134892111290aae29a8490854b12ec3e74283874e16842428237031a020477f86a302763cda03fc535077d00fe1528afb055601fc59284a305d62a8c5198065007d01fe1528afb055611745198067007f299c3bd82831fa62acc56f81850242035c2ee85df0b82174c01f807f142207346f3477b868a3bac5338351166111761528afb14ce11741a283511dd62cc222ec2ab054a2bec3bd82a515f6107c2128de70176073418f8b4709a23b8a155c2a515f600bc53342a585ea0b9c5198b25050e019c15580c1054a00ac53342a58076181c1a28fc91622270c7608b311676299c7e982a5151e13ec63242a586de0604021800d0cae3f5415242ab8556284417f8b111d5a0aec59d42ab85ea28cc23d824d00563f4c5a3845508ba0b9c592849500ce0a1c2118421084a00fc15f8b1110b6060415582ad001a112400c844506862cc47eac4e115653f2621184251f911dee7ea8a10808314d472b403f8846109401f80410ef53f562118425058a0ae40608fc916213f4e0618ab29fa316ec26f4fcf9d4a02b402a4fcd87de05a470e44ef89de114a7e5c26f0996164a7e4c46b05553ef608c8fbc95bb039c5804a4b95ba2b341ac8a4a8bd317a42af4fc7846a182a7e2c11b0aaa09227e1cb3706a22c127e0c68b1d7d3efe5828ead142d3ef608a80229c4b046c7124fbb88060f4a2a6c54d0aa2114a4d8c41d0832105c4dd83ab13613ee6234851308a53ede16b81230c7e19bc1fa40398072181a7dac38116110b5e20e841905ad0b5620e8419092a0b5216bc06705ad2ac60918fb115620fd27d9c12307e93ec620c841b018a0caa7d7c2d70c5619aa7d6c49505b53eae1da8f90865b05bc1964fa980660124031447784da14442c9405580aa11da7d3c48908a52f865ec8be1056e2fc223bc477055d3e9628b838e9f470a4419a8df49f3f130c6b48f9f03dd3e86223849090e30a7c43844e989d613a42c94d198a26164c2758390986730cc691834f1a313e7e05381c89c6f165c6adc53f1c6e356c2af4f9d89ca138c2c9450b8a1a142c2294f9b81ca3e660bd80fa9f2f3b546b682d88b6f16dc7414f958b4a3a42171c2e306153e4e21e8e5300053e46287838e9f1f3e2c45c87c9040a2382799cf33081a04da778c2ab1de23e3623985929f173e2c10e82070f6d3e2e45882090f793e2672f81f3099a3bc27c3c5b5077a10e27b9c0231bea01240f94f7191c61f2c10e890a9edb0a3c14582f89ec734841a78d169eb711242454f53872e1e12786c505073e3c32027c449009d3cce18b8099011e36647464f078096018a770c5830aee137a75dc4130a8b026409b419b8912151206cc19b0181034e06c800501a53216235848e93b3209c41c8207105925de2338eba90570944415497390ba25cc12a899092d720b4472825511992246128889090ab21544bb49578b4a166c4d6486387da0f7c431483587da20d2488c9571eb517de18d80f11f12078c0bb89110af6160c07d81511b723b847b8805f0612039c2c78e5d1b8e13f414d8567132613e46cb8589190a3c1c00f8f5313b2102c2fb4833834a06bc63445f792d63e1425a85891f0e3db441984d70bee3dcc67e49d988162762642c177122215ec2c180fb1ee2017c18480e70b1e39746e384fd0536159c4c984f91b2e26147998c851ec53cce659840b1aa924467b8857b0b0613cc27e856709f2017c0bb85910b1e162405c830908660efc72b82e912223cca7c4c09101e132160d281af18e631b415a8c6e93b339c465988f913b2255c1cd8c85043226727c3cd8b1eb63dac5c78f619176081c471465b87be196a4acc5a112b13c4e2cf8f12881305ec2044e278976389a79dc5151c3114a628985289e4b146c79d4ea588ee3c9217ec41d05f9264e2338f6092d723e44c9896f046608e41d0896a88e311c47524f85834a06bc6394f838f1a1e5419187829f0316a44714f7f82a20f5a336c29707e619b43114f7d80e20f3c08e4f7b915e209c12788b09ef307fc10c894e906720cc413882f0f9e20a27b8c3191ee1258e4b1896f846608e44b74f7793320e7c4d340bf814a02fa7bacccd18c306a46304f7382422fc27afc4710339255e7af81ff0432255a7b8c17709fa13e448e465f9162197c46b4f5b9eb6237a7aecf5d11c131ee24a849718f53b9e44d88a9046a225a6dbcee71b6d3dbe6518b69058a32624b1c9a7046e258a462c8df118a08d44834f6b82de3daa7b6c22d1b153dae0b4882c906b0f7c41a4f699abe378a7b3c8b311b2081c4794f65847208dc48a4f638e2a1c0c11a87069ec313e42484f5f934a080c4a24f5d91a2093c41c4f5b920a081c45b4f599eb23d6c3b382030e513d6e10c81ff0e693d663898701040e1c1a72bce57077d362e794890a919f237c41b824f119d23e66c5839f074e23e22f1c2250bc53d5e7738de29eab34141628cde9ea713cc26249118b2218141e68910923b247407b49818a0a)))) (q (q (ReplayFast.packedGroup 6 0xa2c146828f05223fe43a6809105f20f745a88403081e19d43b1875f0cca1a843b085f71d0e373c0f94ff98bee3852046c09b1d2e026c0be8d61011a3db41ee8ff30ec61dac76b87670b323fb43ae84b7014a38ec3a6853f04c610741458291063210443b2875f074210a470186750d0a199410f86a11ff93b5e18d809a9ac3026c18d8d609d2f0a2c147808f08260be26b0c09b02fa083c38d409b9d42026a6a6c28d0522105c20d841d0ee61dbc1d984f69a770a3414883b307151c163828e250e1d348e3a28e870f1531463698e870db530ce2d083a708512e8e145828d052234e4685834d1a612e665cc879b0b4a1e7a5ccc59f0b421e621d6c3ad05992dfe145829106d52d3e3758e870de91b2e14782911dad1a3670f8da88c07180c1f883ef0f01180e37983eb0ded026e04d84c31fe913de073838a859b143c114421f851a0a4428385050e7a3a1c3b0420d88ee143c39e8761072a037c365842a81373fd426886d51fda1d7404f81e505160a3c18b876502da083417c807501361c6c04c86ef043e1dac2cd83ef1731087e7ff828f0522156410f83e31ff1087e0b6809f085619ec2ed80b700b62d3c10f843d0c061a3204dcff5062e1d94147828b041a1b547f6875d1ffe0be403a801f002a0a440e6809b1fbe1d8c5d1876b059a1d7c1ef8b7f186631441a88d4c859b01d47f6875d013e0b3479c84f70ed12dfe0b6809f085619ec2ed80b703b601645bf4ba39fbe1d8c03a8fed0eba05b404f859b07c22e661668d60969f0a2c1468d3b0572348a383cfdf0ec508361ee8fed0eba1b547fa83170eca05b404f828d05220834209840508221dac3b1875f0b363a5c29e86790c6a2d3c6b0807520021da47a681d90e36078c0dc874d14ea1d84743873d0e0e08dc7904b4f8daa0b3602d8706841b0f7436a82f7169e02d47fa83170eca1b540b686ef16a219e431a83dd05ee2d3c03b820d0eca3ffc7fa81cd09a2006c145844b002a0a3414782910e0e018c80087690922121416684df0fb62e645d185791dc60d1472b50019ffe3fb43ae82910b6637ec23d8dbf1ff53ffe14883a707363ff63b48ffb9bba1d825a8c3dd1b5210ac3b583a1081e1d7a5a7cfed0eba1b547fa83170eca05b404f801b05160054146870700c6016c5a880b7169e176c15a867b0855083638d86d5041a1c1a734c17b1cd13fd67fa87069ff33b5c3b14ff782f63e1a7fac76704361b527ddc28f052215247dd4ff3880a3f7a7f6c4cd1fd93fc63a6853d1c4a1d8a7f7c29f1c460e6c2b54fed851a0a3c056830a9fd73fac10b81ff0da13fae36782050e0130e614682911fd20adc61c4fe99a960d446274fe7852237727f2c29f061e1dca7f1c29107420e941cb879b1bba1e2a020c5ad0ace160c72a84df051a0a440204d1b85160a446a48d1b06a2312261ccd2f06a230e27f0c5811cad3f7e0888e6c9a130afc6844b7f85160a3466d8ce705722dfa38ec6d50e3607ec3944215826e08543af8fdf0132084438e421582ea023c36c80990f06085438e4fdf811e1b6232ac0ad0ca93f760b881328e831d04743877c9fb7307c61283c318413f6622484890ef51c7e29e8b430b2e199438f4fd7874e3bba3d2c83f042e1e9275ac1711d6935466a88907074a23c26a8c3a7074223d2572c2511e9929ee5728130817b02f402580331e0e029453d8ad381c22b4c0f94a7b84de00cc78380a51f1205dc302828d00aa35746ca828300de1b022dec04b0b7922e655181f68c6713a41a040bd809602f42dec03300c5146e75882f888e722dc10288de850711cc28d8a7a827b141c14140bd86220c6c45c80bd00b20a746a883191fae3a847ec8f131faa0e9c242813d059618cc32285bd128e389c4c645bd840616f449f4fd99356080c4a44fd79d4224426a8c31b117202f402c829d1d4222c47ed88d71aa2389c324863505960e9c7eb48b9863209c405e8059053a0c6c488816f0b523f647ed83a708623c5433a847f0c8a22e4713831111d53f6e7b0890a9fb316a40b7821903fe256c7eac3a7090a3c526d5c3af1b5502f605e8fd49faf0c644884fd59fa60c447744fd3876a039c07d4f7b88e6143c53d4f799162389c46b48178f86236c10e88169ee33bbc3d14f3781e2394240bc99b11f6085c40b49a591c6234c128890e9347208c10b89ac930708643fd4891842e26923eec8050f96082c3ee48579346224442b825b1305224612788909d7f052c2bd86888bf73afc2fd81829dff101c1b54ecf89ce0d024cac5890af614e2276c4ed08a5204e7b888130436086440248139042085c4d541d3902623cc10b8994831f086c10e88d8800f074c0f38497031e001c0da4e7d9ef2250410189949ce739cc10081ff0ff539ce4a082170fc51fa608087e9040207fc40147e98fd2085c4a34e598f7a08d43dc42b39d4a35746ca8d73056536866d080d29ca302940f94ddd81ce143c1da838c85fb099c17e8e2683f305b40fc4d5188fe39ca257c0e5095d330e1838054968f0c1c1574b3b8a2208b2264c505073e1322598c5b11cf92c4658887cd043a2392592cd4f09ae3542588c2190436201a57dc14d02b603ea56fc1e703ad2b2e72c8e229577108c7284ab388921242556c15104910f262178e3f07912a8e2dd827c9537153c1244a8f8b763a0a533c5110a71293e1e5833a9467) (q (ReplayFast.packedGroup 6 0x133e18b878d063211f636d845b843a082422d440f8822103c37e446588261bda206c407081a0e5c379445b811a1cba222cfed0e590dd67f1877c86e7081c3cc4371851a0a441b9837519c5051620c81450bda1a143338370885f02340068a8b0e6d0f161c983ad851a0a4427b430387361e02168c1570b250a8e14582910546346c1a783591a250a8e145828f052230b41b58c3d188231241e1834d05a1088e03d8191839a37ca03dc28b00f632a41518cd880f70a3c03d8cef00f60a3c1518cba8207031c11e82230bfa369a03dc07b08b20c0a03dc3030206019c016822908a2006c00a8063016201ec2ec86290d2a39146b383450ab2064427f4303851a34dc15b83031aa5040e00d8229020637cc00a897e85a708cc393419185160a44519819105a60d441508cf485a70a2c16941918542308a081c10306062fc2081c28b051a11ec5f083ad1b1e064411483c5085e1c4c26b8c7502060234380442f835e31821e2c0bb15461b0c7f5800c8323363c1478df103ca02340c88103078a31f41398c808207040c66743c588ae135c2fd43ad85162f646c78d1f19b2135c1d68df1011a09cc65443ad8516321c63581a903ce1c4c3618700860708a400d844b002a018c17ec31b091d0b4e1508cd885a30a3c148877f0d9639b47ef83d30f0e051c2bb84390c050a8e13982819d420032114c28b04522e1c14081ad19510a06145828d0452341c22587db091e124418782cd04b904ae2cd812a84530a2c146828f05220a0415c80291a4e34b411484d1173e33940ed8ee306a230da150c273052b2a2c0064281850200bc5ad4281851e2e5c1488b9b051a0a2c3ed844b091e37cc26881cd173e3b8c6de8b5a84bb1c3414f870884530a3414587db0896123a10fc22d04561604556420d8b6a38a20c8ccbb04e633ba09ac4b9096e1ddc7f68736820709cc67f40dd87861262050c4650321026e2138077063e003422584911fa101de6cb800d811a113c140828b08960a3414886cd0e52099c10f876b001a026c3b284171ffe0374377816902060734050892f06223eec03b831b01221d743b18767099e0f8c2d28d1d162e19fc35c8e030cea0a843b080db0c8a108c1c58391060614042c0858d0a1e0b44342852f0ed215041e28b8f08fe345c22c868282071c6c0468729001a0c6c0fe876681bb087c3b58e97001901de10f876b1f761d8c0068103020e1bbc2098134801b02346ab808d0e521b5404e821f0ed6099c3668281051a0a4426885ad125e09743af822907ba104c201840b0dde1d8c3b28165020e106417e830f0eba2d4433c86750cf619f432285cd0bb60c1418180db05420a8c14f82d305a21d842118e8707221cf428085810b12083406e87690b421a142a083c5075a01e403b800d0d2a111421e847d052a116a1d6c28b052202dc15c8bd685fb0bdc114c25d0ebe087c3b5892f011a1ca436a809d04ce0a3414886cb1eda0c5c3b18765061e10640b683df0eba08a47ff86ef0856041c33a86450b9a395418280db053e26a212ec21f09fa1daa114c08d0ae9087e10f82fd0eca097437783dd07c21c1a10fc2fd0eca166c1d686d502da10bc33a871d0ebe1c8417e87650daa05b404687290b36105c6ac8267052224bc2f8830f0a02087c3ae82290ed219fc7fd47219fea0eb617e87650b36105c6ac808d0e52099c1458291075a0c6c3b384b901420c443ae8fff0852380c33a86850c8a087c6ec8ffc8e3b0974377841104ba1bbc0468f6d075a15d604c871c875b097404786ee86e30dc41e3422987260e54114876085fb097479986ee84bb2d0c3b282fd02ca097217ec2fd075a1da42cb8d59125e02343948267043e2d0c3b2874d0aea0414050828f052217bc06d8e150ec2037c39e87210ec60fec1e985811be208c2390c08d0e52099c1d68769043e165c6ac892f16861d943a6857505fa041405085ef1a76385411d811f0ab20fa43904d3b96860c343b2474d883a358217ecb430eca0bf43b085f381ce34ea17ec2fd027636a41d687690b2e24bc046872904ce356410f8291051e1d347128763083217cc32e8f0c85fb36a46ac8291051e1d34712876307d2041c1d687690b2e087c046872904ce24bc20c86850c2a0f1c706864d0aea2d0c3b280a10bde385417e87609c2b036c69d4da996861d946b0c30d0eb9356614782910a7e3fc25a1c92f075a1da42cb821f011a1ca4133828f0522105c0b483ef1ffe10b433a867d0d0a3a9c7f8492f811a1ca425c84bb0ece0c3c3ae43ad8142026c3b2859b168635643b18fff075a1d84046872904ce24bc06f873d0a2237c411640a1811a1ca404e80a10daa0c443ae4d5996860ffc736814702a2390a5a1c09b0eca0fbc0b4828f05221d7c5a18e250e9a095429f8fe70ec20e5470e4b438ebe026c3b282910ec63fec2c1c3ef02d2166c1ca8b431c7e10b204dc3170ece026c12ec3190da9026e6ac808da002026c046817d0ed609743a686ef1ac20c6404887650c2206cc0f1425da002026c046817d0ed63b5c3b3859905220a3c71287630dde0fa412e85830e36129c73c86bd0cfa0c646d487648b07160c04d425d81360234800817d0ed61bbc12a825d0e9a1c6c2c1ce150372160c12350018136365c04d831920010ff61fe86caa003400438d809b0636083a800c08d0dde1d940b4809b014a) (ReplayFast.packedGroup 6 0xc0c37886f51d0e1bac084808d0dd212ec22d41098b4237b433c86750d4e17c445184b513f5036e1ef81090a8604d40a2828b051e096433a86770c1e19942f38e13078e0c9c19280db03ca02341278129145e08fc6c3824106a2019c11a8d1103a206d42fe822081b70f7c0a281350cb63904006824f1b0e08d418d8373040a173203bc135041605141468291173201dc3c187990f2a196c1ef878d1d0e1d1c21486790d4e0dc4283814500fb08d4291407780ee0dc410c870e80ef2e6413181350416051414682910832150c03e86670f02143c342866101b61dcc03b87451d0e1e2c191829f130101de20c8b990a1e04d433385f10d46051418f833700ed11161918f2e81b70c4436f8fed04121cca03ecb99026a082c0a280db088a0c4428184b709721db4395865b07be023430182351bda19e426a807c8a072e6409a820b051a0a4428185610a0a141c3a0456184c6051449886f3042b104c10a45039732150c20c8263028a0f7c21486750be214041058145051a0a4472b822288b717c428144458a861064131813504161b6432d83df0b9a141c22285f10cea30ca222c4b709721b5c7f686d081b704242a1841904c604d4105814502da3e5433a80db0a0a29d422240db81b604d2222c5f1096e12e4222876c81b7106422d81451f2a1a0433a816d051a0a442b086830be214041c880db0bde027404f85ba8d0712dc25c85bb8c063fb41b94561828a3e5433c86a7066e0dc2216c4b709761cd20a1c20b051a0a447f041358ac21cdc216879b082e1ae433a868317321e7c09a86cb028617c4280820b028a0a3414881fd0d551586341879f011a084c216879b082e1ae433a868317321e7c09a86cb028617c4280820b028a0a3414886aa82871a0c3cf86cd011a16ec366808d0ac21e5c2a1875b0a7a1e84341879f08a2113c22582131ff2050a366c6830f3e1cdc366820700191b3639b85610f2e14f43d086830f3e08246cb86e28d970984133808d0e6d1ae6216879b04161e142b0879707be1a0c5cc8145085115862b08ff30df515861058785085a1e6c7dd87a105220a3c712875b0a7e098c341879f026a2e6420b8145051a05a46ea82550cea15842f884a70a021aae72b807a8d0719fc1b8831b0dc6085c38a467f8416114427f45bb843a1b8a216c20b08a213fc1fe8797061a10b43bb44c997122e4415b8ba0885b082c3c28145051a0a442f9878f053e0c8c69684331a5e0f9c79986fa881f121411b8f168813051429185250a0e0f121d6c5af0811082e27e820a84b3168455a420b85160a4410583b91dfd082e12c87a1075a1e4428284c90b421c5c0a2848504161bf40b4840f04720234006873902f210b41888779085f12ec33f440f82d20bb2105c717081e2ed4105440f875a1e442828171085a047c392840f16a510b638b84850036005437280631e2e190411b874a84b313241d6801b002a166c21681710d06096438687150e1e0f8421780630d9e19043818fef0e120a047f68fea885f051421785038cea10a2217c70d028a191432c83110e12244c25b831b0e25096634183ad0a061e3c3cb83e1028a1144227844b085e00346f686790c6a08643cf85bb1b0e0964128821703fe050c3ad86e31b4a1cda2ddc171028a006c00a82330e92190402c8063062a1ddc0d78dbe885f09c46fb85bb085d140e22584850922140c11c8237011a00346f88df70af216ec116874704061c9a281c11f068a2ed4006816f0522331c60b80c501a63c3c17685dd0a06290a216c4c9085a1b9c37d83ad0dea1aac242816f04720bb2355c6e7011a003437481790406393437c442d885a096c140442f885e080c3cf442d875a1324216820c8c6f3fb418a8f58885b05141f7859b02d210b433c86a7051e0a441b28e1d0a7614f41e987890f2e1c3c2428ea289930eb43c5879d0f36199c2cb814508961c4424884850d721e6410d86df0992016418887731b7e18dc3558520899305dc2cb86410e8a037c11b84c90d5a198478683110ee51ae63888485051a1ae436586df00b63f945c946cb828a05dc18a86410ee61d146e782a51bd21cca35cc711090a006c00a828d00c60c543b9829f196e08e4547800c875b0ebc1d6468388023f7a333c28d052214142838d228c070a34148873f1d0e1dba2e6c28d052231421e2c47f0e8d0dce14682910e4e3a1c3974303851a0a442828507169d08361118145878a0dcc27d8303072605141b9820d0f020e5c30143738b9a0dcc3014303884e35543018395084e13ec1814603828a0e4c14582910c060dac3be4603828a0e4c228834507421e2c0bd84391f0e16bc27f45ed869634522e6c14507262dfa2d3c3471855133e2d4859d0f390dce1cf8f52859b0dcc399410389c2040a0a2c3c5028a109c1668d54881b05c4097837582a203ea166c4fb028a0e4c166840d075a0dd2206c395073a1e121bac77d07461e3a166c145084e0e4c166839b06e905160a28407078a1e2c1cf84fb0f350dc6720800c828b17b42068603099e0f7420583fb0f0e1dfc29e8107073e1e1454585cd06320c5c186800d06e21b643c1876d04c2059c2d38144881b10342674603872e133e1c983ad099d17b67f187808417082c00645cd84b60a522bac08d0e65150614f8e268a5f082436f450f896e12e43b98fed0e65051604f84b70289))) (q (ReplayFast.packedGroup 6 0x64403d83bd001a0a0400a82190e2100360c88015001a01dc38c82030dfd01de0c8800d002a023410c86fe801b007c14a800d002a087410c86ce801b005403b8219027e003203bc01f00ee16dc006407780ee026c7f687088137005410383110e5501de0a280150b4a3d1c33c863504e201dc02c809b01223cb204dc01509a23d6203bc2fb028a064403d809b003e0a341488ddd07761c2c12e8c0d19620d441644041857e329200dc5b31bf5005600a810d036a010400d86e1003e0514148813f001a083c31b807b0eea37741de84f90f32133c0b78076827f16dc00f401b80361b4c140813f1fd61b5c00f85b3028a0a446ee86db0a12037c71a8f1a8037007c2d9801b089606840a28291062a37a4741800d03fe1c9c395831d0e6605bc2d484310cf219746ee8e230e5d00560da8015003602c403181450452026c00f828b051a2dac5b682b70a6a2dd2020c01b021a112c0d087130e060744367801f052237740208a8b0e1a1c440068fef027e1c220e8cde90e020c5438484bb003e05141488ddd0f9e1c320dac01b021a112c0d0801f028a0a4402c82291bba0ef40da87130e061c3438881d1062a37a438482a50e0107463678fef061e1c220dac10d0036112c0d081a701360a2c1468c5d0572316a09fcfed062a3faa09acb6d056e2dd2087c2b9058a32da086cdef003d036e1de8f9a815f14242224041803e051400d8015063a010204dc01f052a036c0a280150136006c0318229015e3fb46a6827704ea007c1478291042e1c246ee83bd0776027c12e870d0e221c2c2b58fef08621c0c33a85110c8a0c142b8837f06f604fc1918e630e09036e00f8145002a026c00d8063045202bc7f6827704ea0a4436786d71bba0ef40d781ad0db61b7c14f8f14815f3fac04dc27704ea09c400f8145052218dc04d8f591bba0c74057870d0e121c442178700815f026c6f8801f167607fc169409b803e026c1de820c8137007c04d8ef31bde373a04dc271013618dc00f82911bba02bc13b8275028a036c38687090e2210c433c865d1c4637bc38140db803e0a84145828f052206bc10c8d8f17a233e466e8cf31a0a00b46868c26815f007c225820f1bd2373c25789c28137112c17e4077828a1d1c3cc8acb0f19010603183bd0451007e05781d10082026c33f801f063601dc3cc409b81360c4433f810d06361dd406d8d971ff20034103872a821b04d42d0867f01360104105814505160a34148831b01b607346cb8ff9012201ec006842d077e395c7018e870a021ab420481fb0a41036e18d81350b4219fc04d8041041605141468291041a0efc72b8e870a0215e406d83dd021e19e43538e41001a06d4204810d03f708d41e240db8cfe152c2b3409b862219fc7dd8041003e04d40a287570dda1d543a782590cf219d432e86a70c8a026c06d831b0eb1036e00f80410eae04d42d08145096e0cdc48980da83a302bc74b867e836b16242bc813500821bdc2d08303028a148423d847f09be1be2057c0410416051405783bf044502be020867f015e0c7c7f68e411aad02be057828d0522039c1c885890af214041ee81b4821b059c09a85a300820514228844f08961484356867d021e1d1408682571e4506d60208135028a2a8c00681b50d5a19f408786df042e1c420dac135001a168c0a289fb0a4102be146829101ce0e442c085790ace19fa020c5f3036a010433f83fd026a082c148830d08160c5c3b680af0ee21dd457b83e708fe352a020c1b50cfe0ff4105830d0eda01043b841b58cfe0ff400f820b036a0c6420583171f062bdc0e88dc30ea1074609a847f17460a7c23e41b58cfe007c0da829f1b861d4a0dac291051a051469684331a5e19fc1fe813504160c5c7998af71a6211fc3c1879507ce1be20a1c32302530df409f8d80821f1684214407d8a0e01f2084c10f1fb9036e14682910ea63a1c39d407788a2113c225875700ee043410981fd0ae901de03b821d059a3fe436f4077811a00343998d970a5d008629f816f15c9007e228820b09fe3eec105801f06320c5c01086d90f0608741b84021803e008403b840b062e17cc1f38af7187204d4105828b05223454690847f1f0501de03b801f026a082c205831715ee036c79986f30df21bd423f829f1745036e2f9801e80ef007c03b830d015f3ccc37840778042007c09a820b051601dc3b683e708160c5c3ba8af708fe30e46904077861a007a020c3230edd008609a80210f2a082c3bf801f08160c3457b877108fe2e8c14f85f30f11008618b801f826a051403b85ad003e1e4c2d0802100f60c6c36e816d086219e4353804115460032020c1350f2616841058145051a0a4472b83bf0b123a1c26f86af0e850086010831b0db90086108808d03f61cc200fc0770476082c010801b003e0c3c02087810636036c046800d015e09a4084820d023a0efc0bc860481b7010418d86df0b5a04d4105814505160a34147829102d6036c17c84650422093c03d83bf1cae3a1c2c4874513f63c8a06dc31b05ee1b7c2d68145042201ec0a1856680830c3c1058041042a051409a820b0de60f8c04d824f1b0e08e4385409b84160a34148809b0b12395c10640418416036c209804104190426209820b028a0a341488b310b02395c15140db87be04d432d85a1061e150c20c85ad04c60514146829101b6) (q (ReplayFast.packedGroup 6 0x10f42ae8ec119de338450d8c908b1f0a6c17a8047002e05342c38e430afa078a2c5c56105e615d418f84dd04fa043402480450b0b35a40fb457d89223e84196826b039515d618b8ff70925026e135809b030115ae062812300560cbc2ee80d68acf0b841ea410d821a158614d84fb0636124a2a9c96f1eed045e08b81138226008a055c553006a0b9c188830b0156018a2a9c4c1125515367d28f910921150601289fc8a632df415c8ce48a5f168c71082350cb21a8c742452d829638aa291c5a102da016c7ea450f82ee02940b0430386063a020a7c3f1029d142e79482391e55140e0bd80e71e9513be11081f480a30144026816089db0f3476744e986ce27da271c06f02c1138629f82551f9912ce27f81e909c6139426d84dd030107a67ad84fe804f009c0f44053804e014a1b9c02706e50cde013833686fb009c1be418f804e063a254c0270c65128e01384b288fb009c7e54477804e3462212c02709d1108e0138f9c8843009c778441f804e1b221f9c02708ed0cb60138b2c85ff009c6bf40c9804e032209cc02702710a260138dc084ff009c6e3424d804e35aa0d5c0271b090606013859282c3009c0b0414f8b2e157a060c1050a7e17a203fc1ff04021ff2021cdb909fd00fe33783f2804f01fc21284231b963ba40218027007e0934060802f056e27245858351018a3b2c0a7407f80fe12a20aec0491c1d055e12d832c81b3112424740a187362712021c157008605745124043804e00fc02183650951010e2548157014211f4313802b0085028603380650945010e013803f1392055c57980c51b960bfc575847d01b2010c55f80c10356060414485c90bf202841128aae82bf08e442c415d804e0bdc01f4157804e0bcc01f414f88ae2c4a03fc027007e0d9423e402782ba053c07b815d029e10842c5815d004e03640c58231049a01fc1ee858f02be15f420f8423029e055c2128abf04fe04cc5678ef503e60494425827310a22184423823f10b9108675680fa80ff009c03f802f049901fe013824d0182115c03f8345052e18a42f280d3024a284c5554027895201fc1b38026865f18ac327832e804f12a41ee858f02be053c0ab8421004e2cd42708abf14a629fc0158a251bce04cc56781e103e6049454f81a503ce209a270c4a9166a01fc1ee85850afa053c0ab802f1492290413f8133149a13f412481a504e625aa013c027005e00a44fa402794a6009c50044218842294c567812507ba053c0ab813309da01fc27e84e10aba2c1a210c4a900fe0d1421082970ce610fc59a8ac914e22adc2f18a94884318a42f286210c9e12a429a807f06ba0d1421084251b9600cc2498fa10636018c00b82e509de01fc1a28a5f148a113452d44ef940e0352276c4a91f9201fc1a28aeb06ba295c585802f018a3b2c7e48a57005e01fc1a2867316351386211842510e22202177c2ef05c913562238e1089472bbc2518a9e899f049406944c588fe120c41d446f88ae00bc14b407f80fe133c20f842309f20efa03fceed09aa11bc27080c10bc201fc262887905fe2c32237c07f08de107c210887289d708e475944e182ba053c23e80fa89ab13e4267407f883e108c26a834f068e138403f8a6289c313541a7824c89ab3bac26a8af306b2297a26aceeb14be3bac43d887c899f11bc26a84cf0d8d135620f8421011a13541ef83e511191356210841f011a221c1f58882899f11bc20f8421099e21d443b44cf883e10841f783e9138d131620f8423074e12e61cf89c08953053c0ae80fa88fb14d46ef446f87ba055c7ee437f802e018a199c509044e116c1bf84e106663b6a232c2830649116e2848f2e88a713c413a4451840a085c45b444f8b722492225cc49188630ba222c17106ea382a1e3c3e9078d10be30d864d0a8110b615a8be2885309dc07c405380a62b0a0b9c5a51c0d04c60b9808f0822042e0858130881f05c46e6812e881305b47a64279846a09e20f4c24b02c207a46fe4401880204447ee43fd8126021407743c99e7a36e21e3c1071b02185c79a43c5820e05a41e440018002002406a405788da11ac02b8022873b211c428885d054a21821bec2750272122a1bdc3f9075610e40a48e7a86e711b42988d6b1f3a128413a437188da123a19bc46f1f19003600684ec864f00347ec4325801a39ba191c00d13090c7600684ee862b00342a64303801a3ee217ec00d0ef50b4e0068fbc85a3003449042cd801a3dca085c00d0215066e006819a8547003428540e9801a03a2150c00d1ed10a560068f448523003453c428f801a1312051c00d01450a360068e9c851700343604283801a36ba043c00d010d0a0600686b284ef00346af40ef801a03ba011c00d004509d6006845284c711fc751425d82aa0b42095c16902550966283840e84af04047c5423f87360a9211dc5a91e8d08a62758a4e844716a44ab4221801a37d210ac39f1225084e1cd842e841f1674733420d8a2a3992105c459095107f62d78e4683f7039c7d541d387463c72040c5a1010107463e587c3073a1f1a0dac46d1b8906461c08e5e831f14b42998592828b397c141822c827f143423c410d806a018a04dc00d0a9e154c7d3408d87ce0fc41f689e680f705a40b38165100101de3f48f8e803f074c0c789830f81005600a8b79057e337200ac2b9056e2e02006c145003e) (ReplayFast.packedGroup 6 0x1b6e0b88dd30a9913ae2758961046e265a36cce7311b21f0410288b28daf1acc11f437f80220dfa36ac8db053e235a12ec4db09ba0972369c9590b3626ba368c9391296095442346cf995632d415c8b728d9b2da40d38c588d9711dc47c46c9805a1b1e76a8e531af91ae62448452897312e44e7439d90d208dc42841b1994606c45b4423f92e608fc1ce82550b3605a449c821312e90e2e073838b1ce11ace35c86b2895f31640d48ca2871716341c5438d895e0e32360c8cd117e08d446946b983fe096c127893c8d6707fc4228251109d143e0b38f231e16141446144af92d6096c12788d4871b20f4415882c81df03bc1c640a187420e9c0504373819212a2193c3730301067e2d9832680a312bc0bb80510a1e067a357c4e701991aae2d1859d12691aa606483408d473d9449382331231045e13581168d07226c45288ab1dde209208bc1170b150f5616983d487a305541e8456b869e15aa33fc8f7106108fe4c88969133e08fc4a5455387da0fac41e44778aa60e9c1cd896d046626721c5c4771f4a09d2075c0eb071519de41d8829046a20b2333c3df110d196622484fe85cb01c416982e48c6f09dc07d46338942060225ec5b3064e137c25e84528c4f232c4728235121d186e1d78d88845f07141174617838a38620dac0bd167a06d2301cde701f904ee78d829f02763c522f1c4051d690e2e19a838a8a4f167c29345e18b42165c4f542a18116020c15045df995e2ddc15c8cb88bbb0fbc7a4458f8b5a137a28cc39301f9145e2838fc685131b0c7008fa8809b09bc0f78689009a0a22216c04d03410b3600b82cc85130a240d042cd801e0b321b9cabb0a2e09d219fc33f17aa0aec5ed433f858210b2157c0e1063d0776064833e83b30cdc15741c78a5a1a220e2c5190a2a09d20c4c1cd03b2163c6f381891b1a00444968dd7038e07142508fa104d6076e25180fc83b307346cf826f0b1e379c0c48d8d001e24b42ef84c306e603846da81d90c0607742ee41d9839a163c6c6826f125a177c26183730312003c0708db51bce367c0ed81d917ba2f945aa437386e631922efc1cd0b1e3634247846d0bbe1784354458f839a379c2f18d9f0b1e07346c645e3839a379c0e68d9f1b1a076c0ec85e283bb0ae467581dd1795180e66f81dd179117f65b48c990572326a1c3c2ad1da20e1c6c181608bf3048c6d045f38afe164426f45ef8bde337415d8cd68bdf0ad41608ce88bd334f47848b8d056e2e522f3ce7f01f5163e2ee8f5503ba163c5e845e396aa3a6c5fa4593802a164c66b45e184f609f40a58e4a8bbf02940f98283031200440198e2d1dca2a6a2eecb8303ba2d322e9c0f109bd17362d685c9852a137a2e3cf111a090b3600c82cc8b773e840e445b78096015456945af81a602f4055459399d20b145bd458f858a2f222c5c0f501e605822bac1070a7a17a22b0c15302b203322a6c2771af1127e2db8a8f0925113618a83d2884b00ac6d185d71d290f663f381ff10010f462c383d8801718ac3278fad00160caa1adc493151601da178c20511690a1e1e88185893e0b92086cb3b092211a411640d3806a0bcc17a810d0092011c022803d1dfa0a6c1a285610aea0c7c26e8d6904fa162c2a2835b09f612441788e991d820d8c2a680d3175e2fbc5e181a511f1034e143806701a6113421288f881a7319c5ff8c5501a600ac0c280c31d9111366658c4919f609cc090839c884b069465a8ccb198a328460a836f024201fc42442f1884a0d6c2b0829b05e6162c0e6810d009201142ba831f1ad20b9c01a82f5008e005c77e83451d820d8c27d84fd03c615347d081cb1c12163c1788c47089a31322c7cbed17e611361e1844c884b0d6c086856105e615d418f84d109ba01240228d690b160a6c0e6827d05ce0bd402380171dfa0d14756854d09f612447d0842505e20d8c27e81e30396382474c858f11f2275422683c30aa62efa2c7cbb7175a2f045e682250aba09cc4b4444d91f227544aa820110351096179857505ea01242128bab174a23e40d28ba6884b12540e6804905360d141b18425160618fc31585c70d16113421e855d180d10966208bfb11f2069460842f180ce048c01582f086b70a6c1b3835b0b2604342b082f30aea0c7c02480451ad2162c14d854509b60b9c17a80470032005c77e854d09f6124455984690b5e382417f83431a7e30ec6a18be719da2754091855d11190d6e2c9810d0ac20bcc2ba831f09ba01240228d690b16163c26d82e705ea011c00c80171dfa0a6c6a0835b084a15341a18e090b5e390c2448147062a0f622d7cfa11405164e14d82f305ce00d417a8efd068a164c61f8d2917d6031401580d50bba193c7608d451436325a2c9c56105360bcc2c58575063e137413e810d009201146b482e7006a0bd402380171dfa16ec2c98bdf1d8213ec27e81e30a9a16bc5f445bb8ac20a6c179858b0aea0c7c26e827d021a01240228d6905ce00d417a8047002e3bf461a8ec109f613f40f1854d187a16be7d081cb11f20dbc704807f13aa25422c9c58b039a0a6c1a2812301a6177c2e980030b260b9c77e80351a5615841798575063e137413e810d009201146b4804705363b0427d854d1a8e23e41b78201042e250a2c9c12305360d142b080d30bbe1a3c2ee864f05e615d418f84d10b16073417380351dfa))))) (q (q (q (ReplayFast.packedGroup 6 0x34151847c810f196453980868ccf13bc6cd45a78f721f043e387bd0f9a1f2c38c85618a0e05bc59444ef8296056407d41f583ea158427740078352001a225c39308950f6e21383da850f01c4143433381be0cca297c39f0a5d0e1e0258386804f09b4013457587d215d2257c833095d0f8e4b188c4862b2a0c2d3831487c30f8c445889307c22212302c27d1d7e09ea2adc5fd024e04945d343e38ab60fbc1f189e88bfb3024650812317711456224851501d9094e1298f5b0501153e0b68e30897708e411b87ee849f3d3c3d487f7049e1eca0f5c4bb135506660f58e0e8227153c089819904e917c658889a3121917862f78d768bbf339c68082b719b502b609086e681533e2405480ad055917261408e170b350d861b08a728b4b048c0938c268aa7154c193459b844207b22adc72d13d915160b484308a871b9c12785431eba07fc49d45438432081a271c857071a2c4410d87a8809f365402a8281009e07b225dc25b13dd12e62088544831b06343f343db8bc2166c2d289ee814302841d2839713b50ec61d882ac873b27844864103992a322468a81031a1d0c9e33f88f0849715e41254315911a0f94441424b8b021624193424781963df209ac0a1097104ae70c8581048d005600a84bd002a14d407e4105840a209a043c31507b5010e2d985d2802b03f400a8a3d02e237342968605010d01061258676802b04ac0218aa3020a0c6c1ce864b01fa0c5c187822d0726010439a8627118a19dc2b386750c8a105c2cd871903c606cc30886c10372021411a88c111ae3de445882650a0e12ec14e80150be2156c2f4404180860e7407e8393061e0c5c551831b16be010414e81350d8606e42a141358e660214271813488430fc441b439d862e010c55184210c960e72210c0fd07262d7c0c48682873b08b4366424b873a08e4119885282a3054400b80190ccd04d62398732820b0414095c5ad00861722082ca3d1b9a2a8c02180fd072601d418d85371dc2192c125822d0bbe04d43138677071a1b0408285930256108446245df96be150e1c68f6e88432d2c2dc83130841138e0fc86750c8a3de43958205081f3bbc45e43c5816a3e5a19bc5430789073e2d08ef7019b168429040858e4a1f2a021c15f0086015e042840e8087043455180430a5a35a451e84dd08f60c6c248832d00ae19642b18549062e24740b186d9019a19dc462871907da1c9435b82350a0e2302066c4e3035a06944b1827310c62d8a02bca3d09ba057c07e8491065a14ec021852d1b9a0e4c55183b9030e13f41ae8057037e04d433b88c5071a3f343134043947a373455984dd019a1244234846b065a010c32c85630a920c5c2ac852d1ad23e8407e815f039a2a8c18d84d11cae3b3c00e81cb03c60bac36c85df0bfa1b3c21e868b0c5a073c41a88ce839f1c74390873106b2073c5fb40cd8a5a35a46e6815f01fa2a8c18d8187055613f41ae846b0bfa0cdc0df805784ee033402b4337866e0e32366c1890d45021e0b88317010e0efa09ac13509c706b40d28b60866f1b343598f4f04021b420afcaa3063614b42c24135866e057c11b839d12be25a2042c093010a09dc6dd406d80da138a087c0131e05021e04380f68083010408781348e6b06b40d281af16c9082e10586728e671ef43e38f710f991cc65b381a718a518ce3de87a304b61f32035ca1d0c6601aa020ccad00822daa397c02d1d6d082e6ba820a8e5b0fa44f24235840a08d4456472b905e389c41342f185e2236a275c4eb1aa11ca63dc88ad040a2302298c53119b11c9e458809d1e711c96471820511751c8662f81a716dd1c7e26183248e3b2dac0d38c5a866f216419b46a38d463b9a38dc2c717091c6672c87ca89d713ac1d083a512de269a118c32d04e907160e282308e2f07141164715893a114a389c0ed1b651c3e22b845919a9127624e84a10499199e08e80528bdb0e3442b870f09020cda2d3c08d07d6199a19bc33712f609544d74113837e044c122444b9886112c1aa85a68897310c2f6844a8e2330b4620834d189105460a882b08e1f0e3442b848110b11c361a88d48866f216443441519b3a0cda0a4c15102911c2e18d8f37112911e625f84788b0b161474647038b6a299a375c6eb0e051c163828cb28e13158c2a4818505f107c60f88ef28e0f03c470288948e0b1c1465682b5196d081e4668207115d1c1615d82c119491bae24286eb13551c0e37588e08e03081c77d46e997de048462446e78dd21b9c10c89d88b9706f42e545118a220a2a37fc55d024e3e4a37ac21b0de91bf673e8f668df7012c18446f78dee3ac2374c6e910cd1be630986948def3f141bc46f584322002097c14d025d1316262888f090a20e2379cf851ee9080e379820304361fb2379c82304022572378c83b120e243c30888d28ddf1bbc101821b0fd51bbe4ad820110410a0e14181f28ddb326c65182b719311bae241847f11c51ba64ec81ff10991b9e4ec8203108d07c675580491d5202940f845cb832a09d20c1c1830b961262074c64b01d105260a4812e813716cc04d43c587c60f1203ec5a300f9098e2cf82628d8b06246b8454f8a9e091a29bc1e10a6d17862cf85e08acf05a436240ab8156034a08cc1190acd1b960728dba8bf711642fd46e387ce1c7a370c2551c6d1b7e1ae8a728dbb247c44f82170fa9) (q (ReplayFast.packedGroup 6 0x8342e541558b6216b474641518a6a0d9409a84fe827f151c252413787fa0522097c155025d04d62b28563084608c2098c19b1dc104a67af8db309bd046601880bb083d017e02f8160822f0c341bc41038d5a198430a81288103040c4208081154620fa040c27100a20202081c051137d03fe24b81b681db329c6558cc50692332a066c421064d032618d80c9097a1f2a064c0ed063603343e080c90f86039c32583af1cf61f146d583211ce22a8c3de80bd16021e8c1e385cd0f9903b6325831b0a3a2a8c70c8718819b0c6c18b83450a3a192c55185cd1c32169a064c317063612f43e587c70b4203243e685ad1546137c6fd87bd09821edc0b782130f7d032618d80c9061e1efa064c31b0f8e12f42ac80c91fa21ef41b681d1047619e432e864b1c4638643dc40c98636130c3db8267096a1f3477080cd01da1e8c7a080c8819b0c6c06687ca81db1f2c282859708361a1429f89170f75032618d87bd09861edc26087bf097e192c06480ed0e31033626087bf096a19843268214819310bc79a4011802e0044031c05100c502fe2358b4681730fe4198837b0872160478040ad8e463c72050c0a1026902962ae84b0811f14d4259408b882604da043c0130032018a041c2c3010502060c4808081070ad45c940818f4a2092030c0611d121ba2030cc23179a048c67d405f870a0772028c051011e04c40bb805100be0184168406f874a145a028c051010e2bea028c08702ee020c0308081093e18dc045870b02a211b403780508117020c05c8177010e018418d80810c6e124c4958c85091e13e412681bf1b3a0b8c045817701060c6c04080d90172124c64281fb03ba0dc4141849f053602ec04383190dce1bf448883a114662ff40d280a48103020c05e80811bce020a040c0830172021c04080e71ce213dc28981ea8103021c04180bb011627dc0be817700c218dc72e80ad1d5206fc040899509e204fc13a81c303c5020618d83110632020438286e70a8613ac08c8e4f17c102062578d510102362c1f08cfc815b06ec0f84083810e05dc07f8083010e36da051c10319b5021e098808715160ef41da823f0116028c4fb80bb063602fc0d1826f015902fe188826b04de02ec1c9831b017e029420180c8814b244437380a51ed6088c27082ec8193161c0aa826f07a239ac16f8e76817f0c4405d80bf05f20de40f140a3810e04c405c808b01e6028c18880bb077a27dc05f817701e60584030805f05f20b94143849b031d02fe27c8414814b081c468408781160c641df8d7302fa022c11f809106220c641df80a5019a02fc05c806100be05cc174808700c2017c18d8117011608fc0488177080617dc2b280c909263aa425786fd13ee0dcc14682e1034a0a82146c6e70a861bac5e28121182d05ce045823f01220c4418c83bf014a02fc030805f0172045c1ce40c9834602b60d280ac817f022c17740a581ce05dc13780bf014a16dc6b981f103760a3406483910af216042c4827f1ca103360458319077e35cc19a80b900c2017c0458319077e039c11f83cf019a09a46cb80a30829033611f808b06320cd402f8061079e0ba40668087882a0b4c04340cd8636124c188808b06320cd411f805f00c20f3c17980910172045c1ee81770bee078c2b28563019a02b40208d8b07c22b8451a812114d102b655c80ad143d03362498393070e060428083d307c601046c581730cf21a9c1f080cd1ec10f8638086ea87a71bb437389110a8605a43758f2711c50f3e05c811701220e764fb82f91d62078a19ac08b06320bbe62583be85c31bac2428483046625c2150cc0118e20d44636423f9bce04c20f5c08b02ee028c354415186361c1a098c2a11ead02ae2aa8e611d3d022e055805f0116018409840ab8156023c04540ab81163b94798408b815602ec0a840838106022c13b4151854202ae05581590172378a055c177066a397418d8e1b05de3a84055833502ee03ec073806104ee13ec24984fd02b606fc0f181b303763aa41ce831907c60c6c2df82e1062205440f5838d04e611dc11f41eb8636124c25785ef03d50e7605e8704815b02b4523433585de386c07981e3066a185c0de82a4866b0bbc0f1817d06360eec70d806100be045c07983b901560d9427a84fd0b7e0cd4141851a866b3aac754827f014606f42ab42ef9bce386a170c3ff05c20be2176c8ef117a084c47f4071819601c41e782ee83d70e340f542a59bb6135411741eb863602043608627008218441f14119823211fc4c78967133a0a944a441c99d3e2f4c0e4855107a504664c6894712ca0a944cd4081810204647898f80810304647b58e490dd602044714119920e20dc46f890508fe143a077c3e1090a0e7419a84c481570da41b380ab011e1112055c31b06ce03f4055831902ee03ec07280e700c20da41b184fb04ee020c08c84fd1bce05f40df80ef06360bb41f1804103d61b2c59242ed994217b466840ef85da0f8428583e300820fbc07782390c4d142e2ad84c5199907ae4ef850b03d633ea176c0e705da046413b40ab990a02aa176c3e113aa0e7c4ee8a6d13a5020621882ed0cf2230c3538080866b0fa41f78900831b1fc40c687c681df1774435401d803a0cd4077455381e21824137818083df366c21681ee88fb105c20d841d136d10862a9842112110a8e1008948801b) (ReplayFast.packedGroup 6 0x2bb420e83c480bf0f3402f443995fe0afc4ff442f8832105c7d944298832105c5048fb7141d109603382d71ada1502211c2d70c72391212fc27304bd108622888df040225121e2c18907890ff61fe82d4883f0b641fecd6305bd0f867d08ab309fe264c09a43d382e2374c214412d806204b414140838fb60f4c160808287a70f4c15e82bb17150f4e38d8d0a87a305942ba401f80a2007a1e7c7ad1062085c42f43c780a21f8c1e38aa3079d0f1e02887e3078e253a1e7c941042e22ca1e3c21b11650e7616886b6871313f44fb4387862e3a320b3c08102ce05943e941d5922211cc06440f781ee075209ac0f70269046607b811882a303dc0a841b781ee06da047c0f7011d0df607b871486ef03dc24e41d981ee0762029c0f700a50da607b837c831f03dc0c7432d81ee12a218ac0f709450bbe07b8422850703dc20f424d81ee0cb209cc0f7027107a607b824c830303dc0c0405f81ee017a0e2c53506ba07a209dc53501e61ef41c9847b00b220142498ab31f420aac0e2846b08d21fbc11b85250d5a198414182db04da0c3c09d42db81ee16b42a4832c850703cc0438059061e0e4c3fc813b1c420d041c887fc82771fe41c983b9075e20043fe85a10a0a04ea0e2cb35038909ee73d83311efd09de025861e84df09cc199426d956613fa046c3151b6202344e583ef138d072e019822e80db03dc03681ca84d30b7432a4257842e08643ef831b1265044e0f081870225076e07b81da83e3178421985de82af0fbc0ab41eb818607aa0d6c03502e506a60bd85e682fb03dc02880f5083d04060d481ad020205f42578c171bb63ab4750803300a20dfc04389f7049609dc2a684f506d203ec2328cd102f60494176417d8352069460081ad017a31bc0808033095e3ab462b8c730c0e0d141b1836918e231dc50d8ed902f907762778d68820306a412b80f7035a00cc031804500a2021c08081a9017a09b40d28c6d176231bc15a8f850b16300422c8c5718d2030c09081f106ee077463b826918e109b607b81ad0066018c0228051010e04040d480bd195a2f14382870f0b16305c64784af018604840f8837703ba33446638269868a13b212bccd5034a31e2080c257034a06b405e8705035a03d40d48257034a33546568033031201440438d8f18fe166c0f3827b020217ec1758cbe84af06b40288033035202f46318c6d18de31e415a80871f0a03d46c7859b18d209ec13980770b9a0bbc2ae82f718ed06a60d481af035a02f412b86f318ba0adc7568c5a84af0aec62e41ad835a095c5b281a516bd095e0d78b5e835b06b45af42458a62091415e82b516f1091666b82c316f5036606c8225850601da106c1bb1836083461385af16b2062461482f505e62ea417389f7184a02d40128c1f092a3b542e883630c562c0c610420d8376306c10682f5175108361068b59185211540c481bb18360094173837b183d083661484d708aa06240dd8c1b05ce0bd41798c1f175212546be80670d1618ac16d8edf1fb506ee0dd8b5905c60832003c62d0bea001a106c1bb16b2083461382b7017a3072106c1bb16b200cc1068225045e130c247422588ce08ba106cea117f230240d2805100ee083408684890e321c9411a88c1044a301a106c1bb16b202f460e82b50556308a0ddc29300b20ae416182c5183a308c613846b0376074600a848e837703dc235837108e23f3c6328d5d1d4a366c0e884a28347005403b415b89a20dc20a6c1b90b9104be0dc824502a606ea07bc12f02b60534137826900a201dc2f985af01ed04be028826f0b2215fc097847b09be08320c5c5c5090d04be2c385910afe163413481a3031604bc26f8386842701443f4412f8346062c1378aa51d8e28d457085910afe09a40978a690242137c373418b84ae062c028821284af11740f1809104d904be04c812e8347095c0d18ec5158d095e57381a383660e2402881a303ce06242e0826f04d2095c2fd82eb15aa3b14562438983c61172136ca9704da2a620c5c1a30316056c2c3857f029a09bc00a801101f614d42be426d834609b41378269034a0894394438780a2154a11ec46d0e250756196853881ff0e04761406983aa08f403480fe870b1a2c362437b89ae02d43634373884a1a4a1afc24f071a1acc193435b871a1b5c42a434b9b3a097219ac2f9061e0de2199c32708e61c9c39243278402252449b825912890bbe4a588e50402201a176c2ed020a1e9c0ff87a285db219441687ab10d209644284105842e0412172c01f0e3e1b620f9c4ef03e506862248f3b03410b8e0288fa880270064009806285c301441ad42df88b235f200ec01300390b4e385858481730eac05c42d182de01442a742a186663a3a11ac23904690a362258710850f077c37f426b984a33dc1a8834b19b600e467d410b82e2042a133c55b0bfa2f0c0908c14849713ec303423f83121b7211dc3b909ee0d7c7174231806a018a117c2cd00c5088e1748654843f25344e6413f898e04fa089cd650226087a109c26f041b09a403b420780a201da0f8c12503d70d640eec02f1d9904260b8810905ee37e20e8c4a11e3e08ba0e1c05106820cec0438d88837f1bd440e41bb9cb61a720d8c1b1035e06b45c041b784960e2201cc367007105f61aa84ce82ef124c632801482e7014478340498092187a0b0c1870376))) (q (ReplayFast.packedGroup 6 0xc52a815b13e60b1453580d78a6a00ee23584908013003c001803b001229ac5378669036a1882004c00f000600b420e84190836105c09183f50cd619c433785c30bca1894722843b050a002406b4141824e000c007814102b62c3c15b8b410376170c31086691689056e03c8435017e0c1c02583091dd20ec40ec82ef075626c42a484fe8283283c0018141058a2d020a0c003052614d40bb412780060504093835906a22ce45978199161e056c001812706b2050459c8351165e066458784e700f20d1405f808f1e660ae450783c90066091c0be41bb855a2cd454641278282000c5328a61069a29740cc8a55007629ac093866b036b170c15681a7966a28fa0ccc053017d049e0018a65028229841a282930832105c047855907ee049c525414180060d5c1a98a64817f069c03c83fb00f2107420c830d06320c5c40689bd0436239a03cc419082e01e420e843680f3003c2b7841d028215b420b82c707ba0ba41ff840300f2389405f8199136627440dd897d06220c3c09088110abe1ad430782410366087a0ccc079058e100c1ff82e90006003c0cc8a5d14b229bc1a482d7092a2984315808f0d161b145354199817e01e4001800f02420d4456c40bf80f20b1c20183ff05d202fc0078003005a107420d841710fe21bc43b888d03320c3c44484a704520afc1a88b1c80f30b1c20183ff05d202fc001841d0836105c190807910fe21bc43b888d03320c3c444822906ae06d40e2827a80f30b1c20183ff05d20f740078003005a15cc2b7856d082e01e419889d1061e27340dd81210abe1aec34d8ad701a2108c22b84d88377003c001802d14b203445374079858e0f2c1e684e708060ffc05f8003082e01e412484ff03762a2c42a4079858e100c1ff82e90006003c20e841706ae0b7423e819900a2203c18f807909a2107c58f808f07022c9c15b8b0885bb000c1ab800f02420b1c1e584e708060ffc27f828f031e2b6a163c2dd0636134405f8003001e107420c841b082e0c3c437880f00f20b1c19c83690cd21cbc31084430c9e0ca452e8123165d0da620e8417017e0b74187886f024e000c1498a4a8673000c14982dd083a0c3c20b80bf10de049c525833085bb014416e4127801e04840938a64858f0b1c00742dd834e0b7418f42c794de048c5a241a780060a4c17c40bf817e0c3c08f80030526106420d8417034e0ba420284130822274c4f189e7138e08a41ab8351036a023c13d8b491f860adc1c08b1884f7003c001802d094e0afc5938b1d00763ed20dac00f000600b459f81b5163d08a60078003005a296453781b5894e0afa0d3c0bf06220c3c00182930832105c17c82dd085d0666001829314de3f0c1ab8339167e03fc0478b1902bb0adc5a4415b80762d0205fc419082e10742f189ba8173014418f4071817215e413d403d9372202c10e898880770adc001c00f007a000c17982e7017e00ec14d8edf068a0574038815b14dd057620c8417164629645588b1c80e30b5c24a80658c560e1201dc03b13e60b1c2748a6080770bcc436806500763b0458f80711671056e5a28071165502fe5a08a6b164e21b40384065858e27cc1738428800700f4173803d001e019452c82f31646048c0c48419082e16bc50480b500061754337886d07e9019603283c50b5e27ca032c41d05e627dc1a2836300e22cbc7d886530c7a0b645a2405d831229da01ec42515fe0da4007803d0cde2be45828229159900f62e786310c7e1a4416b8aed00ca2a7402e846d1986246c57484e5160a00f41b88199049900f60c4841d083600f414284410876056c256405d94fa0ab457480bf10b600f44ff8025016a069c02e40658bfe019453e8adf1609019603281b30baa06240ae854113fd05762368b3502ba06d42488d951fee11f213dc57704f510961b48af9001e2c14566855d03be08a4337869109ae10f21e2c18908490e0e1a78fb086d30da4582424d89ba07a4126849086d3003c20e83c513fe0ba457682d90c7618040288fa914fa0ab405e8ae8857f0b5c6b68a768453106420b81270aba0fda007ca19147608a4511802f001e0d1433986210c9e3ec4515835d145a0b0451b8229144600bc007834505860ad44f88369144d08a6007834506c628ac7d886530c7a0b9c51482d51475003e1148a31001e0afc51b808f0ab228ec1c183558832105c1ac802f08b219b215fc355144e0afc15b8a22857f0a6c15f89f0875318bc31e82d486ab0d544f882c5070727dc5114355801e08a4518841b082e0a6c511835908de18843278fb114560e04774830d1381003e516800f14461114516800f144600bc1148a3106aa0e0c1b482b5144d0e0e516800f14460b0c4f8436990b61172007c22914620d5420d8417053627c415e8a2705ce181c514800f14760b1c16a8a370c7e11ac6da8663061e3ae41d4422984520bcc511422988ca0d441ab8a2b145a139c2198229146e023c29a85630aca0efc126838306d108a621982c5056e27c451386fb070208a40c783be88cb0bcc511802f05d2117651480d11475114616a8aec888b0b0451b4029805200bc4f940d181a20b5221bc9bb061e0c44217c9e31036086c4804331883a105c23e83311365087e6ca821e855b107420d8f1880e3019c20e84191f5e10ba029c381060e0ab423e8071086e014a1e2c2e9004a) (q (ReplayFast.packedGroup 6 0xc5c00440bf8312095c49440bb83121f7410b8926815b0e8c05640a39e761a8a050c19b0629026e0a38374812f00cc36d408f88420f643e3408d84460c7a035c06b011a010a035c08d05ea136c047806b1ad2054c0a58119002901ae244804903b616040358def0859023e046831b1171023618b830f05ee0bd404785b30636026404b8089033e12f426d853500060df4295824d05de04e40d585511d02026c27d8a8b0676023411e828b002a021c172826b08960d6a04dc19f0a2207ba035c5b3098637ec344809b00d5023e187805505ea005477e8ee9076a3b747bd801481170114185403981160e6c1d38039103208144a9408b81160e7c40f408b80722054102895080f30cbc2e88a7680db14d459a807906ca0aac045808f15460ee407980f5021a11a418d8fa10066018c141804501763f146b4806d0066018c022831b1f8a35a46f381e300ea097429d835f0726028c17680a118b23924065818c817700cc0318045166a35a429a807906ca0aac045808f15460ee4086831b072611ec05d80bf0e6604ec1ec81ff05da3bbc3f640cb820a10841028217081d02fe01e89590a4a1ab433e8e91084102ee0198063008a2cd46b4831b06fe14d407a828300f20d94155808b011e021c08e8de715460ee408684bf0082093429d824303c601d4050c0590726028405181ff042e08e43f540a380b20ccc09d40a187c6189c38c826f1f99023e07a8469080202541a58132811713f403cc31b0a6a0aac1bf808704da12fc234846b05b603d417f8ecf1cae3ccc019811d0505014e29a897714423d6c0a8403f807e395427e84f907c100fe07e84fd05360a542d6831b02720604001854906fe11ac0198de700c60114029830b007e07843844053861e061201fc0fd045a0a542d681810636021c01984fd0a920cb40fa8de7039a1b6c27c8139026a38a4001846b0716028414d8e4105ca0bb4076828d07c60fb438680a2807b1c9410b82a2807326641d3899c80533aec6c6808a800300047534019800217aa007c923039e249a004c7d9042e2292003c13107e500160c4854080070bbc13a4001800a00042358003017614d4245800702fa0062001c03f00060024007803f00122cfc01f800908b2000c0c482eb163e0b5424a862b0d16029456d4019800a00042358003083a106420b82eb062e0c3c22689ba8013001406b80018002000c17a8ae916322b4452a80090079001e0be84e706ba0e0407f8053067600640658de50cb20ac2002c007011e02ec01c8acd157a01e40be8af9024a00a40028643031209cc3098ebd1f7d00a600180bb00722b3403c817d15f2049455e8059031200a40f08a9d160a125c22a84d70aba12ac37c825e805337240404007800e0b145718a6b02fa2d045a480098aba0d52003c003000e0bac5358b27005e0bdc5a48b4106b20342003c003007e001c1758b1f017e2cfa003c001000e038c50289f90322282c661802913e60d4400440e3800e000c024800315260bac05f8a84800f000c6c78006817f062426b83fc800f000c0c4800715520bac26b83fd1541001e0c480030832079c00382eb03062caa003c18908ae001c26b8fc0807300e400140bb807e000c17a8af4811f000c17a8afe807f146405e80011582023c5028003007e0b0458a80491502069405d8393083a105c30f80e3008a03ec0bd817911d20c3c06c408f858600fe0008003007e000c0ad808f04ee27fa047c0590a3100fe17a8ae8807b0bdc58740099412034450b40018002056c001800915ea001431d8601055a049c53e400980060bac00080090c5e18f415a8b3f05aa2c7a004c00105720ab415a8008800302fc000835d007a023c2ac80030832105c17b8141168a2cd45498a6f055a0d6401f86308283000c17b80bf00020d7401e808f0ab2050459a815d055a18bc31e82d516460d5452c415d951a0d5451f40bf807a14d40ad80050c7618041568c6514f900f601e815b017d00f6001815d017605040ad803d15da0ea41568fa914f900f6001815d0176050415b8b2705aa18ec30082ad007905760ae82b7057228520aec15b087102fe0ae8b048003056c000800315e20adc5998b35166e2a1c156862f0c7a0b5405f414185d6000a05fc2eb1639001600182eb08a22c12000c00305ea00145288141017e001457a8fb10cae19442f28601055a29f420e841b166a2bfc230800105090506002800300f20d3c0a0417d85ee000a05fc005000602fc1a382f502830bdc57c40bf800a02fc32886010281056e17a80028283000c17a82ad14fa000c093c2bd009227fa05fc0051f6201e600182f514a1001615a8004801f0bdc59c4005800a0d341a8800305ee2992002c0050c42170c32782b9055a3ec403c40058832106c007832b0652001421f8296801f194430082b9055a003c03cc009056e0ab40d38a6a801f194430082ad05720adc004800f142a2cd44fc400f805e1944300800e807b3ea4548400f855a000c0248673152500260018a0d00922a22001c0bf05d201e4001817f024e10741868319062e00240078071130e202410e89b4801f01e418b8319061a000c0bf841d083600f2004c079062e0c64186800302fe107420c898b137a08744064003824e003c0018419082e0504004815b02460fd4335866f0c9e18941c18669017e2c640298b3682b7) (ReplayFast.packedGroup 6 0x3d8c1ac8fe88037006c4838d9900c2006c18b8906803702ec058883b010a234c00d868d121d021605a80bf00c20c6c04240bf816a22ec02887cb04122a8c48540b58036243c71c81b900c202d46cd401b80360144720881280372a8c18d87cb052a163c01e801b09d2072c0bb40bb831222a2058c00301623a8403240b182ea238c05d817506361f2c01e816d0052243c21388f51aa202c41f58e3b11a6269429f8e1c8177113c48380bb06361f2c2d48e910cea191433c863504e200f40c4830f11da02fc1d788fd1fde2324062847b09d236fc02c8176818b192c70c40bf86361f2c476809f09a2006c32581dd00aa35bc47e829f1a6a118c1828d3708aa35f422f818a817709c418d87cb007a113c1c988f9061e006c32581dd00aa39c205ac0b10006156418b852d051206cc0dc86f0816339d4001406580a2204a030c90b11c6087402887ca80970cfc5f040478f76233410e88d0808700d4020c371008500d629a86030d720ddc0f14017920a23847ae8d86801f3ab44fb84fb035a003c06989f7006a0b8c00482f505e622640318051002e011c0d4831f1d42040432580e91ade010447c8060801f0bcc025800f0b5e3402007c04b05ea0b9c17d85af1a0a2f4467982d90312190c2ec820d0b4a003a025c03513ee13f4125803501620b9c02582fb05e60bd4032810b061a0c3c0778edf07a901966818bcf19e2125403282d881630a3c27a89f6811714cc2b286de8097012c04540a781fa1034018854c814b0b8c0804019813e197400c40a38a6a0aac1c48658812f0b4403d8864805b054c3578220805700ac0518de716e100ae015809706e23a840164097999e322c04b8bc105ea0bac17b81e11952327c63d8ccb000e157401783590415025e6458ccd199e115401581cd012e31f464f80a701620a1c66582f305d232a43648cba812f11546bd868b0c5a075c0f2806980a23a8403b402b999e028c5b880090636028c5b88ca900d232ec18b82e905d63ea46658bc1014a00ac0868aa3012e001c091835905da13ec1e740699952073426882df0d26368c345862d193e32340038069005e030c63e80cf03c204845e040ad89e61052053c0a316e23ea40808c9f03c23a84206807703723d72052cccf199a135c1748ccb014a02c41438c9e814b028c5b880331e0e1c12051c05901f90286134831e81033d443238aa680e30fe4038407982e2186a02ec29f0601014e1ed843080872a2c016c0511256000c17080d9030e08bc29640258e3212ec012402b8986072a00dc01b18ca077200dc01b09120df433340258f96201411987f2801701443d84009806a001c1798ec105363b7c17a834505ce16bc005802b004a062400440258b5e001c0128cbd197e062409184d706e610f42ae8c9c804b001c01585af1dbe12540128cd103121b1434985d704ce29da012c4950056048c012856b0d8a331a012c6930bae0172005cbc3177a2f1c5df8bc1178a12541e186c50d1618ac00589d706da0dbc17d8ee9177500265e38cc11992334c0628008801f00ac53b4009824601e2003c00700120bcc60540099832001c00482f7174d002660481df005a116400382e9181e00245ab80b5058a1b1c60b82c309a2014c6094007801e2e9c60a8189008630641738c0f00ce125400385af13ee2d5c2a085d10c562c0c1b18c10800f0b9c6078c190312305c003845516ae00941bd406f8a6a124c03681768087302c00782f90086305c0048b5718160ae4606846b19860742004c043182e00cc00480511d42018c6098fa9008a01b406c4043858a2d5c05e82b71819003e17a8c15183206241758c0f001e1a2c3168d8f180630240348c04801f12546058459014a3022004c0bd056a3032003cc17035a303415d8ead1825000e750805101e207dc746800902aa003c0038fa100060934236854b1f3d003e0048e8d02aa174a003c00902aa3a340fb80f109be02840cd800701fa09fc0f940099d1a07dc0788009001e12246f7837d03dd003e746804300133a340c480091e8606240048927014e24a43e9889b02da0fac007806f0d4606bc70c85010739003e0c480091252029c0b88189124e1f4c0b683a3084e226c1a281f701e2020435180a3035e064c3728e5d001e02f42808e570c3e021c2f18340810306243e9816d00df226c24280ac8013029c0c4806f115222ac0c487b502d63a341c3800907460fac0e986790d4e01f444b8e190a021adc23d864a80df02ec11c80bf014e062406580ed00de1584004406f83123ccc037808081973a340c480cb017608e405f80a702de2ca406bc5011c31029e06b80a681a30ee47cc40a78312038c35586a301da029c06880bb017e085c3eb80eb00123ccc0408167090a0e7c79f40eb82de15a2068c0a701c603b40c486a30f6a22a445588a102d6037c06880811e660cf400440d19d1a06240ab8f3500121864189865d1e1a2272053c1890d46038c11f8e8d014e020407580d1115503ae746818901d6032a076c189112e085c3e840a7875e3a340fb817115ba374405e82d30d8613dc6b780a71f46192c2dd80311bf103ae1d7852903ee03c40c480bf02ae02040b88add1ba202f416682d309ee03ac30f815314f5038e0c48e8d1e86062449387d31136096448a80d781ca035c7d4822a81af3864746815f18ca192a068c1570197)))) (q (q (ReplayFast.packedGroup 6 0x11602887ae808701443fe403f80a2200201cc051100900ce0288806803301443ff400f876e124a004c03f061e003c1c98039007e0c5c00c8aa305c60404064801b00a20dfc01980e900c601146b4864b003a03d414180870b7a03cc02c81d505da16840b485450cea19ec32285db0012010c102823502ae173445e404391623de432f809d0daa0b3c05b83af072201d417c805f079a02b2004c03900320b8c007803f0202006c55183170066018c0228d6903aa1684064805106fe03a402c8293001227dc0658235075e1b5201fcea10072006400780f300a200fc06889f70086005c00f80770176072c21980611c7a1b7a021c019014900fe1718051055e01da01cc03300c60114028801905c63a8425e84f104490066037800f80660b8c0288059013613bc750800f08f602f4086837f0506058c0bd801909263e8401f8d690606023c01c80b50056009401e82351e2a0c9c18786d48033379c021806b003201b2007c00305c60404750809b0066014436d85bd050605ec007804b071a05340e08a9b00ee09d43258478809701442de82e3020213e400d83890e0a09cc41688df074e37ac090812500960bdc745400f801e1782017c4331cad00a6072801d1b7500161068d0501b23374017800519fa0d5c033400581b23374682820d005e00a45e880051a020d642fc8672800b341410680d919ba00bc00280678ce618a42f280d50186324a002c18901b233740148bd105d233cc2198d050182176410680d919ba0d4467c808b09ce00a45e882e919e6019c02882fd04fa00145c082e31e0a038403b40c188b2190c34a80c080530bdc6808d0501b23374106802f06b219cc311868f0c4218ac1758cf308b2014401480cf1906037424c8cf907820d747678c93021e07ac0e68afc81b313a400780fc819f14dc014c11f03d6324a00ec003003a01bc00e8029062e12f425c83be80530ed41d7831b00de16f43258029026e29cc1c840cb82da0e9c78a851f059238cc0fc40c78a7e053a062c4c91b220b1468440c180a228e202fc05f068102ee23f8483003502ce26b8016815f02f475281a2815701bc07e40a780a2138a00cc92b0031028e0378fa10c0e0d8c0db40918b7238a2037c0a300dd01f641682010f5501b6048831e80bb017403e84e900da005202ec05d18c901f602e8c65007d017626d813103d1013e750801e8033010c01881730031009e3d187c707de1f32010c12f09c500760b88dd3014d0066175830a802f0074479801710723ccc482801912060f7c02887c902da05c401388e1009e243429e805d00361ac41d18021081219e44688eaf0d4e37e4453807d0226231a02ec017107204244688019120601443e48f33120a05b40b8801d11e629d47e988fa809f005c0634027802e033a00cc017107204442028fdc802f0074479811f017623ec00c801b0732009c468804f120a0fb432d890309c224347208549002e362c00184031cd639540c3828a809f009c05d8019003a23cc08f817b1b323d740278d8b00ba240c1f38641092605144fb81f080bb00646cc801b11c2168c08f80271eba234405d88fb00a21f240b2801d11e60f040fe890d07e2083c06082110dc21af43268205061a02cc0c1805d11d5013e00c801b1b32238408f80271eba02ec47d8505003a23cc1cc80510f9205947694027817623ec00e88f30156243401389050b06013a013c0ab121a02ec47d80190036141400e88f3073205ec6cc88e10c16096c6c586e301ca386411589030b0211d408d80268157000c72080510195006654580510f92059400e88f3017623ec00c8905072a0fb421586750cca02ac46886a100ee031448140ab80a21f240b2801d11e602ec47d8019120a0e541f6842b0cf219746f788c7015e116c48183210155006605d88fb003a23cc1cb8d9911c209847fb80510f92059406d88c701be0fec1868903003223aa05dc50301762434482801d11e603641d184f90035036605d890d1c820074479890507da014408f8189114e13e46b98d8b002e032e6f080768177241402887c90176059427088d1003a23cc6b988c701960c846ee801b1e423a846c540cb8ace19d43328f51009f240c75080510312013c45340bb920a00741d088f2803b3a8400e89050176006c1d380cb09fa2434470801d120a02ec02885671dde362c00180771c3e2344069c1b90255032e0658002819f2ed441c40bb81762a2c47040bb800602ec065c4b9107102ee13884fd121a0074482805100ee02ec34688d08177000c1dd80bb09de1afa05dc4c709960c72027cb2100ed00761d6801d1df2238200ec051003a0c34475890d07ba09c4799883907d202ec0bd8ff70772006c2978e5d118d00760278f3310720eb400e404f80a2366403b401d9b322384486825b0b3a01443e480cf12060f442038075061a23ac06588fb07560c342038d931c5e15e42bd8055009e0074192837905320be2065c36d0195033e2038071061a23ec47580cb81520a7c7fb83b900360e7c69940c7805220e200cc0af020e0062062c0a9014102fe113845b018e0a8205dc0bb11ba240c10e87c4817701c440b4095812a04b46fc409382e203e41e98093029102d62d486d2801b16ac00640b18a1a03da051c367014501c61d580708157046c055408581ca0a92030c061189e30c41a68c4480c3) (q (ReplayFast.packedGroup 6 0x1160228d3480c7005c00080c30052147402a830d11ae014c14e8aa70c9218d416580591695014e1d9817b01ce0e3c71784f70a260fec20381c28037030c00b80290a3a0154011859f061a235c25b84d90d321a7c32e864d042a2a9c46d801b0766354a00dc29d0052147402a8023074a0ad446c823b1a49000646f80170052147402a83a7018605b42ac80530cf21a9c2cf8001171e15c4290400191be005c014851d074e030c10488b10312226c0b6855900a619d42cf84d3025e233400085050a0e236c460806702c23c92009c01303f6006a009c0130186109c28e83a7009a008c10488b100c2018c46e8009173a01cc5d040138186109c02c81fb0046082445880610026018c46e8083018a01ce1d783df11b1013628e804c80df14141cc814280db141c11b84810a4d01ae13285090d0d01a62058003071207f40338117002a0be2033c01503c50136242804c80cb05fc1868086809b02ec00b401380260132007c013001d013e009804e802f004c00b40538026014a031c0130119018600980a080bb004c057405580261baa00fc013003d00a6009802880a3004c789404980261232023c01313190106009806c807b004c433403b8026259201bc013135500c60098978805f004c4d0402d8026266a012c0131359008e00984928043004c05c40158132004c006801503c200dc00e802d04a60acc1718046802b078400a8013003a181401040158112078401b801d06461a240a580090521002e00a80130046219c10b800a8047086c10c804a802b0104009c0251dc2192c18785cd001200bc018803b01fa13d4004801306ce0d7417c8015066a01cc37b891b07ae07240cb8115030e008a01dc01303c6000a018c009001a0c5c4fb8a73002a015472b8082805f0c3c00682f306c2005402a808306ca00ba009c03d00620124009803a808b02a400e403d8006007426181e1038d00ee38f801c806b3fdc04884931a9d00ae12a80c680530034032402780f60b440228096803b000c0048187003a3b0407e401d806a00741008209002e2a8c01280270b9a026c0068051002a020c2f48593033a157432c83650189009e01a801d0402082400b80250b9a00d400e82010412005c551809b006a007410080030412005c55180250c963b845d9806b0a2a002417e85b9011e1a3402b80a6804b0024055401d9d4200a40378029040e017400e8009004a038c01580e3040e003400d82f3062e023c01383a719f500ae0288244804b024c001401d805200d40ff803b0426007402e8032803b00ec1098003004a007402b4025806a07fc006803b007200f404783a7007600d40ff800d0072165c01e808f00fa159c33c86a7005211ec030802b004a2844751807e80c300ec01a81ff005203ac2748029001a05da01ec03b062e084a01dc029001a2a8c2494029801a00ec014801b01aa2a8c01c4029807600a475080c280533a84080803b006a084c014805f025216e409e808e805300f42ac8213001206c43258ee1176600a406f403d807600f403082130b9a00ca030caa31c82036201ec0611c82030a01dc03504e207fc0648206806b003401e8063006a000c0348aa3013a08e401d85cd015a121403a800500ae096c05a403b801a00f401a800300d231940318aa3013a08e402e80ad00ea00540c3803b0146181c1b38067073e00aa03ac317003a022c7eb80b4807b01a45518035007a040403c8427042e00347d08717064d00f601e800d18c900f60348aa300d201e401a8217001a000c01e830f127e027c02d84851e7201d400480571086211a03cc0b100d22a8c04740359d42021441380b30136081c45880cf016222dc0b6800d00360e9c74986790d021974306861d02e200a4456823504f23c8412883c7115e02fc04a807900690216059809b116202c445b80cf001a006c3468157115e08d470c8581049202146e640b3840e01742e640b19b320c5c10340a7904e20b410280ca8137239445e820500c101ae46688af040a02da01ac2f101a1003601a800d1516081a026c2e70caa02e2023c005036202cc2e3404180d6005a006c041006a000c02680e11b2a06f40dc830d001a36b427283b51cbe028427c8556801b000c0268d9501c200340de819508a50036020804d01c2365400181bd099a063c0538595001a0c340dc81b3151600d46ae81fb01fa0b346e28449013608c430f8013011a0284705834306d6029402340a78162114a026c041000603744ca8dad014e16d438180b1009a06f422940a7806a02e2023c0a701d2005c02380cd1ab601aa06ec035077a02e2020c035008100b60f6828102b200b2035c0cb043a20b201ac4bd00d600d2022c16b008902be07280dd1121014602880ae80fb014403e402180a20082013c051004d02560288094808f0144023409780a2025a046c0510119028602880a0811f014404740eb80a204ea074c0510be1039602881be804b014401240e380a218ca06fc051049d037602886f481b3014410140d580a21bba03fc05100fd01ee028807a81a301443e140cf80a21eda065c0510f45030e02887bc818301443e940bd80a21fd205bc0510f7502d602887a6815b01443f6409d80a21f82045c0510fcd021e02887f880ef01443fd406d80a2200a033c0510fc9018e02887ea80c301443e6405f80a21fba025c0510f55) (ReplayFast.packedGroup 4 0x86c000400f801201540118b5d01fa003c1dc801f06b210cc5d04013806600641f4804a801f002400880010906004c2198b891742003c4fb401387ba000400884831fee0ee401189f717150046008802f061a011c1fd80410002016c03480251e663fdc01e802300aa004c1d983b9005a013c14f83f11a723ba45d04013802200bc1fd8ff700aa008c01b8f33007a0c3402380410002016c03480250026013c038802d073e0a7c5ce8ee91a69004e1f883a50069004600b8055004600dc03480251e6600f41f48013009e0ee41e080410002016c203803517420c341cf8011005a014c0d68ed104ee111c6ff4017802639a40274013801a01a401283e5068a0f04020800100b600dc02a8597074a004c01680491d4614140814013804601a41d98b9d0cb2014c1868ed08003006c46d80170002239403488df0186082445881891136008400982a9054e0c1c09f82750342038200dc01700520004472806911be0e9c06181f90cf21a9c1314001800200a4061801700360e941cf88d911b63ccc029892500e220b414e857911ba0c346d588d70642020200dc00100c6019c46d80170036129c44d80290a3a01542cf80c31e6620b41dc88d907e23a8c35686a50cc2185434b806f0056082446e88cd164222c2033c0290a3a0154011830d0daa))) (q (ReplayFast.packedGroup 3 0x8406980610caa00c401782cf066d004e001800900ad004602a80230002062406080390022029402b40118082003c01f83a70002009c68e86790d4e01b402f80d7039d003e00080690022003c02c8f330026016c019807700960fc400d80391696010c13186ad0d4a198430a869700de00ac00c8fc50179006e0088069001e000402d80330b323ccc025801300ee01647fb80db00be0c341fd8087003212dc0358b4b0085004e00d83dd1fee015401183b91e66003c034800100b6004c01c8071008601941cf829f0089006e734800f0002016c01c801109060ee40bd8059080e00d41cf861b0085003e006800e802f) (q (ReplayFast.packedGroup 1 0x8c000800f000a09cc0038bc50242015c005400f809a00a2000c00d0052003c000805d0022000400780510006004c2918259053a005c01d803d003a) (ReplayFast.packedGroup 0 0x6002400a8ea1001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21305 : (runProg 6 (evenMask 217) (s21305,get4 s21305 0) p21305).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h82 h84 h88 h90 h100 h102 h104 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u122 (R u90 (R u82 Z1323 82) 90) 122)
  have u92 := (R u122 (R u90 (R u82 Z1329 82) 90) 122)
  have u94 := (R u122 (R u90 (R u82 Z1332 82) 90) 122)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u122 (R u113 (R u82 Z2576 82) 113) 122)
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s21305 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4855,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1188 24),Z5992,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2381,(R Z7065 u74 74),Z2381,Z2381⟩,Z3524⟩,⟨⟨(R Z273 u38 38),Z5182,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1659,Z6259,Z1659,Z1659⟩,⟨Z2665,(R Z7439 u94 94),Z2665,Z2665⟩,Z3764⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R Z5303 u84 84),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R Z1999 u40 40),Z6560,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3018,(R Z7727 u94 94),Z3018,Z3018⟩,(R Z4196 u84 84)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5704,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2217,(R Z6836 u94 94),Z2217,Z2217⟩,(R u127 Z3253 127),Z4660⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4901,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1259 u26 26),Z6062,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7122 u74 74) u94 94),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3632⟩,⟨⟨(R u15 Z320 15),(R Z5202 u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u36 Z1771 36),Z6319,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u113 Z2744 113),(R (R Z7639 u92 92) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3854⟩,⟨⟨Z688,Z5367,Z688,Z688⟩,⟨Z2083,Z6612,Z2083,Z2083⟩,⟨(R Z3092 u58 58),Z7763,(R Z3092 u58 58),(R Z3092 u58 58)⟩,Z4304⟩,⟨⟨(R (R Z967 u81 81) u84 84),Z5744,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u36 Z2253 36),Z6878,(R u36 Z2253 36),(R u36 Z2253 36)⟩,(R u63 Z3270 63),Z4732⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5085,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1471,(R Z6108 u74 74),Z1471,Z1471⟩,⟨(R u49 Z2514 49),(R Z7158 u74 74),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3668⟩,⟨⟨Z406,(R Z5236 u84 84),Z406,Z406⟩,⟨(R u36 Z1832 36),(R Z6459 u92 92),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u127 Z2840 127),(R (R Z7665 u92 92) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3880⟩,⟨⟨(R u15 Z734 15),Z5457,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2134,Z6691,Z2134,Z2134⟩,⟨(R u63 Z3136 63),Z7804,(R u63 Z3136 63),(R u63 Z3136 63)⟩,Z4444⟩,⟨⟨Z1058,Z5839,Z1058,Z1058⟩,⟨Z2295,(R Z6977 u92 92),Z2295,Z2295⟩,Z3317,(R Z4777 u84 84)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z5142,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6151 u74 74),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R Z7338 u92 92),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3722⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5265 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u102 Z1906 102),(R Z6522 u94 94),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2932 49),(R Z7697 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4040⟩,⟨⟨(R u79 Z757 79),Z5601,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u122 Z2168 122),(R Z6768 u94 94),(R u122 Z2168 122),(R u122 Z2168 122)⟩,Z3201,Z4532⟩,⟨⟨(R u82 Z1108 82),Z5862,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2351,Z7004,Z2351,Z2351⟩,Z3417,Z4802⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1192 24),Z5999,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2386,(R (R (R Z7107 u74 74) u92 92) u94 94),Z2386,Z2386⟩,Z3560⟩,⟨⟨(R u102 Z283 102),Z5187,(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6275,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2678,Z7449,Z2678,Z2678⟩,Z3794⟩,⟨⟨(R u15 Z634 15),(R Z5309 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2009 104),Z6571,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3037 63),Z7737,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4224 u84 84)⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114),Z5726,(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u114 114)⟩,⟨Z2236,Z6844,Z2236,Z2236⟩,(R u127 Z3257 127),Z4676⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5060 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1366,Z6071,Z1366,Z1366⟩,⟨(R Z2475 u40 40),(R (R (R Z7126 u74 74) u94 94) u118 118),(R Z2475 u40 40),(R Z2475 u40 40)⟩,Z3641⟩,⟨⟨(R u79 Z343 79),(R Z5206 u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1809,(R Z6343 u118 118),Z1809,Z1809⟩,⟨(R Z2774 u38 38),(R Z7647 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3861⟩,⟨⟨Z694,Z5372,Z694,Z694⟩,⟨Z2104,Z6620,Z2104,Z2104⟩,⟨(R Z3097 u58 58),Z7772,(R Z3097 u58 58),(R Z3097 u58 58)⟩,Z4328⟩,⟨⟨(R u24 Z977 24),Z5749,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨(R Z2265 u12 12),(R (R Z6890 u74 74) u94 94),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R u63 Z3274 63),Z4756⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5096,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z6124 u74 74) u92 92),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u113 Z2531 113),(R Z7163 u74 74),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3683⟩,⟨⟨(R u65 Z447 65),(R Z5245 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R u36 Z1840 36) u40 40),(R (R Z6488 u92 92) u118 118),(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z7676 u92 92) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3885⟩,⟨⟨(R u79 Z743 79),Z5462,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2138,(R Z6703 u118 118),Z2138,Z2138⟩,⟨(R u127 Z3153 127),Z7833,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4464⟩,⟨⟨(R Z1074 u81 81),Z5845,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2319,(R Z6982 u94 94),Z2319,Z2319⟩,Z3325,(R Z4781 u84 84)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5146,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6158 u74 74),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2622 113),(R Z7350 u94 94),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3739⟩,⟨⟨(R u79 Z550 79),(R Z5288 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6535,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u113 Z2952 113),(R Z7702 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4132⟩,⟨⟨(R u15 Z762 15),Z5607,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u122 Z2179 122),(R (R Z6818 u92 92) u94 94),(R u122 Z2179 122),(R u122 Z2179 122)⟩,(R u63 Z3233 63),Z4548⟩,⟨⟨Z1167,Z5868,Z1167,Z1167⟩,⟨Z2358,Z7011,Z2358,Z2358⟩,Z3458,Z4810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4885,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1196 24),Z6016,(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨(R u102 Z2392 102),(R (R Z7112 u74 74) u92 92),(R u102 Z2392 102),(R u102 Z2392 102)⟩,Z3596⟩,⟨⟨(R u102 Z289 102),Z5191,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6283,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R Z7580 u89 89) u94 94),(R (R (R Z2697 u84 84) u100 100) u114 114),(R (R (R Z2697 u84 84) u100 100) u114 114)⟩,Z3814⟩,⟨⟨(R u79 Z648 79),Z5316,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6588,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3051 127),(R Z7746 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4240 u84 84)⟩,⟨⟨Z941,Z5731,Z941,Z941⟩,⟨Z2241,Z6852,Z2241,Z2241⟩,(R u127 Z3261 127),Z4692⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5066 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1393 u89 89),Z6087,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨(R Z2479 u40 40),(R Z7134 u74 74),(R Z2479 u40 40),(R Z2479 u40 40)⟩,Z3647⟩,⟨⟨Z353,(R Z5211 u84 84),Z353,Z353⟩,⟨(R Z1815 u100 100),(R Z6428 u89 89),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2778 u38 38),(R Z7654 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3866⟩,⟨⟨(R Z719 u74 74),Z5415,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z2110,Z6660,Z2110,Z2110⟩,⟨(R u122 Z3108 122),Z7784,(R u122 Z3108 122),(R u122 Z3108 122)⟩,Z4352⟩,⟨⟨(R u24 Z989 24),Z5818,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2274,Z6929,Z2274,Z2274⟩,(R u127 Z3294 127),Z4765⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5116,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1504,(R Z6131 u74 74),Z1504,Z1504⟩,⟨(R u113 Z2537 113),(R (R Z7168 u74 74) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3699⟩,⟨⟨(R Z481 u12 12),(R Z5255 u84 84),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1885,(R Z6499 u94 94),Z1885,Z1885⟩,⟨Z2859,(R Z7682 u92 92),Z2859,Z2859⟩,Z3992⟩,⟨⟨(R u79 Z747 79),Z5495,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2145,Z6722,Z2145,Z2145⟩,⟨(R u127 Z3164 127),(R Z7844 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4488⟩,⟨⟨(R u24 Z1079 24),Z5849,(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2341,(R Z6989 u94 94),Z2341,Z2341⟩,Z3372,Z4786⟩⟩,⟨⟨⟨(R u65 Z238 65),Z5171,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1606,(R (R Z6164 u74 74) u118 118),Z1606,Z1606⟩,⟨(R u113 Z2633 113),Z7385,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3749⟩,⟨⟨(R u79 Z557 79),(R Z5294 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u102 Z1959 102),Z6547,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u122 (R u90 Z2995 90) 122),(R Z7708 u94 94),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩,Z4160⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5650,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2192,(R Z6824 u92 92),Z2192,Z2192⟩,(R u63 Z3241 63),Z4632⟩,⟨⟨(R Z1179 u88 88),Z5955,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2367,Z7028,Z2367,Z2367⟩,Z3465,Z4834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4892,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1200 24),(R Z6031 u74 74),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7116 u74 74) u92 92) u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3616⟩,⟨⟨(R u102 Z293 102),(R Z5196 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u102 Z1756 102),(R Z6302 u92 92),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2719 49),(R (R Z7633 u92 92) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3828⟩,⟨⟨(R u79 Z659 79),Z5350,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),(R Z6595 u118 118),(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7757 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4256⟩,⟨⟨Z963,Z5739,Z963,Z963⟩,⟨Z2245,Z6860,Z2245,Z2245⟩,(R u63 Z3266 63),Z4712⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5070 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1412,Z6092,Z1412,Z1412⟩,⟨Z2503,(R Z7141 u74 74),Z2503,Z2503⟩,Z3661⟩,⟨⟨(R u104 Z386 104),(R Z5219 u84 84),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u36 Z1822 36),(R (R Z6450 u92 92) u94 94),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u63 Z2815 63),(R (R Z7658 u92 92) u118 118),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3875⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z5443,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z2122,Z6675,Z2122,Z2122⟩,⟨(R Z3122 u92 92),Z7791,(R Z3122 u92 92),(R Z3122 u92 92)⟩,Z4368⟩,⟨⟨Z1051,Z5825,Z1051,Z1051⟩,⟨(R u76 Z2281 76),(R (R Z6971 u92 92) u94 94),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u127 Z3298 127),(R Z4771 u84 84)⟩⟩,⟨⟨⟨Z141,Z5136,Z141,Z141⟩,⟨Z1515,(R Z6139 u74 74),Z1515,Z1515⟩,⟨(R u49 Z2547 49),(R (R Z7332 u92 92) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3716⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z5261 u84 84),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R Z1894 u38 38),(R Z6511 u94 94),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2880 u40 40),(R Z7692 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z4024⟩,⟨⟨(R u79 Z751 79),Z5504,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2154,(R (R Z6737 u74 74) u94 94),Z2154,Z2154⟩,Z3177,Z4504⟩,⟨⟨(R u24 Z1090 24),Z5857,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2345,Z6996,Z2345,Z2345⟩,Z3380,Z4795⟩⟩,⟨⟨⟨Z261,Z5176,Z261,Z261⟩,⟨Z1629,(R Z6248 u92 92),Z1629,Z1629⟩,⟨Z2645,(R Z7395 u118 118),Z2645,Z2645⟩,Z3760⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z5299 u84 84),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6555,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R Z7720 u94 94),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩,Z4180⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z5660,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2204,(R Z6829 u94 94),Z2204,Z2204⟩,(R u127 Z3249 127),Z4648⟩,⟨⟨(R u24 Z1184 24),Z5967,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2375,(R (R Z7057 u74 74) u94 94),Z2375,Z2375⟩,Z3505,Z4851⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4856,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1189 24),Z5994,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u102 Z2382 102),(R (R Z7070 u74 74) u92 92),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3546⟩,⟨⟨(R u102 Z277 102),Z5183,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6260,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u36 Z2666 36),(R Z7441 u94 94),(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3765⟩,⟨⟨Z618,(R Z5304 u84 84),Z618,Z618⟩,⟨(R Z2001 u40 40),(R Z6562 u118 118),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z3019 63),(R (R Z7728 u94 94) u118 118),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4204 u84 84)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5706,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2218,(R (R Z6837 u94 94) u118 118),Z2218,Z2218⟩,(R u127 Z3254 127),Z4664⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4902,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z1260 u26 26),Z6063,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7123 u74 74) u94 94),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3635⟩,⟨⟨(R u79 Z328 79),(R Z5203 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u36 Z1772 36),Z6336,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2745 113),(R (R Z7640 u92 92) u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3858⟩,⟨⟨Z689,Z5369,Z689,Z689⟩,⟨Z2084,Z6615,Z2084,Z2084⟩,⟨(R Z3094 u58 58),(R Z7764 u118 118),(R Z3094 u58 58),(R Z3094 u58 58)⟩,Z4308⟩,⟨⟨(R Z969 u81 81),Z5746,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2254,(R Z6881 u118 118),Z2254,Z2254⟩,(R u63 Z3271 63),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5086,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1493,(R Z6112 u74 74),Z1493,Z1493⟩,⟨(R u49 Z2518 49),(R Z7159 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3670⟩,⟨⟨(R u1 Z414 1),(R Z5241 u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u36 Z1833 36),(R Z6460 u92 92),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u127 Z2841 127),(R Z7673 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3881⟩,⟨⟨(R u15 Z735 15),Z5458,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2135,Z6692,Z2135,Z2135⟩,⟨(R u63 Z3140 63),(R Z7806 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4452⟩,⟨⟨Z1059,Z5840,Z1059,Z1059⟩,⟨Z2300,(R Z6978 u92 92),Z2300,Z2300⟩,Z3318,(R Z4778 u84 84)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z5143,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6152 u74 74),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R Z7340 u92 92),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3729⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5266 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1912,(R Z6523 u94 94),Z1912,Z1912⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7699 u94 94),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩,Z4044⟩,⟨⟨Z758,Z5604,Z758,Z758⟩,⟨(R u122 Z2170 122),Z6775,(R u122 Z2170 122),(R u122 Z2170 122)⟩,(R u122 Z3209 122),Z4536⟩,⟨⟨(R (R (R Z1126 u88 88) u94 94) u118 118),Z5863,(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,⟨Z2352,Z7006,Z2352,Z2352⟩,Z3418,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1193 24),Z6007,(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨(R u102 Z2388 102),(R (R Z7108 u74 74) u92 92),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3572⟩,⟨⟨(R u102 Z286 102),Z5188,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6276,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2694 u100 100) u114 114),(R Z7481 u118 118),(R (R Z2694 u100 100) u114 114),(R (R Z2694 u100 100) u114 114)⟩,Z3810⟩,⟨⟨(R u79 Z645 79),(R Z5310 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2029,Z6580,Z2029,Z2029⟩,⟨(R u127 Z3045 127),Z7738,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4228 u84 84)⟩,⟨⟨Z917,Z5727,Z917,Z917⟩,⟨Z2237,Z6845,Z2237,Z2237⟩,(R u127 Z3258 127),Z4680⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5061 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6079,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨(R Z2476 u40 40),(R Z7131 u74 74),(R Z2476 u40 40),(R Z2476 u40 40)⟩,Z3642⟩,⟨⟨(R u79 Z344 79),(R Z5207 u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1812 u100 100),(R (R Z6408 u89 89) u94 94),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2775,(R Z7648 u92 92),Z2775,Z2775⟩,Z3862⟩,⟨⟨Z695,Z5394,Z695,Z695⟩,⟨Z2105,(R Z6623 u118 118),Z2105,Z2105⟩,⟨(R u122 Z3099 122),(R Z7774 u118 118),(R u122 Z3099 122),(R u122 Z3099 122)⟩,Z4340⟩,⟨⟨Z979,Z5750,Z979,Z979⟩,⟨Z2269,(R Z6896 u74 74),Z2269,Z2269⟩,(R u127 Z3291 127),Z4757⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5098,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1497 u94 94),(R (R Z6127 u74 74) u94 94),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2532 113),(R Z7164 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3684⟩,⟨⟨(R u65 Z450 65),(R Z5246 u84 84),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z6494 u94 94),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R u127 Z2850 127),(R Z7678 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3886⟩,⟨⟨(R u79 Z744 79),Z5463,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2140,(R Z6704 u118 118),Z2140,Z2140⟩,⟨(R u127 Z3154 127),Z7837,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4468⟩,⟨⟨(R Z1075 u81 81),Z5846,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2327,(R Z6983 u94 94),Z2327,Z2327⟩,Z3326,(R Z4782 u84 84)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5147,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6159 u74 74),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2623 113),Z7357,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3742⟩,⟨⟨(R u79 Z551 79),(R Z5289 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6536,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z7703 u94 94) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4140⟩,⟨⟨(R u15 Z766 15),Z5636,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2184 u74 74),(R Z6819 u92 92),(R Z2184 u74 74),(R Z2184 u74 74)⟩,(R u63 Z3234 63),Z4552⟩,⟨⟨Z1168,Z5870,Z1168,Z1168⟩,⟨Z2360,Z7012,Z2360,Z2360⟩,Z3460,Z4811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4886,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z1197 24),Z6018,(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u102 Z2394 102),(R (R Z7113 u74 74) u92 92),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3604⟩,⟨⟨Z290,Z5192,Z290,Z290⟩,⟨Z1712,(R Z6287 u118 118),Z1712,Z1712⟩,⟨(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R Z7585 u89 89) u94 94),(R (R (R Z2699 u84 84) u100 100) u114 114),(R (R (R Z2699 u84 84) u100 100) u114 114)⟩,Z3816⟩,⟨⟨(R u79 Z656 79),Z5324,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2064 104),Z6590,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u127 Z3056 127),Z7754,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4244 u84 84)⟩,⟨⟨Z960,Z5732,Z960,Z960⟩,⟨Z2242,Z6853,Z2242,Z2242⟩,(R u127 Z3263 127),Z4696⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z5067 u84 84),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1399,Z6088,Z1399,Z1399⟩,⟨(R u104 Z2491 104),(R (R Z7135 u74 74) u118 118),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3652⟩,⟨⟨(R u24 Z356 24),(R Z5215 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1817,(R Z6436 u89 89),Z1817,Z1817⟩,⟨(R Z2779 u38 38),(R Z7655 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3868⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z5416,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z2112,Z6663,Z2112,Z2112⟩,⟨(R u122 Z3109 122),Z7787,(R u122 Z3109 122),(R u122 Z3109 122)⟩,Z4356⟩,⟨⟨Z1023,Z5819,Z1023,Z1023⟩,⟨(R u76 Z2275 76),(R Z6935 u94 94),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3295 127),Z4767⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5125,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1508,(R Z6132 u74 74),Z1508,Z1508⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R Z7295 u92 92),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,Z3701⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5256 u84 84),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1886,(R Z6500 u94 94),Z1886,Z1886⟩,⟨(R u24 Z2863 24),(R (R Z7683 u92 92) u118 118),(R u24 Z2863 24),(R u24 Z2863 24)⟩,Z4000⟩,⟨⟨(R u79 Z748 79),Z5497,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2147,Z6728,Z2147,Z2147⟩,⟨(R u127 Z3165 127),(R Z7846 u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4492⟩,⟨⟨(R u24 Z1080 24),Z5853,(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2342,(R (R Z6990 u94 94) u118 118),Z2342,Z2342⟩,Z3375,Z4788⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5172,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1617 24),Z6234,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2634 113),Z7389,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3756⟩,⟨⟨(R u76 Z600 76),(R Z5295 u84 84),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6548,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u122 (R u90 Z2998 90) 122),(R Z7709 u94 94),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩,Z4164⟩,⟨⟨(R u79 Z786 79),Z5655,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2193,(R Z6825 u92 92),Z2193,Z2193⟩,(R u63 Z3244 63),Z4636⟩,⟨⟨(R Z1180 u88 88),(R Z5959 u74 74),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2369 u38 38),(R Z7029 u118 118),(R Z2369 u38 38),(R Z2369 u38 38)⟩,Z3467,Z4836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4894,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1201 24),(R Z6032 u74 74),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7118 u74 74) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3618⟩,⟨⟨Z294,(R Z5197 u84 84),Z294,Z294⟩,⟨(R (R Z1762 u100 100) u114 114),Z6310,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u113 Z2738 113),(R (R Z7634 u92 92) u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3829⟩,⟨⟨(R u79 Z660 79),Z5361,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u104 (R u102 Z2072 102) 104),(R Z6596 u118 118),(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z3063 127),Z7759,(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4272⟩,⟨⟨(R (R Z964 u81 81) u84 84),Z5740,(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u36 Z2247 36),Z6869,(R u36 Z2247 36),(R u36 Z2247 36)⟩,(R u63 Z3267 63),Z4716⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z5071 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1447,(R Z6095 u118 118),Z1447,Z1447⟩,⟨(R u49 Z2509 49),(R Z7146 u74 74),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3663⟩,⟨⟨(R u104 Z392 104),(R Z5220 u84 84),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u36 Z1826 36),(R Z6454 u92 92),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u63 Z2826 63),(R Z7662 u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3877⟩,⟨⟨(R u15 Z727 15),Z5451,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2130,Z6676,Z2130,Z2130⟩,⟨Z3124,(R Z7792 u118 118),Z3124,Z3124⟩,Z4424⟩,⟨⟨Z1052,Z5828,Z1052,Z1052⟩,⟨(R u76 Z2284 76),(R Z6973 u92 92),(R u76 Z2284 76),(R u76 Z2284 76)⟩,(R u127 Z3299 127),(R Z4772 u84 84)⟩⟩,⟨⟨⟨(R u36 Z160 36),Z5137,(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1516,(R Z6140 u74 74),Z1516,Z1516⟩,⟨(R (R Z2567 u18 18) u58 58),(R Z7333 u92 92),(R (R Z2567 u18 18) u58 58),(R (R Z2567 u18 18) u58 58)⟩,Z3718⟩,⟨⟨Z512,(R Z5262 u84 84),Z512,Z512⟩,⟨(R Z1896 u38 38),(R Z6515 u94 94),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u104 Z2891 104),(R Z7693 u94 94),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z4028⟩,⟨⟨(R u79 Z752 79),Z5506,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2164,(R Z6743 u74 74),Z2164,Z2164⟩,Z3186,Z4508⟩,⟨⟨(R u24 Z1091 24),Z5858,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2347,Z6998,Z2347,Z2347⟩,Z3395,Z4796⟩⟩,⟨⟨⟨(R Z270 u38 38),Z5177,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R (R Z1653 u88 88) u92 92) u94 94),(R Z6250 u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94),(R (R (R Z1653 u88 88) u92 92) u94 94)⟩,⟨Z2647,(R Z7426 u92 92),Z2647,Z2647⟩,Z3761⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R Z5300 u84 84),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨Z1977,Z6556,Z1977,Z1977⟩,⟨(R u122 (R u90 Z3007 90) 122),(R Z7723 u94 94),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩,Z4184⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z5661,(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2210,(R Z6830 u94 94),Z2210,Z2210⟩,(R u127 Z3250 127),Z4651⟩,⟨⟨(R u24 Z1185 24),Z5968,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u102 Z2376 102),(R Z7062 u74 74),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3517,Z4852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4857,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1190 24),Z5995,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u102 Z2383 102),(R (R (R Z7095 u74 74) u89 89) u92 92),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3555⟩,⟨⟨Z281,Z5185,Z281,Z281⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6263,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u36 Z2667 36),(R (R Z7442 u94 94) u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3774⟩,⟨⟨(R u15 Z621 15),(R Z5307 u84 84),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z2002 u40 40),(R Z6563 u118 118),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z3024 63),(R (R Z7730 u94 94) u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4208 u84 84)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5707,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2219,Z6839,Z2219,Z2219⟩,(R u127 Z3255 127),Z4668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5057 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1343,Z6064,Z1343,Z1343⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7124 u74 74) u94 94),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3637⟩,⟨⟨(R u79 Z334 79),(R Z5204 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1791,Z6338,Z1791,Z1791⟩,⟨(R Z2750 u118 118),(R Z7643 u92 92),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3859⟩,⟨⟨Z690,Z5370,Z690,Z690⟩,⟨Z2089,Z6616,Z2089,Z2089⟩,⟨(R Z3095 u58 58),(R Z7766 u118 118),(R Z3095 u58 58),(R Z3095 u58 58)⟩,Z4312⟩,⟨⟨(R u24 Z975 24),Z5747,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R u36 Z2256 36),(R Z6885 u74 74),(R u36 Z2256 36),(R u36 Z2256 36)⟩,(R u63 Z3272 63),Z4752⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5090,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1494 u89 89) u94 94),(R (R Z6120 u74 74) u89 89),(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,⟨(R u49 Z2524 49),(R Z7160 u74 74),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3680⟩,⟨⟨(R u1 Z415 1),(R Z5243 u84 84),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u36 Z1834 36),(R Z6462 u92 92),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u127 Z2846 127),(R Z7674 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3882⟩,⟨⟨(R u15 Z741 15),Z5460,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2136,(R Z6695 u118 118),Z2136,Z2136⟩,⟨(R u127 Z3151 127),Z7808,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4456⟩,⟨⟨(R Z1070 u81 81),Z5841,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨Z2312,(R Z6979 u92 92),Z2312,Z2312⟩,Z3320,(R Z4779 u84 84)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5144,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6155 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R Z7348 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3733⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5267 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1923,(R Z6524 u94 94),Z1923,Z1923⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7700 u94 94),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩,Z4048⟩,⟨⟨(R u15 Z760 15),Z5605,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u122 Z2174 122),Z6776,(R u122 Z2174 122),(R u122 Z2174 122)⟩,(R u122 Z3215 122),Z4540⟩,⟨⟨Z1129,Z5864,Z1129,Z1129⟩,⟨Z2354,(R Z7007 u118 118),Z2354,Z2354⟩,Z3420,Z4807⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4878,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1194 24),Z6011,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨(R u102 Z2389 102),(R (R Z7109 u74 74) u92 92),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3575⟩,⟨⟨Z287,Z5189,Z287,Z287⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6279,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2695 u84 84) u114 114),(R (R Z7573 u89 89) u92 92),(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,Z3811⟩,⟨⟨(R u79 Z646 79),(R Z5311 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z2058 102) 104),Z6584,(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R u127 Z3049 127),(R Z7739 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4232 u84 84)⟩,⟨⟨Z922,Z5729,Z922,Z922⟩,⟨Z2238,(R Z6846 u118 118),Z2238,Z2238⟩,(R u127 Z3259 127),Z4684⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5062 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1389 u89 89) u92 92),Z6083,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2477,(R Z7132 u74 74),Z2477,Z2477⟩,Z3644⟩,⟨⟨(R u79 Z346 79),(R Z5209 u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1813 u100 100),(R Z6410 u89 89),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2776 u38 38),(R Z7649 u92 92),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3863⟩,⟨⟨Z706,Z5405,Z706,Z706⟩,⟨Z2107,Z6656,Z2107,Z2107⟩,⟨(R u122 Z3100 122),Z7782,(R u122 Z3100 122),(R u122 Z3100 122)⟩,Z4344⟩,⟨⟨(R u24 Z987 24),Z5751,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2271,Z6927,Z2271,Z2271⟩,(R u127 Z3292 127),Z4761⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5099,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1502,(R (R Z6128 u74 74) u94 94),Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R (R Z7165 u74 74) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3686⟩,⟨⟨(R (R Z455 u74 74) u89 89),(R Z5247 u84 84),(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z6495 u94 94),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R u127 Z2852 127),(R Z7679 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3930⟩,⟨⟨(R u79 Z745 79),Z5490,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2141,(R Z6720 u94 94),Z2141,Z2141⟩,⟨(R u127 Z3162 127),(R Z7838 u118 118),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4472⟩,⟨⟨Z1076,Z5847,Z1076,Z1076⟩,⟨Z2328,(R Z6987 u94 94),Z2328,Z2328⟩,Z3327,(R Z4783 u84 84)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5167,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6160 u74 74),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2624 113),Z7359,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3745⟩,⟨⟨(R u79 Z555 79),(R Z5290 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u102 Z1955 102),Z6539,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u122 Z2992 122),(R Z7706 u94 94),(R u122 Z2992 122),(R u122 Z2992 122)⟩,Z4144⟩,⟨⟨(R u15 Z767 15),Z5641,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2189,(R Z6820 u92 92),Z2189,Z2189⟩,(R u63 Z3235 63),Z4624⟩,⟨⟨(R Z1176 u88 88),Z5871,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2361,(R Z7025 u118 118),Z2361,Z2361⟩,Z3462,Z4812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4890,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1198 24),Z6019,(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2397,(R (R Z7114 u74 74) u92 92),Z2397,Z2397⟩,Z3613⟩,⟨⟨(R u102 Z291 102),(R Z5193 u84 84),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u36 Z1726 36),(R Z6288 u118 118),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u49 Z2706 49),(R Z7593 u89 89),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3817⟩,⟨⟨(R u79 Z657 79),Z5341,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2066 104),Z6591,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z3057 127),Z7755,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4248 u84 84)⟩,⟨⟨Z961,Z5735,Z961,Z961⟩,⟨Z2243,(R Z6854 u118 118),Z2243,Z2243⟩,Z3264,Z4700⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5068 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1401,Z6090,Z1401,Z1401⟩,⟨(R u104 Z2497 104),(R Z7137 u74 74),(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3654⟩,⟨⟨(R u24 Z365 24),(R Z5216 u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u36 Z1820 36),(R Z6440 u89 89),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2806,(R Z7656 u92 92),Z2806,Z2806⟩,Z3873⟩,⟨⟨(R Z721 u94 94),Z5417,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2113,Z6664,Z2113,Z2113⟩,⟨(R u122 Z3111 122),Z7788,(R u122 Z3111 122),(R u122 Z3111 122)⟩,Z4360⟩,⟨⟨Z1046,Z5820,Z1046,Z1046⟩,⟨(R u76 Z2278 76),(R Z6944 u118 118),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u127 Z3296 127),(R Z4768 u84 84)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5134,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1510,(R Z6135 u74 74),Z1510,Z1510⟩,⟨(R u49 Z2542 49),(R Z7328 u89 89),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3703⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5257 u84 84),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R Z1892 u38 38),(R Z6502 u94 94),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u24 Z2866 24),(R (R Z7685 u92 92) u118 118),(R u24 Z2866 24),(R u24 Z2866 24)⟩,Z4008⟩,⟨⟨(R u79 Z749 79),Z5499,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2149,(R Z6729 u118 118),Z2149,Z2149⟩,(R u127 Z3166 127),Z4496⟩,⟨⟨Z1085,Z5855,Z1085,Z1085⟩,⟨Z2343,Z6992,Z2343,Z2343⟩,Z3376,Z4792⟩⟩,⟨⟨⟨Z247,Z5173,Z247,Z247⟩,⟨(R u24 Z1623 24),(R Z6242 u89 89),(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨(R u113 Z2635 113),(R Z7390 u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3758⟩,⟨⟨(R u76 Z609 76),(R Z5296 u84 84),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6551,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u122 (R u90 Z3001 90) 122),(R Z7718 u94 94),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩,Z4168⟩,⟨⟨(R u79 Z787 79),Z5657,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2198,(R Z6826 u92 92),Z2198,Z2198⟩,(R u63 Z3247 63),Z4640⟩,⟨⟨Z1181,(R Z5960 u74 74),Z1181,Z1181⟩,⟨(R Z2370 u38 38),(R Z7034 u118 118),(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3498,Z4838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4898,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1202 24),Z6038,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7119 u74 74) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3619⟩,⟨⟨(R u15 Z308 15),(R Z5200 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1765,Z6311,Z1765,Z1765⟩,⟨(R u113 Z2739 113),(R (R Z7635 u92 92) u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3830⟩,⟨⟨Z669,Z5365,Z669,Z669⟩,⟨(R u104 Z2076 104),Z6607,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3071,Z7760,Z3071,Z3071⟩,Z4288⟩,⟨⟨(R (R Z965 u81 81) u84 84),Z5741,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2248,Z6875,Z2248,Z2248⟩,(R u63 Z3268 63),Z4720⟩⟩,⟨⟨⟨Z88,(R Z5072 u84 84),Z88,Z88⟩,⟨Z1452,(R Z6106 u74 74),Z1452,Z1452⟩,⟨(R u49 Z2510 49),(R Z7147 u74 74),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3665⟩,⟨⟨(R u104 Z397 104),(R Z5221 u84 84),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u36 Z1827 36),(R Z6455 u92 92),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u127 Z2834 127),(R Z7663 u92 92),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3878⟩,⟨⟨(R u15 Z728 15),Z5453,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2131,Z6680,Z2131,Z2131⟩,⟨(R u63 Z3127 63),(R Z7794 u118 118),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4428⟩,⟨⟨Z1053,Z5829,Z1053,Z1053⟩,⟨(R u76 Z2287 76),(R Z6974 u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u127 Z3300 127),(R Z4773 u84 84)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5140,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1520,(R Z6147 u74 74),Z1520,Z1520⟩,⟨Z2594,(R Z7334 u92 92),Z2594,Z2594⟩,Z3719⟩,⟨⟨(R u15 Z524 15),(R Z5263 u84 84),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1899 102),(R Z6519 u94 94),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u104 Z2902 104),(R Z7694 u94 94),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z4032⟩,⟨⟨(R u79 Z753 79),Z5507,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u122 Z2165 122),(R Z6745 u74 74),(R u122 Z2165 122),(R u122 Z2165 122)⟩,Z3197,Z4524⟩,⟨⟨(R u24 Z1092 24),Z5859,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2348,(R Z6999 u118 118),Z2348,Z2348⟩,Z3412,Z4797⟩⟩,⟨⟨⟨(R Z271 u38 38),Z5178,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6255,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R u36 Z2661 36),(R Z7429 u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3762⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R Z5301 u84 84),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨Z1989,Z6558,Z1989,Z1989⟩,⟨(R u122 (R u90 Z3010 90) 122),(R Z7724 u94 94),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩,Z4188⟩,⟨⟨(R u79 Z792 79),Z5689,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2212,(R Z6834 u94 94),Z2212,Z2212⟩,(R u127 Z3251 127),Z4652⟩,⟨⟨(R u24 Z1186 24),Z5990,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2377,(R Z7063 u74 74),Z2377,Z2377⟩,Z3521,Z4853⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4858,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1191 24),Z5996,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u102 Z2385 102),(R (R (R Z7096 u74 74) u89 89) u94 94),(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3557⟩,⟨⟨(R u102 Z282 102),Z5186,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6271,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2669,Z7448,Z2669,Z2669⟩,Z3778⟩,⟨⟨(R u15 Z622 15),(R Z5308 u84 84),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2004 104),(R Z6564 u118 118),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z3025 63),Z7736,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4212 u84 84)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5725,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z2224,Z6843,Z2224,Z2224⟩,(R u127 Z3256 127),Z4672⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5058 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1364,Z6067,Z1364,Z1364⟩,⟨Z2454,(R (R Z7125 u74 74) u94 94),Z2454,Z2454⟩,Z3639⟩,⟨⟨(R u79 Z340 79),(R Z5205 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1808,Z6340,Z1808,Z1808⟩,⟨Z2768,(R Z7646 u92 92),Z2768,Z2768⟩,Z3860⟩,⟨⟨Z691,Z5371,Z691,Z691⟩,⟨Z2090,Z6619,Z2090,Z2090⟩,⟨Z3096,Z7771,Z3096,Z3096⟩,Z4320⟩,⟨⟨(R u24 Z976 24),Z5748,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R u36 Z2259 36),(R (R Z6889 u74 74) u92 92),(R u36 Z2259 36),(R u36 Z2259 36)⟩,(R u63 Z3273 63),Z4753⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5091,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1495 u89 89) u94 94),(R (R Z6122 u74 74) u92 92),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨(R u113 Z2530 113),(R (R Z7161 u74 74) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3682⟩,⟨⟨(R u1 Z426 1),(R Z5244 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u36 Z1838 36),(R (R Z6486 u92 92) u118 118),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u127 Z2847 127),(R Z7675 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3883⟩,⟨⟨(R u79 Z742 79),Z5461,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2137,(R Z6696 u118 118),Z2137,Z2137⟩,⟨(R u127 Z3152 127),(R Z7810 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4460⟩,⟨⟨(R Z1072 u81 81),Z5843,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z2318,(R (R Z6980 u92 92) u118 118),Z2318,Z2318⟩,Z3324,(R Z4780 u84 84)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5145,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6156 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2621 113),(R Z7349 u94 94),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3735⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5287 u84 84),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R (R Z6526 u94 94) u118 118),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7701 u94 94),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩,(R Z4124 u84 84)⟩,⟨⟨(R u15 Z761 15),Z5606,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u122 Z2176 122),(R Z6781 u92 92),(R u122 Z2176 122),(R u122 Z2176 122)⟩,(R (R Z3227 u94 94) u118 118),Z4544⟩,⟨⟨(R u24 Z1130 24),Z5865,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2355,Z7010,Z2355,Z2355⟩,Z3452,Z4809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1195 24),Z6015,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u102 Z2391 102),(R (R Z7110 u74 74) u92 92),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3589⟩,⟨⟨(R u102 Z288 102),Z5190,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6280,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R Z7575 u89 89) u92 92),(R (R (R Z2696 u84 84) u100 100) u114 114),(R (R (R Z2696 u84 84) u100 100) u114 114)⟩,Z3813⟩,⟨⟨(R u79 Z647 79),(R Z5312 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6587,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3050 127),Z7744,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4236 u84 84)⟩,⟨⟨Z940,Z5730,Z940,Z940⟩,⟨Z2240,Z6851,Z2240,Z2240⟩,(R u127 Z3260 127),Z4688⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5065 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1390 u89 89) u92 92),Z6084,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,⟨(R Z2478 u40 40),(R Z7133 u74 74),(R Z2478 u40 40),(R Z2478 u40 40)⟩,Z3645⟩,⟨⟨Z349,(R Z5210 u84 84),Z349,Z349⟩,⟨(R Z1814 u100 100),(R Z6412 u89 89),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2777 u38 38),(R (R Z7650 u92 92) u118 118),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3864⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z5412,(R (R Z718 u74 74) u94 94),(R (R Z718 u74 74) u94 94)⟩,⟨Z2108,Z6659,Z2108,Z2108⟩,⟨Z3105,Z7783,Z3105,Z3105⟩,Z4348⟩,⟨⟨(R u24 Z988 24),Z5752,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨(R u76 Z2272 76),Z6928,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u127 Z3293 127),Z4764⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5101,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1503,(R Z6130 u74 74),Z1503,Z1503⟩,⟨(R u113 Z2535 113),(R Z7167 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3697⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z5254 u84 84),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1871,(R Z6496 u94 94),Z1871,Z1871⟩,⟨Z2855,(R (R Z7680 u92 92) u118 118),Z2855,Z2855⟩,(R Z3984 u84 84)⟩,⟨⟨(R u79 Z746 79),Z5491,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2143,Z6721,Z2143,Z2143⟩,⟨(R u127 Z3163 127),Z7843,(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4484⟩,⟨⟨(R u24 Z1078 24),Z5848,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2339,(R Z6988 u94 94),Z2339,Z2339⟩,Z3355,Z4784⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5168,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6163 u74 74) u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2632 113),Z7367,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3746⟩,⟨⟨(R u79 Z556 79),(R Z5291 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1957 102),Z6540,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u122 Z2994 122),(R Z7707 u94 94),(R u122 Z2994 122),(R u122 Z2994 122)⟩,Z4148⟩,⟨⟨(R u15 Z768 15),Z5648,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2191,(R Z6821 u92 92),Z2191,Z2191⟩,(R u63 Z3239 63),Z4628⟩,⟨⟨(R Z1177 u88 88),Z5872,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2364,Z7027,Z2364,Z2364⟩,Z3463,Z4827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4891,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1199 24),(R Z6023 u118 118),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7115 u74 74) u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3615⟩,⟨⟨(R u102 Z292 102),(R Z5195 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1737 u38 38),(R Z6298 u89 89),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2707 49),(R Z7608 u89 89),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3823⟩,⟨⟨(R u79 Z658 79),Z5349,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6592,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u127 Z3061 127),Z7756,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4252 u84 84)⟩,⟨⟨Z962,Z5736,Z962,Z962⟩,⟨(R u36 Z2244 36),Z6858,(R u36 Z2244 36),(R u36 Z2244 36)⟩,(R u63 Z3265 63),Z4704⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z5069 u84 84),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1403,Z6091,Z1403,Z1403⟩,⟨(R u104 Z2498 104),(R Z7140 u74 74),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3656⟩,⟨⟨(R Z375 u40 40),(R Z5218 u84 84),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨(R u36 Z1821 36),(R (R Z6444 u89 89) u118 118),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u63 Z2814 63),(R Z7657 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3874⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z5432,(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z2121,(R Z6667 u118 118),Z2121,Z2121⟩,⟨Z3114,(R Z7789 u118 118),Z3114,Z3114⟩,Z4364⟩,⟨⟨Z1048,Z5824,Z1048,Z1048⟩,⟨Z2280,(R Z6966 u89 89),Z2280,Z2280⟩,(R u127 Z3297 127),(R Z4769 u84 84)⟩⟩,⟨⟨⟨Z139,Z5135,Z139,Z139⟩,⟨Z1514,(R Z6136 u74 74),Z1514,Z1514⟩,⟨(R u49 Z2544 49),(R Z7329 u89 89),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3706⟩,⟨⟨(R Z484 u26 26),(R Z5260 u84 84),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R Z1893 u38 38),(R Z6503 u94 94),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u24 Z2872 24),(R Z7688 u94 94),(R u24 Z2872 24),(R u24 Z2872 24)⟩,Z4020⟩,⟨⟨(R u79 Z750 79),Z5503,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2151,(R (R Z6736 u74 74) u92 92),Z2151,Z2151⟩,Z3175,Z4500⟩,⟨⟨Z1086,Z5856,Z1086,Z1086⟩,⟨Z2344,Z6995,Z2344,Z2344⟩,Z3378,Z4793⟩⟩,⟨⟨⟨Z258,Z5174,Z258,Z258⟩,⟨(R u24 Z1624 24),(R Z6246 u92 92),(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R u113 Z2636 113),Z7392,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3759⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R Z5297 u84 84),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6552,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u122 Z3003 122),(R Z7719 u94 94),(R u122 Z3003 122),(R u122 Z3003 122)⟩,Z4176⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z5659,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2203,(R (R Z6827 u92 92) u118 118),Z2203,Z2203⟩,(R u127 Z3248 127),Z4644⟩,⟨⟨(R u24 Z1183 24),Z5966,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R Z2372 u38 38),(R (R Z7056 u74 74) u92 92),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3500,Z4848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4899,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1204 24),(R Z6054 u92 92),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z7120 u74 74) u94 94),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3620⟩,⟨⟨(R u15 Z309 15),(R Z5201 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u36 Z1770 36),Z6312,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2743 113),(R (R Z7638 u92 92) u94 94),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3831⟩,⟨⟨Z671,Z5366,Z671,Z671⟩,⟨(R u104 (R Z2081 u100 100) 104),Z6611,(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨Z3091,(R Z7761 u118 118),Z3091,Z3091⟩,Z4300⟩,⟨⟨(R (R Z966 u81 81) u84 84),Z5742,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u36 Z2250 36),(R Z6876 u118 118),(R u36 Z2250 36),(R u36 Z2250 36)⟩,(R u63 Z3269 63),Z4724⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5077,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1470,(R Z6107 u74 74),Z1470,Z1470⟩,⟨(R u49 Z2511 49),(R Z7148 u74 74),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3666⟩,⟨⟨(R Z400 u88 88),(R Z5235 u84 84),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u36 Z1828 36),(R Z6456 u92 92),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u127 Z2837 127),(R Z7664 u92 92),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3879⟩,⟨⟨(R u15 Z731 15),Z5456,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2133,(R Z6683 u118 118),Z2133,Z2133⟩,⟨(R u63 Z3128 63),Z7803,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4440⟩,⟨⟨Z1057,Z5838,Z1057,Z1057⟩,⟨(R Z2289 u100 100),(R Z6976 u92 92),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3316,(R Z4776 u84 84)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z5141,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1526 u26 26),(R Z6148 u74 74),(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R u49 Z2595 49),(R Z7335 u92 92),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3721⟩,⟨⟨(R u15 Z531 15),(R Z5264 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1905 102),(R Z6520 u94 94),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7695 u94 94) u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z4036⟩,⟨⟨(R u79 Z755 79),Z5587,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2167,(R Z6767 u92 92),Z2167,Z2167⟩,(R Z3200 u58 58),Z4528⟩,⟨⟨Z1096,Z5860,Z1096,Z1096⟩,⟨Z2349,Z7001,Z2349,Z2349⟩,Z3415,Z4798⟩⟩,⟨⟨⟨(R Z272 u38 38),Z5179,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1656 u88 88) u94 94),Z6256,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u36 Z2664 36),(R Z7431 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3763⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z5302 u84 84),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨Z1990,Z6559,Z1990,Z1990⟩,⟨(R u122 (R Z3012 u114 114) 122),(R (R Z7725 u94 94) u118 118),(R u122 (R Z3012 u114 114) 122),(R u122 (R Z3012 u114 114) 122)⟩,(R Z4192 u84 84)⟩,⟨⟨(R u79 Z794 79),Z5701,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2214,(R Z6835 u94 94),Z2214,Z2214⟩,(R u127 Z3252 127),Z4656⟩,⟨⟨(R u24 Z1187 24),Z5991,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u102 Z2379 102),(R Z7064 u74 74),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3522,Z4854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21305 ok21305)
