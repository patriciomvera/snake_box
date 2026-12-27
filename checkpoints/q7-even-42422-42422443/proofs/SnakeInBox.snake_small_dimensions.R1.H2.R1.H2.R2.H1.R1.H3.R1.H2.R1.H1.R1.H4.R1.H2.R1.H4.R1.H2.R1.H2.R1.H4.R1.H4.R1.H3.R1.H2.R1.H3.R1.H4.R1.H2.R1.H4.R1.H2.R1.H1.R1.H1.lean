import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s33485 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309881) (lf 8560181070686570725444) (lf 57349)) (node (lf 1319063) (lf 10469670940) (lf 1319063) (lf 1319063)) (node (lf 15638012101) (lf 122608700391460) (lf 15638012101) (lf 15638012101)) (node (lf 13429788193594314408036) (lf 9002758782482003574796) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9740205143287027277828) (lf 3342697) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 8633913991695749628042) (lf 117660227125306) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 63228026183699) (lf 108858027065400) (lf 63228026183699) (lf 63228026183699)) (node (lf 16712114419) (lf 8117333085738890510356) (lf 16712114419) (lf 16712114419))) (node (node (lf 1187983) (lf 927847087293972544) (lf 1187983) (lf 1187983)) (node (lf 135801968320663) (lf 136353804124246) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 1044957722653294666) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852565098911132447113276) (lf 134148203675684) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 720660063086346376) (lf 9297861658262689251352) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564847) (lf 1004411577950584844) (lf 1564847) (lf 1564847)) (node (lf 6778560549) (lf 7231925392399170682888) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 7305757423382114566186) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1204363) (lf 3195205) (lf 9003074066341757288518) (lf 1204363)) (node (lf 2214830097) (lf 900815588623450158) (lf 2214830097) (lf 2214830097)) (node (lf 14698504331) (lf 129749620351012) (lf 14698504331) (lf 14698504331)) (node (lf 16040943791) (lf 891789696731381772) (lf 16040943791) (lf 16040943791))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852390) (lf 1116998268757901376) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995625029) (lf 882808887433527356) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781975) (lf 7748515297854340235284) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013707411) (lf 1335380) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1004384089891045384) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 1062970471157170268) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 1062958370958917668) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627475) (lf 864774696976515096) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1098955282677751820) (lf 1630403) (lf 1630403)) (node (lf 15638257863) (lf 8117450172732132589576) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 8707908131370195288106) (lf 3408145) (lf 3408145)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 417827) (lf 7600923349557583544374) (lf 417827) (lf 417827)) (node (lf 1941725) (lf 909818390569893926) (lf 1941725) (lf 1941725)) (node (lf 1974511) (lf 8560172032700990390284) (lf 1974511) (lf 1974511))) (node (node (lf 86321394720907) (lf 89620667195420) (lf 86321394720907) (lf 86321394720907)) (node (lf 1974417) (lf 1135017065582329928) (lf 1974417) (lf 1974417)) (node (lf 1761367) (lf 945863686705791044) (lf 1761367) (lf 1761367)) (node (lf 140754200477940) (lf 91263223513124) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10182981046451145187332) (lf 7084234350616960499728) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 9224227824150619963546) (lf 1004411577682149384) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 7231754255613330292744) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 8707664934791293583398) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736230924) (lf 1134990677303263256) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 98530627489893313900199942) (lf 891794096455729172) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757368004680) (lf 6272559594774731063308) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473695) (lf 1044938474622779448) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355786375) (lf 3178845) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 119858981978166) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165199) (lf 990896932791222314) (lf 13893165199) (lf 13893165199)) (node (lf 16443662515) (lf 765693303332306964) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (node (lf 16443220117) (lf 138552290541646) (lf 16443220117) (lf 16443220117)) (node (lf 8120885321) (lf 1004413780866187334) (lf 8120885321) (lf 8120885321)) (node (lf 16846315707) (lf 1044928579017981988) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159251) (lf 109960827043856) (lf 12282159251) (lf 12282159251)) (node (lf 12685107357) (lf 105012755988492) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 882780298319003656) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 9003074048749571244070) (lf 8658034801) (lf 8658034801))) (node (node (lf 121508719730829) (lf 7379535384781250838556) (lf 121508719730829) (lf 121508719730829)) (node (lf 4899528773) (lf 1098983322371915796) (lf 4899528773) (lf 4899528773)) (node (lf 7449960491) (lf 891789696731217932) (lf 7449960491) (lf 7449960491)) (node (lf 3309867) (lf 1044956066809086008) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 548869) (lf 3473723) (lf 8117513256112264724548) (lf 548869)) (node (lf 1269911) (lf 117658213859356) (lf 1269911) (lf 1269911)) (node (lf 1044945627757707400) (lf 111063492804644) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980517101) (lf 7305676342096147333132) (lf 16980517101) (lf 16980517101))) (node (node (lf 10268778629) (lf 3285391) (lf 10268778629) (lf 10268778629)) (node (lf 4093992973) (lf 136351925076026) (lf 4093992973) (lf 4093992973)) (node (lf 102158438020455122562727954) (lf 115455096930360) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712114405) (lf 846758097833099284) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805715085) (lf 1135012670153392192) (lf 10805715085) (lf 10805715085)) (node (lf 1107989974220062870) (lf 138553095848026) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 121510733439179) (lf 1098989367538212938) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067245757) (lf 990895278289027108) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 87971199090824) (lf 7600878297068635340824) (lf 87971199090824) (lf 87971199090824)) (node (lf 96718788228421268288241696) (lf 945832893937762316) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443613413) (lf 891787497708126216) (lf 16443613413) (lf 16443613413)) (node (lf 3514795) (lf 8560136020396645777450) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3342661) (lf 9003002015344788996178) (lf 1089541)) (node (lf 4362346513) (lf 1116988373153251374) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 134153237332004) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855513644349823500462) (lf 1044912086343680012) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 11745452175) (lf 119859653066816) (lf 11745452175) (lf 11745452175)) (node (lf 46734814781461) (lf 1004413780195098684) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 9002893894868871446548) (lf 2039929) (lf 2039929))) (node (node (lf 12013756563) (lf 14362894422) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 1004393985495842824) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567303803656110108) (lf 1099000919389798492) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 9445872510601273245884) (lf 1062964968028782628) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 14698373275) (lf 9150449835259330035736) (lf 14698373275) (lf 14698373275)) (node (lf 11953940565910847266882) (lf 1004393986301149204) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16577781959) (lf 8560181037701221892104) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 8707709977384637136946) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 13221666949) (lf 13221666949)) (node (lf 1315106069256880132) (lf 9150449851752004452406) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14832672909) (lf 1004423674323501094) (lf 14832672909) (lf 14832672909)) (node (lf 1974509) (lf 8707754992490189996044) (lf 1974509) (lf 1974509))) (node (node (lf 10537279629) (lf 864780748316999696) (lf 10537279629) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 131954818023496) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 135804116164807) (lf 990899676537126980) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 945847186716147748) (lf 2056315) (lf 2056315))) (node (node (lf 86321931657349) (lf 702640712344371216) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738222026781) (lf 945830694914506760) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 8707493781512778776584) (lf 942181) (lf 942181)) (node (lf 2056415) (lf 7305757421183091310630) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 119856968712216) (lf 103914386186381) (lf 103914386186381)) (node (lf 118211393167559) (lf 945860935041040404) (lf 118211393167559) (lf 118211393167559)) (node (lf 16712016103) (lf 7231790286609372577804) (lf 16712016103) (lf 16712016103)) (node (lf 3195173) (lf 945863679390810168) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 1908873) (lf 9150666024534118629430) (lf 1908873) (lf 1908873)) (node (lf 1974479) (lf 1098971775352168490) (lf 1974479) (lf 1974479)) (node (lf 16846315699) (lf 945837291111481364) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 837769597188259894) (lf 13892706439) (lf 13892706439)) (node (lf 134153036513428) (lf 14630469716) (lf 134153036513428) (lf 134153036513428)) (node (lf 5704851481) (lf 990900776048754758) (lf 5704851481) (lf 5704851481)) (node (lf 9298289549712696230074) (lf 882803388063301668) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429905047) (lf 1116971880478834704) (lf 14429905047) (lf 14429905047)) (node (lf 16980123837) (lf 1004393985764278284) (lf 16980123837) (lf 16980123837)) (node (lf 1990819) (lf 1062924286098178056) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 8560090984400371990570) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117414157133615939724) (lf 7379562406379015110684) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 4899528713) (lf 105014769303588) (lf 4899528713) (lf 4899528713)) (node (lf 16846266603) (lf 1044912086343516172) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 1099008059235991608) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 8560280149878373056580) (lf 77978150488493595035746308)) (node (lf 1237135) (lf 138548935098396) (lf 1237135) (lf 1237135)) (node (lf 12175256455500754599946) (lf 115455096930340) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584211051) (lf 9002776796880513089548) (lf 7584211051) (lf 7584211051))) (node (node (lf 13490135177) (lf 3457393) (lf 13490135177) (lf 13490135177)) (node (lf 7315365925) (lf 9150485886046581620800) (lf 7315365925) (lf 7315365925)) (node (lf 981902380672499858) (lf 127550328922168) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 1044916484390191124) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 13423108168) (lf 1204243) (lf 1204243)) (node (lf 66524279136281) (lf 9298276037806919712880) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003407855771) (lf 1004423677276291154) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719037) (lf 891820483057057828) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3959660571) (lf 9297978751853001097240) (lf 3959660571) (lf 3959660571)) (node (lf 17248559293) (lf 1004423672578670604) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 7305757404690416893960) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 8560172049193664806954) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 8707908158857985982556) (lf 4630585349)) (node (lf 10805780625) (lf 138550143057966) (lf 10805780625) (lf 10805780625)) (node (lf 1663117) (lf 1004396186532397094) (lf 1663117) (lf 1663117)) (node (lf 13577380161132323242088) (lf 7305757406889440149516) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624500363) (lf 3416479) (lf 13624500363) (lf 13624500363)) (node (lf 96218744414351) (lf 9150666030031676768320) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241820693) (lf 1044957721713770556) (lf 6241820693) (lf 6241820693)) (node (lf 8121131065) (lf 8707809040083765051412) (lf 8121131065) (lf 8121131065))) (node (node (lf 1220629) (lf 16107462768) (lf 1220629) (lf 1220629)) (node (lf 103916399583387) (lf 74773166489608) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 1099005865245966440) (lf 139103053766813) (lf 139103053766813)) (node (lf 1007727) (lf 1098999263142838308) (lf 1007727) (lf 1007727))) (node (node (lf 51129237020685) (lf 8855337958876459368472) (lf 51129237020685) (lf 51129237020685)) (node (lf 11953940565910645915652) (lf 81370236256276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 9002956938666584981512) (lf 1908841) (lf 1908841)) (node (lf 3326229) (lf 9002893911361545863218) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617319431) (lf 3211609) (lf 2617319431) (lf 2617319431)) (node (lf 10847144912193109418018) (lf 9298059833138968330294) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1695823) (lf 1099000915765919782) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 8707809035685718540300) (lf 1990771) (lf 1990771))) (node (node (lf 1140973579) (lf 1134996725959720976) (lf 1140973579) (lf 1140973579)) (node (lf 16308953267) (lf 981897974504915022) (lf 16308953267) (lf 16308953267)) (node (lf 1108007568553951430) (lf 1044957722250641476) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 801734195516096548) (lf 8389615675) (lf 8389615675))) (node (node (lf 702645114753925252) (lf 819734302656217104) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723570860061) (lf 1044909887320743944) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 666607515399782408) (lf 942187) (lf 942187)) (node (lf 2023615) (lf 8707745999584586399782) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638229) (lf 9150666008041444212760) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 990873288258060308) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638241481) (lf 8707529812508821061644) (lf 15638241481) (lf 15638241481)) (node (lf 3326245) (lf 1098986069003108408) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271621) (lf 3260771) (lf 13745036271621) (lf 13745036271621)) (node (lf 90068884532267569981440010) (lf 8855301948771138011194) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16174932113) (lf 1004411580500721714) (lf 16174932113) (lf 16174932113)) (node (lf 68727597867093) (lf 1098959680723779604) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 18143082815497) (lf 864793393975787578) (lf 18143082815497) (lf 18143082815497)) (node (lf 31339772796951) (lf 16107044948) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549285556453179416) (lf 1044957722384859206) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 68727329366109) (lf 103358120001572) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 131951059927056) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 105012756152332) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 9002758780282980319240) (lf 7852597349) (lf 7852597349)) (node (lf 17248952513) (lf 891806189405798442) (lf 17248952513) (lf 17248952513))) (node (node (lf 270351) (lf 9150449837458353291292) (lf 270351) (lf 270351)) (node (lf 57729259970569) (lf 12818251812) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 6567788564747913576460) (lf 16040943787) (lf 16040943787)) (node (lf 3522863) (lf 9002893916859104002108) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 9003056050843736145988) (lf 1335429)) (node (lf 1826959) (lf 102266258800686) (lf 1826959) (lf 1826959)) (node (lf 14698537163) (lf 122610311200804) (lf 14698537163) (lf 14698537163)) (node (lf 7449731119) (lf 8560090967907697573900) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885804043) (lf 3178869) (lf 2885804043) (lf 2885804043)) (node (lf 1351139265865924620) (lf 9150512907644345892928) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 6241820755) (lf 129757338239032) (lf 6241820755) (lf 6241820755)) (node (lf 16712130775) (lf 7305757411287486660628) (lf 16712130775) (lf 16712130775))) (node (node (lf 3422773267) (lf 13825761358) (lf 3422773267) (lf 3422773267)) (node (lf 1405189058262908952) (lf 860264503768612872) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 9224371956933029609626) (lf 1062972121699680338) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 1044942872669356068) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10537361555) (lf 102264782405656) (lf 10537361555) (lf 10537361555)) (node (lf 581699) (lf 1044957718492545036) (lf 581699) (lf 581699)) (node (lf 7986798631) (lf 9002857859474782650376) (lf 7986798631) (lf 7986798631)) (node (lf 3195149) (lf 8707755008982864412714) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 1335331) (lf 102266795671606) (lf 1335331) (lf 1335331)) (node (lf 15906463885) (lf 882810541465698342) (lf 15906463885) (lf 15906463885)) (node (lf 1657395039200706664) (lf 9002857861673805905932) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1946263563) (lf 3359103) (lf 1946263563) (lf 1946263563)) (node (lf 1433745) (lf 963880277192114248) (lf 1433745) (lf 1433745)) (node (lf 64327672045637) (lf 891820484734795844) (lf 64327672045637) (lf 64327672045637)) (node (lf 136905775554793) (lf 8707908119275567382548) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83418980732527781374738436) (lf 16912769148) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260044443) (lf 882780300131205128) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 630578717038575624) (lf 778331) (lf 778331)) (node (lf 115457138689183988937637950) (lf 765703199876530214) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127537679366701088780) (lf 9150512885654113337368) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1630279) (lf 882810540257738772) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 9003056017858387312648) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 9003074055346641010738) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4765048839) (lf 3391835) (lf 4765048839) (lf 4765048839)) (node (lf 11745419399) (lf 12214501430) (lf 11745419399) (lf 11745419399)) (node (lf 12322920488879339913230) (lf 882798991828877354) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 9003001976861882023948) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301723147) (lf 819744752848519196) (lf 5301723147) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 117661569302606) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 1098986074036666436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 891806189405683748) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893331) (lf 864770298930003984) (lf 10268893331) (lf 10268893331)) (node (lf 8389107741) (lf 1098953083654496264) (lf 8389107741) (lf 8389107741)) (node (lf 1990885) (lf 9002677715489687502856) (lf 1990885) (lf 1990885)) (node (lf 2105473) (lf 8707809049979369701414) (lf 2105473) (lf 2105473))) (node (node (lf 121508719763613) (lf 7084369465202851627036) (lf 121508719763613) (lf 121508719763613)) (node (lf 8486430125394151096454) (lf 1044957719029415956) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 801717702841630732) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309863) (lf 1062960569982206008) (lf 3309863) (lf 3309863)))) (node (node (node (lf 79791760533807327459983364) (lf 3211625) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 837765199679471754) (lf 9298059835337991585850) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 50033618231379) (lf 122608163455032) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724918087124272316500) (lf 9002758786880050085908) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1224996691971784716) (lf 1080966176089964602) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 65424633159703) (lf 1135039055815114836) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1004418179181199434) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658419804) (lf 115454224302116) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3825410057) (lf 7084252369413516525592) (lf 3825410057) (lf 3825410057)) (node (lf 516143) (lf 882782499154460684) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 7305676339897124077576) (lf 7315693637) (lf 7315693637)) (node (lf 3195139) (lf 1044928579018096682) (lf 3195139) (lf 3195139))) (node (node (lf 516111) (lf 109961632350236) (lf 516111) (lf 516111)) (node (lf 110514274869385) (lf 103360468844580) (lf 110514274869385) (lf 110514274869385)) (node (lf 9224444023324234301610) (lf 7305658327697637818380) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3424567) (lf 8707854098070271393852) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3326265) (lf 8707755023276515573828) (lf 90117)) (node (lf 1319055) (lf 1080949679992766492) (lf 1319055) (lf 1319055)) (node (lf 13490495625) (lf 108864469516324) (lf 13490495625) (lf 13490495625)) (node (lf 139104396091627) (lf 765688906225369100) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10268778631) (lf 3178861) (lf 10268778631) (lf 10268778631)) (node (lf 4093992997) (lf 8855419042361449857082) (lf 4093992997) (lf 4093992997)) (node (lf 102158438020456222141603906) (lf 122608834625592) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16980549875) (lf 8560054943508725055508) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520417976457) (lf 981890282822516800) (lf 88520417976457) (lf 88520417976457)) (node (lf 855784546461073558) (lf 138552827412566) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608357357961242) (lf 1062960575552520266) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792886373586534460) (lf 882808885621522468) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 87971199107220) (lf 95667712540696) (lf 87971199107220) (lf 87971199107220)) (node (lf 1581121) (lf 909832137485139980) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 9002812823478508863496) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 7453331375972059414570) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3227973) (lf 8707908148962381332554) (lf 1335435)) (node (lf 4362346525) (lf 109962840309806) (lf 4362346525) (lf 4362346525)) (node (lf 15772246155) (lf 129755190755364) (lf 15772246155) (lf 15772246155)) (node (lf 16040911055) (lf 909804095509299212) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403029131) (lf 3424633) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594852366) (lf 1135012667535818816) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 1004410481660166204) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577781943) (lf 8117450179329202356244) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161191059) (lf 1597524) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 105012487553032) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1062970465587028060) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345000124) (lf 1044946171204288548) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111123) (lf 7896071238244798824472) (lf 14698111123) (lf 14698111123)) (node (lf 1663171) (lf 105013292859412) (lf 1663171) (lf 1663171)) (node (lf 15638257831) (lf 8560172030501967134728) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 9003074050948594499626) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 864791189650931766) (lf 1368227) (lf 1368227)) (node (lf 1810573) (lf 1004413778718703654) (lf 1810573) (lf 1810573)) (node (lf 16175177961) (lf 8707745985290935238668) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940491) (lf 734172510832263184) (lf 9731940491) (lf 9731940491)) (node (lf 131954281660560) (lf 8043744296414825070664) (lf 131954281660560) (lf 131954281660560)) (node (lf 5839151175) (lf 945863680263340100) (lf 5839151175) (lf 5839151175)) (node (lf 136905708437736) (lf 846767993437601828) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 86321931657363) (lf 684626313834856464) (lf 86321931657363) (lf 86321931657363)) (node (lf 9224227823600260169882) (lf 909801897895477256) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 7305541231908302716936) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 990883183661088806) (lf 2105535) (lf 2105535))) (node (node (lf 86322065875085) (lf 117657945423896) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217785703672605851654) (lf 1004411578487455764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282196226605860044872) (lf 6567707499954620760076) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490079) (lf 1062952873400696888) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3244381) (lf 11208351879) (lf 11208351879)) (node (lf 1368201) (lf 131953610063926) (lf 1368201) (lf 1368201)) (node (lf 16040714383) (lf 1044940128319766570) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 81367618846740) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 1080953531236483100) (lf 11745222795) (lf 11745222795)) (node (lf 12617924756) (lf 981902372551442516) (lf 12617924756) (lf 12617924756)) (node (lf 5839069209) (lf 945864779774967878) (lf 5839069209) (lf 5839069209)) (node (lf 16846250203) (lf 1062942977795899428) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642899) (lf 113259361976336) (lf 14429642899) (lf 14429642899)) (node (lf 16980091067) (lf 76972189581324) (lf 16980091067) (lf 16980091067)) (node (lf 1892515) (lf 891787497707962376) (lf 1892515) (lf 1892515)) (node (lf 8658034753) (lf 801734195918815274) (lf 8658034753) (lf 8658034753))) (node (node (lf 6936696433977169445004) (lf 102265050841116) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 57729259987013) (lf 1099000914557960212) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266859) (lf 909804095509135372) (lf 8255266859) (lf 8255266859)) (node (lf 3375405) (lf 1062970465587003448) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 90119) (lf 3506491) (lf 8560235113882099269700) (lf 90119)) (node (lf 1269903) (lf 119857237147676) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 111057050353700) (lf 1663051) (lf 1663051)) (node (lf 16980484325) (lf 8117333081340843999244) (lf 16980484325) (lf 16980484325))) (node (node (lf 13490004101) (lf 3375473) (lf 13490004101) (lf 13490004101)) (node (lf 7315365931) (lf 138550948364346) (lf 7315365931) (lf 7315365931)) (node (lf 102158438020456222074355730) (lf 122609640030264) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980549861) (lf 882786895388934164) (lf 16980549861) (lf 16980549861))) (node (node (lf 1187981) (lf 109962102210632) (lf 1187981) (lf 1187981)) (node (lf 9076653868811560468630) (lf 136355548954736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 138003542139091) (lf 1099000918181838922) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180221) (lf 1044938474622779428) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1269787) (lf 819738700702728216) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705601568) (lf 1004418175020449804) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906676933) (lf 990866690986672136) (lf 15906676933) (lf 15906676933)) (node (lf 3383707) (lf 8707709972986590625834) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3162439) (lf 8707908153360427843666) (lf 872488965)) (node (lf 10805813401) (lf 117659421818926) (lf 10805813401) (lf 10805813401)) (node (lf 1663173) (lf 134148203995172) (lf 1663173) (lf 1663173)) (node (lf 1974385) (lf 1062926485121597452) (lf 1974385) (lf 1974385))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 16040452267) (lf 131954281152576) (lf 16040452267) (lf 16040452267)) (node (lf 64327135158293) (lf 1004418178241675324) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147497) (lf 8707754996888236507156) (lf 8121147497) (lf 8121147497))) (node (node (lf 14161240211) (lf 14631067738) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 860280996443275272) (lf 103916399648939) (lf 103916399648939)) (node (lf 12839492372788973043740) (lf 1062977068226936936) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056891) (lf 1098993765584617508) (lf 1056891) (lf 1056891))) (node (node (lf 8043618171440365453450) (lf 9298023787849274884120) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953868501719538221060) (lf 860280997248581652) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16577781927) (lf 8707754990291166740488) (lf 16577781927) (lf 16577781927)) (node (lf 3195157) (lf 9002857882564526833714) (lf 3195157) (lf 3195157)))) (node (node (node (lf 882786900221427845) (lf 3227987) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1368103) (lf 9298023804341949300790) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 1044926379995160614) (lf 15906414733) (lf 15906414733)) (node (lf 17248952553) (lf 8560199054298754662412) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537246853) (lf 900809545336029200) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 136352864600136) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 118211661586583) (lf 1004423676336767044) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615731) (lf 990883183660941348) (lf 8389615731) (lf 8389615731))) (node (node (lf 10537345173) (lf 85771570872336) (lf 10537345173) (lf 10537345173)) (node (lf 68723839311931) (lf 1004418174752014344) (lf 68723839311931) (lf 68723839311931)) (node (lf 827459) (lf 9002641686692668473352) (lf 827459) (lf 827459)) (node (lf 2056383) (lf 8117414160427787976742) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 131951596797976) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023060679) (lf 945837291984273428) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638257865) (lf 7748299120674179547148) (lf 15638257865) (lf 15638257865)) (node (lf 3227941) (lf 990899676335603768) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 13356032135) (lf 13356032135)) (node (lf 15570616456) (lf 9298276005921082507318) (lf 15570616456) (lf 15570616456)) (node (lf 1695889) (lf 882810542271004722) (lf 1695889) (lf 1695889)) (node (lf 16309182643) (lf 990873288056274964) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 864791194952532022) (lf 13892968591) (lf 13892968591)) (node (lf 16376103060) (lf 1080983764853276756) (lf 16376103060) (lf 16376103060)) (node (lf 8120868889) (lf 1004423676470984774) (lf 8120868889) (lf 8120868889)) (node (lf 2072701) (lf 1044932977064558628) (lf 2072701) (lf 2072701))) (node (node (lf 7896026202252887867526) (lf 1134986279256752144) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139101174472861) (lf 860280996711710732) (lf 139101174472861) (lf 139101174472861)) (node (lf 8929278100447367282850) (lf 1098953083654012936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050817) (lf 9002812842170206535722) (lf 17249050817) (lf 17249050817))) (node (node (lf 8117414155484147122316) (lf 864776895999770652) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 57729259986953) (lf 122606955348004) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1062926485121433612) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 7305793462074738245692) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 8707854102468317904964) (lf 1106053)) (node (lf 1564823) (lf 9298275991627431346204) (lf 1564823) (lf 1564823)) (node (lf 12175328513094792527882) (lf 122609640030244) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7584211023) (lf 801717703244398604) (lf 7584211023) (lf 7584211023))) (node (node (lf 7379382255801213173892) (lf 3482023) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7315169293) (lf 9298059838636526469184) (lf 7315169293) (lf 7315169293)) (node (lf 1089988771729391762) (lf 127558314950712) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 1062930883168108564) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422724115) (lf 13422362691) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023577) (lf 12818571300) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 1044950569250971730) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 909834881834975268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 7379535382582227583000) (lf 6107144219) (lf 6107144219)) (node (lf 17248559265) (lf 1044912086343737356) (lf 17248559265) (lf 17248559265)) (node (lf 7047274567) (lf 8117414143935113560072) (lf 7047274567) (lf 7047274567)) (node (lf 3260681) (lf 8707746001783609655338) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 9003056064037875679324) (lf 1409392645)) (node (lf 12953329817) (lf 9298239972726016966702) (lf 12953329817) (lf 12953329817)) (node (lf 13624713357) (lf 1004400584578973734) (lf 13624713357) (lf 13624713357)) (node (lf 1657386792662171752) (lf 8117414146134136815628) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7453250302387237781643) (lf 3473789) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 9298276011418640646208) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 1062954528037240892) (lf 7852433477) (lf 7852433477)) (node (lf 8658034745) (lf 9002956945263654748180) (lf 8658034745) (lf 8658034745))) (node (node (lf 46731190509587) (lf 16107044931) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001394393259) (lf 122604673761288) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353181) (lf 1099005867393450088) (lf 16980353181) (lf 16980353181)) (node (lf 1007711) (lf 1062977062656868388) (lf 1007711) (lf 1007711))) (node (node (lf 51131384569877) (lf 9150485864056349065240) (lf 51131384569877) (lf 51131384569877)) (node (lf 15369576645) (lf 122605479067668) (lf 15369576645) (lf 15369576645)) (node (lf 66528037642343) (lf 8707854069482969071624) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 8560199075189475590194) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4764803079) (lf 3277145) (lf 4764803079) (lf 4764803079)) (node (lf 10847144907794593103878) (lf 113261912113206) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12322920488879339946054) (lf 105014769418282) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679251) (lf 9002956940865608237068) (lf 7852679251) (lf 7852679251))) (node (node (lf 1140973575) (lf 10939990040) (lf 1140973575) (lf 1140973575)) (node (lf 12550824083) (lf 13825114190) (lf 12550824083) (lf 12550824083)) (node (lf 999917328870719638) (lf 1062957277017636932) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332411) (lf 93462246801444) (lf 8255332411) (lf 8255332411))) (node (node (lf 1237015) (lf 100065222246416) (lf 1237015) (lf 1237015)) (node (lf 4362575901) (lf 1044957718224109576) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 6936642379230459625480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958111) (lf 9002893904764476096550) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682645) (lf 9298275989428408090648) (lf 121506840682645) (lf 121506840682645)) (node (lf 127008023044231) (lf 1004423673115541524) (lf 127008023044231) (lf 127008023044231)) (node (lf 16712081641) (lf 9002677717688710758412) (lf 16712081641) (lf 16712081641)) (node (lf 3162407) (lf 1044943972181000248) (lf 3162407) (lf 3162407)))) (node (node (node (lf 40133315338245) (lf 3309923) (lf 40133315338245) (lf 40133315338245)) (node (lf 102816082649227) (lf 9150449853951027707962) (lf 102816082649227) (lf 102816082649227)) (node (lf 1974473) (lf 1004413779524010034) (lf 1974473) (lf 1974473)) (node (lf 112434676557187077582389332) (lf 6936723450620822208532) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10035172900632860393480) (lf 927843788759089210) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 65424767508519) (lf 16643981396) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549304248285167640) (lf 1062958370959122502) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 68727329366077) (lf 107756703383588) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677893641) (lf 136349106503696) (lf 1677893641) (lf 1677893641)) (node (lf 532543) (lf 122604942196748) (lf 532543) (lf 532543)) (node (lf 7047258181) (lf 765686707202113544) (lf 7047258181) (lf 7047258181)) (node (lf 1157563659344281792) (lf 909820588183715882) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 778273) (lf 7600959364060951412764) (lf 778273) (lf 778273)) (node (lf 7047028745) (lf 6375800868) (lf 7047028745) (lf 7047028745)) (node (lf 16846250187) (lf 747674507715854348) (lf 16846250187) (lf 16846250187)) (node (lf 3162419) (lf 8560181066288524214332) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1138823) (lf 3522881) (lf 9003074065242245660740) (lf 1138823)) (node (lf 8191210140627507527822) (lf 864786791604420654) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15772278987) (lf 127556167467044) (lf 15772278987) (lf 15772278987)) (node (lf 16175194347) (lf 9002812825677532119052) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 1351139265865875468) (lf 963875879145603136) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 5704933445) (lf 134153237332024) (lf 5704933445) (lf 5704933445)) (node (lf 16712130743) (lf 8560136008302017871892) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570453523) (lf 117653516222499) (lf 5570453523) (lf 5570453523)) (node (lf 11511308769138242404376) (lf 630578720997998600) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 9224371956382669815962) (lf 1098993770618060882) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 1062957271447273508) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537361547) (lf 9150422813661565763608) (lf 10537361547) (lf 10537361547)) (node (lf 614467) (lf 1062954524816015372) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 7305793433487435923464) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 8560199070791429079082) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 303139) (lf 9150422830154240180278) (lf 303139) (lf 303139)) (node (lf 1810629) (lf 882796792805621798) (lf 1810629) (lf 1810629)) (node (lf 132507192107241) (lf 7305793435686459179020) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1946296333) (lf 3383707) (lf 1946296333) (lf 1946296333)) (node (lf 1974447) (lf 13422461000) (lf 1974447) (lf 1974447)) (node (lf 51132995510293) (lf 1004411581708681284) (lf 51132995510293) (lf 51132995510293)) (node (lf 141303956283625) (lf 9003056024455457079316) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10182981046451145187346) (lf 1135043456478969976) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 7010609527555859234970) (lf 1004410478170505224) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 6272523563778688778248) (lf 778327) (lf 778327)) (node (lf 2105595) (lf 6936741474914936373286) (lf 2105595) (lf 2105595))) (node (node (lf 85837127663781805736280084) (lf 963853888913047576) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 47834058006599) (lf 882786897200971796) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807751488355205487820872) (lf 9003074032256896827400) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3522845) (lf 882808885621522488) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9597689991) (lf 3440987) (lf 9597689991) (lf 9597689991)) (node (lf 15503581351) (lf 1116992771199762486) (lf 15503581351) (lf 15503581351)) (node (lf 13893198023) (lf 891806191083634730) (lf 13893198023) (lf 13893198023)) (node (lf 16577896691) (lf 8707908114877520871436) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723143) (lf 837759151358033948) (lf 5301723143) (lf 5301723143)) (node (lf 12685041813) (lf 119860592590926) (lf 12685041813) (lf 12685041813)) (node (lf 5839167561) (lf 1098986069003329604) (lf 5839167561) (lf 5839167561)) (node (lf 16980599003) (lf 909820588183601188) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893319) (lf 105562780467216) (lf 10268893319) (lf 10268893319)) (node (lf 12953559227) (lf 860268902083624972) (lf 12953559227) (lf 12953559227)) (node (lf 1876163) (lf 765686706262540296) (lf 1876163) (lf 1876163)) (node (lf 8658067577) (lf 8707854085975643488294) (lf 8658067577) (lf 8658067577))) (node (node (lf 103914386137229) (lf 819740899725983772) (lf 103914386137229) (lf 103914386137229)) (node (lf 8486466154191170060422) (lf 1062954525352886292) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925227) (lf 76969572335628) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 990907372917112888) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1053944579064422562) (lf 113262180548666) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 47834460741651) (lf 107764957872184) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724936101522781798484) (lf 765693304271880212) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1224996691971784712) (lf 1116994973108994106) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 93696104730989123407757334) (lf 1135043453861691476) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133398278219) (lf 990902975072010314) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419772) (lf 120952453529636) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84122774184073) (lf 702645110390882328) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581247) (lf 1004410478438940684) (lf 1581247) (lf 1581247)) (node (lf 7315693605) (lf 8560054936911655288840) (lf 7315693605) (lf 7315693605)) (node (lf 3219847) (lf 1062942977796014122) (lf 3219847) (lf 3219847))) (node (node (lf 778255) (lf 9298059818845317169180) (lf 778255) (lf 778255)) (node (lf 15638012103) (lf 122608163455012) (lf 15638012103) (lf 15638012103)) (node (lf 1941613) (lf 7748380185467472363532) (lf 1941613) (lf 1941613)) (node (lf 3178809) (lf 8707908141265799938108) (lf 3178809) (lf 3178809)))))) (node (node (node (node (node (lf 155653) (lf 3359035) (lf 9002902928456405270596) (lf 155653)) (node (lf 1564833) (lf 1116978477548601372) (lf 1564833) (lf 1564833)) (node (lf 128106595131529) (lf 108858027065380) (lf 128106595131529) (lf 128106595131529)) (node (lf 16980484331) (lf 6936741460621285212172) (lf 16980484331) (lf 16980484331))) (node (node (lf 110511187370119) (lf 3244397) (lf 110511187370119) (lf 110511187370119)) (node (lf 2885984269) (lf 9150566947541339553850) (lf 2885984269) (lf 2885984269)) (node (lf 102157552558725185994768402) (lf 111057050353720) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104933028069) (lf 8707628896098669903892) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 9731940489) (lf 12886237248) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161190) (lf 131956025983066) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 104576584825608357357895706) (lf 1062960569982378058) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067245805) (lf 891816085010481188) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84122707067016) (lf 9150368770466037219352) (lf 84122707067016) (lf 84122707067016)) (node (lf 11806208975238779568160) (lf 909804096918732812) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16443580645) (lf 846751500763332616) (lf 16443580645) (lf 16443580645)) (node (lf 3416479) (lf 7748479281151949111338) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8560280157574954451026) (lf 1335443)) (node (lf 2214797329) (lf 113261375242286) (lf 2214797329) (lf 2214797329)) (node (lf 129207314800843) (lf 129749620613156) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 945832893065134092) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476770955) (lf 3449251) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 117660629778496) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 891816086688284732) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577650871) (lf 8560172037099036901396) (lf 16577650871) (lf 16577650871))) (node (node (lf 12013723795) (lf 136347495596067) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665770) (lf 74773166325768) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 1062972122370768988) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513899808129212) (lf 1062960569982205988) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12550627467) (lf 105563317338136) (lf 12550627467) (lf 12550627467)) (node (lf 1728707) (lf 81370236092436) (lf 1728707) (lf 1728707)) (node (lf 16040911047) (lf 8707745983091911983112) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 7231970451485188653106) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 10000375941) (lf 10000375941)) (node (lf 1400995) (lf 105565330604086) (lf 1400995) (lf 1400995)) (node (lf 1941645) (lf 1004418176765280294) (lf 1941645) (lf 1941645)) (node (lf 16175177961) (lf 9002893890470824935436) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537246859) (lf 819744752043212816) (lf 10537246859) (lf 10537246859)) (node (lf 1466419) (lf 117661166649416) (lf 1466419) (lf 1466419)) (node (lf 5839151127) (lf 1004418178778546244) (lf 5839151127) (lf 5839151127)) (node (lf 140754200477928) (lf 882796790993436708) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 10268876947) (lf 83572547584016) (lf 10268876947) (lf 10268876947)) (node (lf 1548349) (lf 1004413776705437704) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 8117197971152999383048) (lf 843877) (lf 843877)) (node (lf 2056439) (lf 1062940778772758566) (lf 2056439) (lf 2056439))) (node (node (lf 103914386186389) (lf 9150548914451132366872) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217821732469624815622) (lf 909808494965243924) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860028488) (lf 666609714423037964) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522847) (lf 1098981670956531768) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3277149) (lf 13355835527) (lf 13355835527)) (node (lf 1908903) (lf 136351656640566) (lf 1908903) (lf 1908903)) (node (lf 8781650092016033906830) (lf 1062954526829281322) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 846758097832935444) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 1134996726765027356) (lf 13892706443) (lf 13892706443)) (node (lf 16376103090) (lf 14362001492) (lf 16376103090) (lf 16376103090)) (node (lf 8120885273) (lf 1004418178912763974) (lf 8120885273) (lf 8120885273)) (node (lf 16846250171) (lf 1098971775351734308) (lf 16846250171) (lf 16846250171))) (node (node (lf 12282159239) (lf 981863889644453904) (lf 12282159239) (lf 12282159239)) (node (lf 139100906021021) (lf 860278797688422412) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 909801896485879816) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 6936777505910978658346) (lf 8657969217) (lf 8657969217))) (node (node (lf 8117288054694580748428) (lf 8855274910680699322396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 40136939708425) (lf 105014500835364) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 945832893064970252) (lf 7181262891) (lf 7181262891)) (node (lf 3391789) (lf 1098999263142838328) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3522875) (lf 8707809066472044118084) (lf 155655)) (node (lf 1564827) (lf 131951865233436) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 122609103093796) (lf 58829979639883) (lf 58829979639883)) (node (lf 1135039063399416036) (lf 8560054939110678544396) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 10268844169) (lf 3408241) (lf 10268844169) (lf 10268844169)) (node (lf 7315218445) (lf 900825484228100160) (lf 7315218445) (lf 7315218445)) (node (lf 133605361377491) (lf 122610311200824) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135043461982863588) (lf 945837291111645204) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1187977) (lf 963880284506996808) (lf 1187977) (lf 1187977)) (node (lf 35737953558553) (lf 138554572243056) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733439131) (lf 990907379560972370) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 1062952873400696868) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1946378259) (lf 100065759117336) (lf 1946378259) (lf 1946378259)) (node (lf 11806492703664705568800) (lf 990896930777956364) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16443547845) (lf 1062924286098341896) (lf 16443547845) (lf 16443547845)) (node (lf 3178761) (lf 7305793452179133595690) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 9003056058540317540434) (lf 1409359877)) (node (lf 10805813393) (lf 131953073193006) (lf 10805813393) (lf 10805813393)) (node (lf 1810635) (lf 134155384815652) (lf 1810635) (lf 1810635)) (node (lf 70926084186217) (lf 1098955282677432332) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 11745419407) (lf 136352327729216) (lf 11745419407) (lf 11745419407)) (node (lf 6241820741) (lf 990895278490615868) (lf 6241820741) (lf 6241820741)) (node (lf 8121131113) (lf 8560199058696801173524) (lf 8121131113) (lf 8121131113))) (node (node (lf 14161436819) (lf 1135026963804553306) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 801715506838388744) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 1062977062656868447) (lf 16980353243) (lf 16980353243)) (node (lf 1056879) (lf 1044956066809085988) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 900803493995544600) (lf 1286173) (lf 1286173)) (node (lf 11953940559313576148996) (lf 1004396185324437524) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15503777959) (lf 8117513223126915891208) (lf 15503777959) (lf 15503777959)) (node (lf 3277077) (lf 7305793456577180106802) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3277139) (lf 1105927) (lf 1105927)) (node (lf 30239724199943) (lf 109963377180726) (lf 30239724199943) (lf 30239724199943)) (node (lf 15906611341) (lf 1044957720237375526) (lf 15906611341) (lf 15906611341)) (node (lf 1974505) (lf 8117513225325939146764) (lf 1974505) (lf 1974505))) (node (node (lf 702640716170477700) (lf 981874338628845584) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550856883) (lf 138551887888456) (lf 12550856883) (lf 12550856883)) (node (lf 135804116164759) (lf 1044942878508122180) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389615723) (lf 1044926379994693668) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268876933) (lf 95667175669776) (lf 10268876933) (lf 10268876933)) (node (lf 4094124061) (lf 1004423672310235144) (lf 4094124061) (lf 4094124061)) (node (lf 876647) (lf 666607514057605128) (lf 876647) (lf 876647)) (node (lf 2023663) (lf 8707709970787567370278) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730843) (lf 136349643374616) (lf 121508719730843) (lf 121508719730843)) (node (lf 118210990497927) (lf 1004418175557320724) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835899593) (lf 8117234002149041668108) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260709) (lf 1044942872669356088) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1400875) (lf 7379562422871689527354) (lf 1400875) (lf 1400875)) (node (lf 16174932169) (lf 882803389875388466) (lf 16174932169) (lf 16174932169)) (node (lf 9224480056519836713138) (lf 1044916484390027284) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7600842263877932630150) (lf 12215148598) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 1117012562409111636) (lf 1499191) (lf 1499191)) (node (lf 8120770585) (lf 1044943978019749958) (lf 8120770585) (lf 8120770585)) (node (lf 68727732084797) (lf 1062947375842476068) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1253401) (lf 117657408552976) (lf 1253401) (lf 1253401)) (node (lf 16980091037) (lf 765688908842614796) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 6936723444023752441864) (lf 1876069) (lf 1876069)) (node (lf 17249018097) (lf 846770192461004842) (lf 17249018097) (lf 17249018097))) (node (node (lf 8117414157133615890572) (lf 105563585773596) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 7047028805) (lf 105015306240036) (lf 7047028805) (lf 7047028805)) (node (lf 15906726059) (lf 1098955282677268492) (lf 15906726059) (lf 15906726059)) (node (lf 3457327) (lf 8560172059089269456956) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 9003002007648207601732) (lf 1138821)) (node (lf 1826967) (lf 819750795330633774) (lf 1826967) (lf 1826967)) (node (lf 12175328519691862294538) (lf 120959097602084) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7584210991) (lf 6936777489418304241676) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 7315365901) (lf 927847081992372288) (lf 7315365901) (lf 7315365901)) (node (lf 1089990970752647314) (lf 129755190755384) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130803) (lf 1098959680723943444) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570207763) (lf 13423370312) (lf 5570207763) (lf 5570207763)) (node (lf 1405158271937331224) (lf 122609103093823) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 8191345281055680184474) (lf 1044957723190165586) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 945863679390810148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 3959644171) (lf 837753099212242968) (lf 3959644171) (lf 3959644171)) (node (lf 1153027620231151776) (lf 1044940126306500620) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 7047274535) (lf 8560136001704948105224) (lf 7047274535) (lf 7047274535)) (node (lf 3293449) (lf 9002893906963499352106) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 9003074078436385194076) (lf 2483134469)) (node (lf 12953329809) (lf 7084387493895012302902) (lf 12953329809) (lf 12953329809)) (node (lf 15906611403) (lf 122606687027238) (lf 15906611403) (lf 15906611403)) (node (lf 1657395039200723052) (lf 8560136003903971360780) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1155085) (lf 3506557) (lf 1155085) (lf 1155085)) (node (lf 8781505959233624260750) (lf 927851480038883400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704818709) (lf 1062952873400983612) (lf 5704818709) (lf 5704818709)) (node (lf 8121032761) (lf 8707854076080038838292) (lf 8121032761) (lf 8121032761))) (node (node (lf 46731190542357) (lf 16644333688) (lf 46731190542357) (lf 46731190542357)) (node (lf 102816351084699) (lf 846751503112175624) (lf 102816351084699) (lf 102816351084699)) (node (lf 138553297944732) (lf 1099008059235991647) (lf 138553297944732) (lf 138553297944732)) (node (lf 974959) (lf 1099005860212703268) (lf 974959) (lf 974959))) (node (node (lf 51131384569869) (lf 9298059816646293913624) (lf 51131384569869) (lf 51131384569869)) (node (lf 13490495621) (lf 860290892853379092) (lf 13490495621) (lf 13490495621)) (node (lf 62129454243913) (lf 9003001974662858768392) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391773) (lf 8707908135768241799218) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617368583) (lf 3293529) (lf 2617368583) (lf 2617368583)) (node (lf 10847144912192639614982) (lf 9150512902146787754038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12322848423038629232654) (lf 860290894329774122) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679219) (lf 8560280119092047478796) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 13087473688) (lf 3154255887) (lf 3154255887)) (node (lf 16308986035) (lf 1117005965339295822) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553951382) (lf 1062957271447494724) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 846770192460890148) (lf 8255135803) (lf 8255135803))) (node (node (lf 3691192343) (lf 9150404794865009737744) (lf 3691192343) (lf 3691192343)) (node (lf 8389140541) (lf 1062954524547579912) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 7231790284410349322248) (lf 1892581) (lf 1892581)) (node (lf 1958079) (lf 8707755006783841157158) (lf 1958079) (lf 1958079))) (node (node (lf 103914654638221) (lf 7379481341585722294300) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466157489772093634) (lf 1044940126843371540) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175145161) (lf 747674506507878412) (lf 16175145161) (lf 16175145161)) (node (lf 3211559) (lf 1062958370958917688) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133852274697) (lf 3342691) (lf 40133852274697) (lf 40133852274697)) (node (lf 129205167055019) (lf 900822185693216826) (lf 129205167055019) (lf 129205167055019)) (node (lf 1646737) (lf 1004423675128807474) (lf 1646737) (lf 1646737)) (node (lf 13724936103172250681444) (lf 7231871355800711905300) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10035172900632860393480) (lf 102265520816186) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 30239992635415) (lf 16912449620) (lf 30239992635415) (lf 30239992635415)) (node (lf 12691900401952093700120) (lf 1062972120894373958) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 68727329235005) (lf 108856349229092) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3825410069) (lf 138548129792016) (lf 3825410069) (lf 3825410069)) (node (lf 516155) (lf 860290892316508172) (lf 516155) (lf 516155)) (node (lf 7047258149) (lf 6936741458422261956616) (lf 7047258149) (lf 7047258149)) (node (lf 3162371) (lf 945849385739550762) (lf 3162371) (lf 3162371))) (node (node (lf 221199) (lf 900805693018800156) (lf 221199) (lf 221199)) (node (lf 13490512069) (lf 14965735460) (lf 13490512069) (lf 13490512069)) (node (lf 16846250155) (lf 6936723446222775697420) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 8707773033276978577468) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 8707854103567829532742) (lf 1204359)) (node (lf 1318945) (lf 105564793733166) (lf 1318945) (lf 1318945)) (node (lf 13893197963) (lf 127550328922148) (lf 13893197963) (lf 13893197963)) (node (lf 16175194319) (lf 846753699786588172) (lf 16175194319) (lf 16175194319))) (node (node (lf 5033385995) (lf 3309941) (lf 5033385995) (lf 5033385995)) (node (lf 1433647) (lf 981890277923520576) (lf 1433647) (lf 1433647)) (node (lf 7852433491) (lf 134155384815672) (lf 7852433491) (lf 7852433491)) (node (lf 16577880279) (lf 8707709960891962720276) (lf 16577880279) (lf 16577880279))) (node (node (lf 10134659219) (lf 117660831105108) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732695576) (lf 860268901815189512) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 1810525) (lf 1099000918718709842) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 1098986069003108388) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550643867) (lf 7379562404179991855128) (lf 12550643867) (lf 12550643867)) (node (lf 680003) (lf 1062926485121916940) (lf 680003) (lf 680003)) (node (lf 16040927463) (lf 7453367386077380771848) (lf 16040927463) (lf 16040927463)) (node (lf 3326221) (lf 8707809052178392956970) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 319523) (lf 9297996782744185028662) (lf 319523) (lf 319523)) (node (lf 1941701) (lf 1004410480183771174) (lf 1941701) (lf 1941701)) (node (lf 16175194349) (lf 7748515293456293724172) (lf 16175194349) (lf 16175194349))) (node (node (lf 1946263557) (lf 3408255) (lf 1946263557) (lf 1946263557)) (node (lf 1581201) (lf 1080973869248577608) (lf 1581201) (lf 1581201)) (node (lf 64327672045589) (lf 909834883244310596) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410315284712) (lf 9003074038853966594068) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981044251920580612) (lf 5756068777307456864272) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9224227824150620029098) (lf 891817738707189768) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 630578718380752904) (lf 778319) (lf 778319)) (node (lf 2105591) (lf 7231889380094826070054) (lf 2105591) (lf 2105591))) (node (node (lf 85837127663781805736280076) (lf 10201235480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 56630151028807) (lf 1004410478975811604) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282196226605860044900) (lf 666609713080860684) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3359007) (lf 891816085010481208) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 12282290311) (lf 1135007169977679926) (lf 12282290311) (lf 12282290311)) (node (lf 13893197967) (lf 909820589593149482) (lf 13893197967) (lf 13893197967)) (node (lf 16846332147) (lf 9003056020057410568204) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301985295) (lf 864780749122306076) (lf 5301985295) (lf 5301985295)) (node (lf 16443220147) (lf 131955220676686) (lf 16443220147) (lf 16443220147)) (node (lf 8120885333) (lf 1099000917779185732) (lf 8120885333) (lf 8120885333)) (node (lf 16980598971) (lf 945849385739436068) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282175639) (lf 9150449830861283524624) (lf 12282175639) (lf 12282175639)) (node (lf 106115557187741) (lf 666609717040283660) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876131) (lf 74770549080072) (lf 1876131) (lf 1876131)) (node (lf 8658067569) (lf 9003001991155533185062) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 100066027552796) (lf 121506572181645) (lf 121506572181645)) (node (lf 8486466157489704943750) (lf 1062930883168428052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742795) (lf 846753699786424332) (lf 7315742795) (lf 7315742795)) (node (lf 3195179) (lf 1062964968028782648) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143286557491204) (lf 3260777) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1053937981793255562) (lf 12482936890) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 63228026200147) (lf 107758515421240) (lf 63228026200147) (lf 63228026200147)) (node (lf 13724936103172250566740) (lf 6936741465019331723284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1224996691971768328) (lf 1135009371618508858) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 100617327796375) (lf 119861129461846) (lf 100617327796375) (lf 100617327796375)) (node (lf 51133398278171) (lf 1004423676739420234) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658288700) (lf 127550328602660) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88520954912905) (lf 85772107743256) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564859) (lf 891817738975625228) (lf 1564859) (lf 1564859)) (node (lf 7852564549) (lf 8707628889501600137224) (lf 7852564549) (lf 7852564549)) (node (lf 3285391) (lf 1098971775351849002) (lf 3285391) (lf 3285391))) (node (node (lf 86441664369572614215221262) (lf 927827290783072284) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13490512009) (lf 107764957872164) (lf 13490512009) (lf 13490512009)) (node (lf 8389533805) (lf 8560036924712169029644) (lf 8389533805) (lf 8389533805)) (node (lf 3211577) (lf 9003074060844199149628) (lf 3211577) (lf 3211577)))))) (node (node (node (node (node (lf 286725) (lf 3391803) (lf 9002920942854914785348) (lf 286725)) (node (lf 1826977) (lf 1134992876326518812) (lf 1826977) (lf 1826977)) (node (lf 15638012041) (lf 122608834625572) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091621) (lf 7231889365801174908940) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13490004103) (lf 3342701) (lf 13490004103) (lf 13490004103)) (node (lf 7315218469) (lf 131953878499386) (lf 7315218469) (lf 7315218469)) (node (lf 102158438002440724053245970) (lf 122609103093816) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980582645) (lf 9002812830075578630164) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731940489) (lf 1080969474624847936) (lf 9731940489) (lf 9731940489)) (node (lf 1107989974220161174) (lf 136354072559706) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825607806998102042) (lf 1062972121162809418) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067245789) (lf 909830483788398628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 87971199107208) (lf 7379517368183718068248) (lf 87971199107208) (lf 87971199107208)) (node (lf 11806492703664705601592) (lf 945860934504169484) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15638241477) (lf 882780298319167496) (lf 15638241477) (lf 15638241477)) (node (lf 3482023) (lf 8117414162626811232298) (lf 3482023) (lf 3482023)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 8707854110164899299410) (lf 7158066364012550996100)) (node (lf 4362346521) (lf 11677630510) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 129757338239012) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040714415) (lf 990868890009927692) (lf 16040714415) (lf 16040714415))) (node (node (lf 13624254603) (lf 3539321) (lf 13624254603) (lf 13624254603)) (node (lf 11745452199) (lf 9150548936441364922432) (lf 11745452199) (lf 11745452199)) (node (lf 64327135158341) (lf 909830485197799484) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150697582724241866934) (lf 8707745989688981749780) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14161207443) (lf 14362632278) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 122604673597448) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846287716436) (lf 1098999263142862940) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 9335178535360133824700) (lf 990907372917112868) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14698111115) (lf 8855301930079440338968) (lf 14698111115) (lf 14698111115)) (node (lf 1613893) (lf 122605478903828) (lf 1613893) (lf 1613893)) (node (lf 16040911015) (lf 9002893888271801679880) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 7305757427780161077298) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 8855301946572114755638) (lf 1466531) (lf 1466531)) (node (lf 15906611397) (lf 990896932522786854) (lf 15906611397) (lf 15906611397)) (node (lf 17248952557) (lf 8560181039900245147660) (lf 17248952557) (lf 17248952557))) (node (node (lf 86321394720901) (lf 837759150552727568) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289668611578869858322) (lf 119860189937736) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 65426781003847) (lf 990899682979577924) (lf 65426781003847) (lf 65426781003847)) (node (lf 140754200461544) (lf 891803990382395428) (lf 140754200461544) (lf 140754200461544))) (node (node (lf 10537312403) (lf 9150269686876188377104) (lf 10537312403) (lf 10537312403)) (node (lf 4362575931) (lf 945860934235734024) (lf 4362575931) (lf 4362575931)) (node (lf 876645) (lf 8559919828922833928200) (lf 876645) (lf 876645)) (node (lf 2056431) (lf 7231970444888118886438) (lf 2056431) (lf 2056431))) (node (node (lf 121506572230805) (lf 9298122867041077215256) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 1004413777510744084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835915977) (lf 6936642381429482881036) (lf 136904835915977) (lf 136904835915977)) (node (lf 3178789) (lf 891820483057057848) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3318163) (lf 11208417415) (lf 11208417415)) (node (lf 15637733513) (lf 138550679928886) (lf 15637733513) (lf 15637733513)) (node (lf 1695945) (lf 1062972119015325738) (lf 1695945) (lf 1695945)) (node (lf 16846315731) (lf 882786895388770324) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 11678277678) (lf 11745222791) (lf 11745222791)) (node (lf 16376021140) (lf 1117010363385823316) (lf 16376021140) (lf 16376021140)) (node (lf 8120868937) (lf 990900782491205702) (lf 8120868937) (lf 8120868937)) (node (lf 16846119099) (lf 97860293378084) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642887) (lf 9664364560) (lf 14429642887) (lf 14429642887)) (node (lf 12953559197) (lf 747674510333100044) (lf 12953559197) (lf 12953559197)) (node (lf 1925283) (lf 1044909887320260616) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 7231925411090868355114) (lf 17249050873) (lf 17249050873))) (node (node (lf 8117414157133615939732) (lf 9150422815860589019164) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 7047028807) (lf 122606686879780) (lf 7047028807) (lf 7047028807)) (node (lf 16040960235) (lf 990868890009763852) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 1062977062656868408) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 9002956971651933814852) (lf 155659)) (node (lf 1826971) (lf 136349911810076) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063694914) (lf 115461539381284) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1957999) (lf 8707628891700623392780) (lf 1957999) (lf 1957999))) (node (node (lf 13490069641) (lf 3441009) (lf 13490069641) (lf 13490069641)) (node (lf 4093943821) (lf 109964048269376) (lf 4093943821) (lf 4093943821)) (node (lf 1089990970954113218) (lf 127556167467064) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 990873288056438804) (lf 2023543) (lf 2023543))) (node (node (lf 1319057) (lf 13422362659) (lf 1319057) (lf 1319057)) (node (lf 66524816023607) (lf 138555109113976) (lf 66524816023607) (lf 66524816023607)) (node (lf 120410684874907) (lf 990907373118521426) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224719069) (lf 1098981670956531748) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378251) (lf 8855256894083166552088) (lf 1946378251) (lf 1946378251)) (node (lf 12953559201) (lf 990868890211549196) (lf 12953559201) (lf 12953559201)) (node (lf 1099008067021611204) (lf 7231970428395444469768) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3211529) (lf 8117450191423830261802) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 9003074072938827055186) (lf 2483101701)) (node (lf 12953329821) (lf 136351119769646) (lf 12953329821) (lf 12953329821)) (node (lf 1941707) (lf 860280998456541222) (lf 1941707) (lf 1941707)) (node (lf 13577380161132323242088) (lf 7231970430594467725324) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13624369291) (lf 3391869) (lf 13624369291) (lf 13624369291)) (node (lf 16040452263) (lf 138551351017536) (lf 16040452263) (lf 16040452263)) (node (lf 7852499029) (lf 1004423675799896124) (lf 7852499029) (lf 7852499029)) (node (lf 66528306077753) (lf 8117513229723985657876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 7748434236364146507923) (lf 16107044899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 105012487716872) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 1062977070374420584) (lf 14832853149) (lf 14832853149)) (node (lf 1056863) (lf 1062970465587003428) (lf 1056863) (lf 1056863))) (node (node (lf 33537050976269) (lf 109961363914776) (lf 33537050976269) (lf 33537050976269)) (node (lf 97926681115941660810297348) (lf 1004400583371014164) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9076870068535266164902) (lf 8707809033486695284744) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293461) (lf 8707746006181656166450) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1543577607) (lf 3178841) (lf 1543577607) (lf 1543577607)) (node (lf 10846928735012479320070) (lf 9150485880549023481910) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1062970471896088716) (lf 1062954526560845862) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 2105585) (lf 8560235083095773691916) (lf 2105585) (lf 2105585))) (node (node (lf 1171471) (lf 10939924496) (lf 1171471) (lf 1171471)) (node (lf 12282388627) (lf 963883575726997582) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1044942872669577284) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 1062940778772611108) (lf 8389615707) (lf 8389615707))) (node (node (lf 10537312389) (lf 7084369458605781860368) (lf 10537312389) (lf 10537312389)) (node (lf 8389107771) (lf 1044940126038065160) (lf 8389107771) (lf 8389107771)) (node (lf 942183) (lf 6272559592575707807752) (lf 942183) (lf 942183)) (node (lf 2023647) (lf 7305793449980110340134) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 138548666662936) (lf 88521223348365) (lf 88521223348365)) (node (lf 127008023109831) (lf 990896931314827284) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 8559955859918876213260) (lf 16712016101) (lf 16712016101)) (node (lf 3309861) (lf 1062957271447273528) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3228003) (lf 1122313) (lf 1122313)) (node (lf 3959808043) (lf 105565599039546) (lf 3959808043) (lf 3959808043)) (node (lf 13893181585) (lf 1004410480989077554) (lf 13893181585) (lf 13893181585)) (node (lf 2007157) (lf 1062930883167944724) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 1135007172595253302) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 1135026961187029076) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248285167688) (lf 1044943972181205062) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 70926889492573) (lf 1098976173398310948) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 3825410071) (lf 119856431841296) (lf 3825410071) (lf 3825410071)) (node (lf 1135012671898730652) (lf 860285394758287372) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 7231871349203642138632) (lf 7315726437) (lf 7315726437)) (node (lf 17249018049) (lf 882798990016839722) (lf 17249018049) (lf 17249018049))) (node (node (lf 270363) (lf 8855301932278463594524) (lf 270363) (lf 270363)) (node (lf 4899512329) (lf 122607492284452) (lf 4899512329) (lf 4899512329)) (node (lf 16040943819) (lf 6272640659568023879692) (lf 16040943819) (lf 16040943819)) (node (lf 3506479) (lf 8707746011679214305340) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 8707908145663846449220) (lf 1204357)) (node (lf 1564815) (lf 100067235512366) (lf 1564815) (lf 1564815)) (node (lf 99740291233317385788735498) (lf 120952655151140) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449960495) (lf 7231925394598193938444) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033271307) (lf 3539313) (lf 5033271307) (lf 5033271307)) (node (lf 1351139265865924644) (lf 113262583201856) (lf 1351139265865924644) (lf 1351139265865924644)) (node (lf 8929206034056095482002) (lf 129749620613176) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130791) (lf 7231970434992514236436) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422740499) (lf 1080973872671359048) (lf 3422740499) (lf 3422740499)) (node (lf 1405189058732695606) (lf 127558314950719) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 9224371956933029675162) (lf 1062964973599031378) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 990899676335603748) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 7896044216647034552344) (lf 6107389979) (lf 6107389979)) (node (lf 565315) (lf 1044912086343999500) (lf 565315) (lf 565315)) (node (lf 7449927719) (lf 8707709954294892953608) (lf 7449927719) (lf 7449927719)) (node (lf 3326217) (lf 8560181056392919564330) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3162443) (lf 9003074085033454960744) (lf 4630618117)) (node (lf 864779649611399312) (lf 837769591886659638) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 14832722061) (lf 860290894061338662) (lf 14832722061) (lf 14832722061)) (node (lf 1657395039200723048) (lf 8707709956493916209164) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1140957195) (lf 3539325) (lf 1140957195) (lf 1140957195)) (node (lf 1581231) (lf 113263120072776) (lf 1581231) (lf 1581231)) (node (lf 7852433429) (lf 1098981670956818492) (lf 7852433429) (lf 7852433429)) (node (lf 113643749955258445950943288) (lf 9003001981259928535060) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10182728842672787832836) (lf 16644595832) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 138001260109995) (lf 882810539452432392) (lf 138001260109995) (lf 138001260109995)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 1099008059235991588) (lf 909407) (lf 909407))) (node (node (lf 85835946946058649289785356) (lf 113259898847256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1026930679425286276) (lf 846758100181942292) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 8707908112678497615880) (lf 66528037642341) (lf 66528037642341)) (node (lf 3473693) (lf 9003056040948131495986) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4764852231) (lf 3342681) (lf 4764852231) (lf 4764852231)) (node (lf 12282355879) (lf 963870381587464246) (lf 12282355879) (lf 12282355879)) (node (lf 12322920488879339945998) (lf 882810541734133802) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8255332403) (lf 8707854071681992327180) (lf 8255332403) (lf 8255332403))) (node (node (lf 5301739535) (lf 1134996726496591896) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 1135020364117213262) (lf 102816619585683) (lf 102816619585683)) (node (lf 1108007568553853078) (lf 1062972120760156228) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599027) (lf 882798990016725028) (lf 16980599027) (lf 16980599027))) (node (node (lf 5838921751) (lf 102264245534736) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 1062924286098661384) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925349) (lf 8707529810309797806088) (lf 1925349) (lf 1925349)) (node (lf 9445859000902036996286) (lf 8560199068592405823526) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 95667980976156) (lf 121506840682637) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 1044916484390510612) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016073) (lf 765688905285795852) (lf 16712016073) (lf 16712016073)) (node (lf 3260711) (lf 1044946171204288568) (lf 3260711) (lf 3260711)))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 129204361715851) (lf 109963645616186) (lf 129204361715851) (lf 129204361715851)) (node (lf 131955221397648) (lf 1044957721042681906) (lf 131955221397648) (lf 131955221397648)) (node (lf 13724936103172250681428) (lf 8707610881700160389140) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 1224988445433233416) (lf 12483584058) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 65424633258023) (lf 1117024657037197396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549304248285069336) (lf 1099000917913403462) (lf 1549304248285069336) (lf 1549304248285069336)) (node (lf 68726792364093) (lf 111055640920100) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3825475609) (lf 6715317487938654404632) (lf 3825475609) (lf 3825475609)) (node (lf 516151) (lf 882810539720867852) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 7231889363602151653384) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 990885382684344362) (lf 3187075) (lf 3187075))) (node (node (lf 778267) (lf 8043681221830785957916) (lf 778267) (lf 778267)) (node (lf 128106595147973) (lf 105015977410596) (lf 128106595147973) (lf 128106595147973)) (node (lf 15772246187) (lf 7231871351402665394188) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 8560280145480326545468) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8707908146763358076998) (lf 1335431)) (node (lf 2214830105) (lf 7600959373956556062766) (lf 2214830105) (lf 2214830105)) (node (lf 15772377291) (lf 127558314950692) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 882782497342423052) (lf 16040943823) (lf 16040943823))) (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810471) (lf 12885590080) (lf 61026049810471) (lf 61026049810471)) (node (lf 5704933397) (lf 882810542942093372) (lf 5704933397) (lf 5704933397)) (node (lf 16577880247) (lf 7453367392674450538516) (lf 16577880247) (lf 16577880247))) (node (node (lf 10403094675) (lf 688163) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 666607518017028104) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1044957723861254236) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345131228) (lf 1044943972181000228) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 7600923333064909127704) (lf 14698127515) (lf 14698127515)) (node (lf 1614019) (lf 1098983321835044876) (lf 1614019) (lf 1614019)) (node (lf 16577798375) (lf 7748515291257270468616) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 8707854088174666743850) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 352291) (lf 7379562420672666271798) (lf 352291) (lf 352291)) (node (lf 1613965) (lf 1004411579695415334) (lf 1613965) (lf 1613965)) (node (lf 16175194345) (lf 8117450174931155845132) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887580933094851559428) (lf 3539327) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1974465) (lf 1117002666804412488) (lf 1974465) (lf 1974465)) (node (lf 64327135043605) (lf 1004413780731969604) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153058410315284712) (lf 765703198936973348) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10182981046450943836164) (lf 6715299469142098378768) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9224227824150620029082) (lf 891787499385962504) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 6936606350433440595976) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 8707628905994274553894) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663780156267462668) (lf 1116976278525345816) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 98531217821735768226848834) (lf 891817739512496148) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13282160193960349040712) (lf 6124985642184786214924) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3408159) (lf 990895278289027128) (lf 3408159) (lf 3408159)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 11208302727) (lf 11208302727)) (node (lf 15503646887) (lf 117659958689846) (lf 15503646887) (lf 15503646887)) (node (lf 16040714439) (lf 1004418177033715754) (lf 16040714439) (lf 16040714439)) (node (lf 16443662547) (lf 9003074034455920082956) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 9731956875) (lf 9731956875)) (node (lf 16443138197) (lf 136353267253326) (lf 16443138197) (lf 16443138197)) (node (lf 5839167513) (lf 909835982755938374) (lf 5839167513) (lf 5839167513)) (node (lf 16846315739) (lf 990885382684229668) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429659287) (lf 900799095949033488) (lf 14429659287) (lf 14429659287)) (node (lf 139101174472891) (lf 1004384090159480844) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 846751500763168776) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 8707908129171172032550) (lf 8658067521) (lf 8658067521))) (node (node (lf 121508719730837) (lf 9150404801462079504412) (lf 121508719730837) (lf 121508719730837)) (node (lf 1646665) (lf 1062972117538930708) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 882782497342259212) (lf 7315742763) (lf 7315742763)) (node (lf 3244331) (lf 1098993765584617528) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143287027277830) (lf 3309929) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1053944578863022218) (lf 1116994970223018042) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 50033618214931) (lf 122608700391480) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104933028083) (lf 7231889370199221420052) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956877) (lf 900825489529700416) (lf 9731956877) (lf 9731956877)) (node (lf 135801968418983) (lf 131955757547606) (lf 135801968418983) (lf 135801968418983)) (node (lf 67626206978123) (lf 1044946171204460618) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 129749620293668) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 720660063086346376) (lf 9150287705672744402968) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1564855) (lf 891789698409218060) (lf 1564855) (lf 1564855)) (node (lf 7852564517) (lf 6936777487219280986120) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 7231970447087142141994) (lf 3318163) (lf 3318163))) (node (node (lf 1319067) (lf 113260167282716) (lf 1319067) (lf 1319067)) (node (lf 128106595147913) (lf 107758515421220) (lf 128106595147913) (lf 128106595147913)) (node (lf 8389501029) (lf 8707610877302113878028) (lf 8389501029) (lf 8389501029)) (node (lf 3277113) (lf 8117459212916736180292) (lf 3277113) (lf 3277113)))))))
set_option maxRecDepth 524288 in
private def p33485 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x57c0c350698fea210a833c6d90dae15aa832c1f501f1418e0228009004d3c4e0ae8233030d27ce36a8197064d186e1be86e503db186c3ab41eb83d607fc0f649d5897e044c09f48858aea0922441c59b00b20f1243cc07b0f1f1f24363c8ab0f1d1b0e363873d0d8521363b4871e907f1f7c40f48378e3a0dba2adc55b0aaa0ff41ec48338456060a416c0cd0386073c10d482b91422212401c1d5020603323eec6a502d20c1a3d6c0a30f591f5641b88a9103d1f4e41b88a90f8d1eb600d80150142041c049878982fa05ec10d477b8afa00ec25f83b08eef12ac08a813e8e531a940b484d48bc31f342cbc8890f5915b635c86bb0ead0e2e05280cc80e70294153827c8013047c08e821a800f001c004843f001200c401785e080e316543ee85c107161f4a004c031005e00ac2cb400780e2035403980d701de033c2b68007087e0022393c5430c4e1192359c28b1dbd16ce76d828b1e0d0026018802f005a00a4004800318022ff4733843108863c4c78b85dd082620dc41c87770ef621dc44c87d5105a1f743c48ec51e22090c1d0806b0b5a41342d981c3039e03144154007887e001a2f1c7270e761ca2003c031005e3c6441985e3005e00c42188f130d6620e43bd87d5106e1ddc44c84431e2e3c64326802d1cce001c000880304a6093c78885450a9e16441fd85d90d523bcc1778ee905be3c7437886748bc700bc0188f190bc620ce1328ec48bc700c40178f190aba156c2ab84311e261acc41c877b0faa00b47338bfd180200a400380010496200c1278f1105da0fec419826d014a09fc2f1819d039e086c82c811d00d241740b54833806200bc0168e6717fa3b5c1458f0303b627544f9862705691ace00480030d6520ae82e821a9007002400380010b36094c1e187b38fb21aae43388328adb01cc06b8031005e00ac0148009000600040fc8ddf073e15b46f6858d0f6515b6017802b0062377c0fc856f0012000c2b686aa8feb22ec44547e1915220da3efc77710551f7600380010b2a094a1c5c8a910ed01c6038843f07151f6e45487da80e30e2c018802f00e217862228f1a80e300bc018838b00e206b403980d701de00a400480030862110c7898f170bba104c41b877710ee22642d9c5e11e3a16cc018802f005a399c1708f028bc315bc37886ad0b82153c33a45b3851617821c5c031005e00ac6ef85b307151dfe41985c10efe21fa2d9c02f005600c46ef839f00e201cc06b80290012000c00085b30f670edc21583f51bc637842ee84130b260f0c36988388d5700bc01580311bbe0e7c0148009000610ac6f185dd082620e43bd882d0f121aac6f045b380e215bc017802b0062377c03980d70012000c2c68ded0adb10ac21d8de31bce177420986f1106e1ddc43b8883113215b4300854f0b6619d23c5c15f04351e0e3c188028efb1df44264789801200042c983c28f0f1dec43c47858b82153c339407180e207e4018802f087e3b141328f188da71dec4164071835a035403980d701de00c401780290012001c00080710bc6165412987d30fb21ddc3bf887710660f0c2f08031005e00ac0148ddf1bc20e7c1fa83b70adb15b42c685c10d5a37b2359c5dd08251aae1fa83b68bc700c4017802903f2178606680a5087e3b5a2ccc83b1142212a191c39f076d07e6018802f005600a48328ddf1bd20e7c20083b680e3035403981fb03f2001c00080710646165412987d30faa1ddc3bd88770fba21b42cc85470bbe17842f185bf0b821d8431a888b0f1622e435587388b3303540fc81f503e200bc015802d0012001c0018271069a06dc3d987b70f161e1c40287e7064e0a6c369856f0aa50c8e0d680d501ae03bc018802f00520024003800300020c8c12987d50ef620e42cc80cd014e3c4c2f284128b3300c4017802b0012000c6ef85970bbe10ac2098de2864706b406a80d701de00c4017802b0052002400380030a9a0c8c1a6828b04e21f843bf883f0b2e033405384131e25165e6ef838b887a37aa191c5970a9a151403881ad03ea07c4017802b005a06dc3d987b50f6e1e2c3c28787100a22343f3829b01aa035c07781f903ea00c4017802b005a00a4004800700060e2c06680a706450e2e6ec8dbd05b63772191cf13082620dc41f87770efe220c3f08271064e1cac36886370c0101c606a807103ea07c4018802f005600b400380010646094c3e987d50eee1dec3fd87f5064206dc83387b907161e2440c432381aa01c40fd81f903ea07c4018802f005600b42cb85990fbe0c8419181b70f661e2c45c873920ce1acc8315067a0ce376a3fac7f50fba001c002800305961544138438b83f207c41779063062a1d8c1c55067887e3bca832cddf0b0e37a2831c00700020bbc18c87f7049d418645487d28fef1f4c45487fa8fbf153c2a68007000a000c16582710fee22843ef505f8b2a1702789c43f1e251e8e44987a2a0bb058c0b38026a0b705940b08026a0b3056c0ac8026a0af035407d505583f207d436883290dfe414e40288bb115941461b9838aa09f090c1588278a09b0f6c23383dca097080410481e8a093080c10581e8a08f12e42508fdea08b1d0c39d819d067d410e03180670435410658384dd15f940fe24d84ad1d5d40f61cb84b5075540ee81c903b005600bc6de503ba072353401a8d36a07300b401980391a71) (ReplayFast.packedGroup 6 0x1bfc82a88ad20de0a8a396c4190c7306a437385188c6718e43968632a203088c87fc76520a143f63d288188537414414d87e7102d43ee06b8456a1eb224431b50d98db6146286bc81b112d43160fa8328a1671e9c07d484390861e7a856c6190549426607e87b78f461eda847c77d1049422e84186fea10308440c3507581920792820c05b00ba086a81ec0f90c6a1e9e3d3889693ab15f487a48bf81ae03ea45ec26d065122ee12390c4837308840dc482d808a20b23c2c5710f0922e686e904091630fac85948afa1ca435a455c75d210122a6018909883db1b640f648a18486436244dc37921590e261b9838891270e5c8474885872e41d2434c03b2115219e11d8884900700fc40142c780762752039c24500e5090612082c6871b0dcc1c642a386f20a8a138c23f04e1105e1cd841690bb08a482b43bf87320efa1e2c39907890bee1bb82fa84ab08f412a4251847a0942129c23d04a5093e11e824e854b0de415244138736104a192c37506490a861bc82a0849308ec12442cb84820b2a1c3c373070d0e161b98384875b0e5c1d6481d807640f21d4c39707510ec61cb83b0890f0e7424343c187320f021e1c39907850f1e1cc83c689070e74241448b873a122a242c39d0909141629c850488af14f422b47bd903a1ef240dc81d1035203640e880c8fe320743f847a7903a1e9a0fec86903f91ee643487b8908b21a4422480f90d221723d2c8690f49004640780108fa3203c3e8479d901e1e723cbc80f0f2d215643388549123224c44847ed91261fb23f3c8930fcd222645888ae90b322c442c48079162201a3f2c8b10fc921c645d88708f0322ec3c048439176210a402c8bb100921d6444889a90cb222443248539112214a3ffc8890ffd218e45088629077228441d4851915621423fec8ab0ff921ae454886a8eeb22a43ba48499152212239cc8bf0e7121ce45e873890e322e439c455390e2154a437c86f0aa521b6436855290d721ac2a947c590ea154a3e1c8730aa507f63e181fc8f831f040fe47bd8f8a07f23c0c7bd03f900463c080108ef31de400847758eea0042193c375064d0ca61ba83288a0f14e428345038a72140a22ac53d08a9114e29e845288b314f422c44118736104220ac39b0829103e1cd840e89130e74244503f896a40fa878c24521e141961be9064876f0e7c1db50b786f642da849c5412125433e12290cea1730df485c50c9874a432283cc66b20f11dee1cb877a8ab701842ad49f386ea27ca441c39911050ad61c082b488cb150c2324279848a09e213ec24504f909ee122827a8a2714fc2894429874610a2182c37f06090c261bf830886170dfc185448f874a123a1a1c37d06850cf61be833c86770df419d42618486098213fc24504fd413e054904e892f0e9424b4491874a12421edc3a107b513662a084d889af150426b44d58a821352181c37f06050c1e1bf830685b3091c16c4281848a0a021eec3a107b90f661d083d887ab0e841ea43d787420f5a24ac3a5092913462a084d089a71504269439586f60e5228dc53f0a35145e29f85168a2b14fc28a45198a7e1462875c3a121d5430e1d290c2a14f091485347298a821ca23eec37f0fb9438e164907f027d1efe3df81fc9cf3438c73c84b51ea5229601d83ae8ff322943fc50f980c6086a87bd0f30cf143d633c83af21e7209c44e50f1855202a413e50ef8f5e2272876c5ab0b461afa303c6030c0e15aa02fc05f00d61022875c06b0b5a0f72874c0e701c6009a1d7c397075d439e1bf869b02ba0c1a872c49d096e12cc7504493874a124a871c4b7096639d2870c15f21a1437e25590088f7720743dd50658dba0cf20dcc0bb20ca06e21dbc043076d437627584dd1385436e1bf815d0605228e45288a2a1b30a9c13d50d79d52127c80750d59d6e40542549028a1a71cf43a2871e94e70e5c01d813d21120eba249c66b0925279e53989f1068e279a868c5410d420f2c26b4493825a124a867c3a30bee15aa866c04507150cfe1be833ea19742fc115820903cd41068208479160143260918494a18f306424c8c12a18b0b640138273034a0d02861c53f0a82123a860c5ab0b4e1d5a164c241059142fe115817e94e70d341a98a72a17b281453f8349154142ee1d28123092542e636e833e83db1da40f650b78ed60e5285ac3a5092542ce2c980530b8201f4858c87f0f2b219c3ca50af86f608cc1b483948feb18dc3f4c7f50fd142b606a82a486830df41a050ab86fa1b741a050a9833a07a2853c5f7016209fa852c5730b81428e31286210ad50eae1cb83aaa09b413420450a192e602ec507509f89da2b1284ec4e509c62b2a84dc17902e6371284cc3f10ae60eba84bcd7302e639ea84ac7450e761b12849c15f09a942460ff82090301423e2bc83b0904f219c413508d83fe08240c347af90ce1eba325c64b0c7e1d5a845c39703621dec4ea908990521ec640787b09b5b36b46da84a71b411ba62af85610dd1421e3b58724a10b18541bc80d50545420e45788b11119420630a85fd0c690e263af8388a0ff1fcc3d4507da0ce1d9c3ab507b82f205cc74547f391521fca0c4c1890afe15ec80d41899e3615dc78e4185830a08040c45079825a125a83bc6c7104141d601883aca0e7150482e80270332086a838c81120df22ec3f447b591621ed2836c23320d7)) (q (ReplayFast.packedGroup 6 0x48049078ab1050a49b692f8c62a4b3025c2094ceda40200bc67683aca4032ac4131925924022c8c0158b60a4b34964900926d24f149de93b803100562dda93bcb37006e2c62900d277240249e621f8bfc97072dac9218b82a4ef49dc5b08c2324f20a345f45279a4be2ac293bd201087a2ff293ac013064548069078c1b0ae62ac46478263167a0eb4410878718062fc435a920099db483c5588c8f07e20f9467652738cbe42d28f0c17923c149c6124926fa2620eb2936c03d00622c8a548c65f0ad528fe51f8311152149ae2b28280a4d3044c08a926797da487c6075265a0ee0eba931c6a90bb1498632185d8967b0f8c1f88b3ca4bf0df41bf838116cb09ec5b28278987330e4852525d85d6495c172525b98ae0a0c64f525984c62ac292bc37d06fe495609082d8a3df47bc3f4889aa4a712a425f84bb181e30a460a865f24a3162438b868ca49700f49258248a49f014c03e524d807205c48ef5155a2aa16f2925c7c90f0e48028b8d17104914926029817100f9491e0528280a48b098c595524386fa0e042fb80b10501490627285c0a47f45542df523d8bbe21aa907c2651561339e2f28412977f2df45df81b119cd326e2b88c9aa2af15d48ab8866928313944b6493f927e0c3c4a04d318226483a64dc6552449323e1bf8381189f16b40358260987330e435a86b11a6130e664786ad19352f9601c8171241d2d962af801b04c12ac65f2923d16ca2ac461c8293087a313a91ecab1087e30e291dc38106f61924623c10b05852ac65588c47095a2f9491cc03d0b0244ce89983b0a46f1f44124523582f201f2919c4c315cd47de2c983be986f01841ed4c2f813e179420a4ab197ca0df41bd8ab123ee30dc6178287050a313c5b2871d246307841b7522f8b1a48b620183b6a45705d409e522983c20df41bd92278e360dba912c6ad096e19e2911c7cd10ea19d28fbcbe5243248548fb52218cbe1a3290fc37d06fe485e096866b05b12ac65f282910506485a523cab10622291a90ec38106f6486e32682c2a4330df41c09210a42f313c617921586fa0e048a450ef827a43bc33c521387da0eb2908c0a504f1483e09e85e110cd48361f5859300a60f12905c58d076d48260488186a40f00e4902c13d24071784124520187c6164c85251ff87020dec16151fd8b420f6a8fdc2690d8947e60868092a3ef313c1498b64a3e710148f951f58caa19e28f9c587076d47c632f90c8a3df185431a51ed86ea1b4443851eb8eca447e114911ea3d300f401c8e7ea2bb19a48ae51e78da21bfa8b0c0dd22c147960fa80faa3c7032411681e8a3c300bc2bf91df80fa47763c78248a3b70144018807d20ee0eaa070c0df01c2009a8ecd0fd0719475e0c883278da20c9a17dc69302ae0bea8eac35904de452a8e9c66f05d147462c083aea22f0d4488b51cfa0b6009c1678306a39b184c31a5063814a091483151cb8d220c4435b51c98a46148457a51c78622055434882faa38b47147f386b1206d471635686b51fd1470e27284eb15c9427684e89cd135e427e27089c2a13b427484f8b00a38317f438151bf8256049c10d4a838da21b3c54151bd833a0d840f151bb86fa067410d51b9833a0d028dbc19f083e14628dac22f216d46ce12b82b4a1e743cc33951b18336440e0729102a35f0d1c8d6c26f222946ae2ec826aa3530ca48d29050a34f0ca48d2c807102546068c083ac8fcf17b413e47e38c2a0d1c13782990fc61f9c8378817054607c487f5071a0e20a8a89dc52d2275468e0ce90b8a3431b548c3516990e245a23e0c7c101f1467e01f80cca13342640db519d8bea09fa8cdc6cf0dfd46660208092a32f058418150b381aa42cc455519582d2135a8c9c15f09ad41561379054a30f09bc8429187065146461379084a31f10848c6c1a70a31462e3ae82210bfa40f605d903c950b1b443678a84a3131eec0de5187900e1faa88bc1910da2445c0de5185808a03328c1c20b0a311e763ce8828a30317048bfc787104145f63a58724a2bf0df48af517b8082410401351798b520f6a882c6db2209446613e82790bee44628bbd08b115545d61368340a2e741440de87b9103145c689883aea2df06640cd8026a2db067c0f4516b8cbe42ea3e0c7a30f8145a64458634a2cf1cf43a28724a2cb1d7c1a5911ea2c71a743ab51618c32115a8afc6e1067e45763328756a2b718641515159845e42a28abc5c122ab1e1c3e451538dca0d028a8c0d50c2a40f2885c3572215210e42180f8a29f035407c514d84da42128a5c1910da20ca28a4c5ed04f5451e2c683228f1715043c551458ebe450e82886ff22832224409513f8292050c013513d84de0ca289dc6db2273067c88251378c2a4472897c0bb225d44763b2911ca26b0b141935133849244c63e88828a25f035413780f9210a44b6837879ea257037422c5129844202ec06a86150eba449e2fe903ca24b1b9c28d50fb8c2643ea891c0d708b20fac31b512181aa447e82890fd01f14476880911ba1ae18d288cc1a90a311efe3da87bea22f1bfc3ddc7bb116d44560cb86d50651444e0de87b701f10b5e16b8302a2230574184510f84da0a8a886d0fd20a1442e3af9050a213067c28c51078b5a0f6a282c1930a461b3c282510588321462881c41d0165431636888ab0c2a09bc445906f100a431415150558da2) (q (ReplayFast.packedGroup 6 0xdfc5898b6f16b62dc41778183096a262e0ba898a8f031e044084b13a47212b491c84b5179e48a42598be094bb088c8b94a5b83c2489a524c38106f619346234a3d8b02483a51dd203027d28d608d8659091128562a582e2914f0a0c1488b6b242a2e6a44ec2ef063120de0b9807c8ceb00f42c082490f9e209c25a83b086e3206c45343218ec60e3208bc54b17fa045c5f84099913a04fa02ac23d01320154008411796c2045c190837106fa0dec33a8ba30976327a33ac37d06f6076c1b7432186e22fb455882ef06fa0dfc1bd8bf724322fa41908a3506aa28f21b8c37117da2ac4177837d06fe0dec33a8bf705c60b9441b8687181e28ec52484a1069230540ee89de906f2fdc5f6837d06fe0b8c172868714762854190927917d119d63758a5b181e0db433a82e1106d19d61b88bed15620bbc61482e70afa195433a80450246227c0a8878302da0c6252dc4a7094230a438d8c1486e320dc1b88bed15620bbc52d84b31851296e50a849b181d290e2ab8a378aca1a3250acc230e961d0c10681230cbe12542218c150a32490c5f48a1505c21c9250ac37d06fe0b845fb86f7064228f241bcba3097e12ec6148c15106e1c6c171483786fa0dec91882e286e31aa41b8925317450dc61be837b06e230a425c8c1503ba20dc172437186e2303c250922a86e3162432f868d0e2e12b460a411797da2ac41778b61022e15242bc857d18460dc461449dba0fe0b221b8d27917d20df41bd837106422fdc38c836f05c206b45d181130076438a1b8c37d06fe28da08bcbed15620bbc5b0837d06fe0dec58e8ba3022e05b45218a370626296c1b882e10d0e2fdc1a58a5c86e32fb455882ef008a30a417286550cf2076c44c81510fe60444164411795620bbc5b08b1313b6046408b810b06e20dfc1c0837b142a290c4a880d504521f024edcba316c2042c55882ef06fa0dfc1c0837b13b630a432a82c90fe6226433d8a1512a2290c51b80d5179308a48b249db86fa0dfc1bd8a43131628dc170814b17ee0d244ed4b1d97da044c01d8175027a22762cb88250761152e58e8b610a9630a416e923b17ee48645f4828b1845152e58e8bfd0a962d8444e9257174600ec1be837f05b2044490f8c0f094e194c5ea86790ef620a43d8813d25062fc244ed21f181e129c3298565248e2fa444e8c231792113421c8c151812027c2f284fb0912166420a4bc9913a308c90f8c0f094e194c002926917460b6c5fb8bc9104a21d433d86f52457113460a4bc9981e129c1d8489d8aca491c5f4889d17460b6c1458bf6913b487c60784a70ca62f2444e867b0dd60df41bd86f30de22fdc64fd2311829315e1fd85d897ab2f2444e4b4782e22d1a5dad06104a52d1e1f88a728a972c742a5857d17f9152e58e921f06fa0dfc5fe8c290cc20b6416f8111181e2e8c254803b0ae615e42a4854b156208f41be837f0cc20b6400e8c1b16c2308c5f8927917d248ac3d48849090e130421c8c09013e1dd402880591646300c2d083ff07b52c7658e85810afe15ec5bb8cd919a60b7493c925a966f127c9154b1d966e315c58e8b47176a12d493e4bc9904e1dea5dacbd517922ed464f829117b52f2690f82dd179200f45f084a722652d1e62b8b4702162d6a5a3cab124fe03bc59b803d163a487c12487cf0f2a346c940927d095204145a3528386fe0dec188831314854a06558803d01de09243e787951a362e541348b18a4ff042c5b852618b423302666c58324c12cde62b8b1d199a2ddc5dc921d01de00e45588c7b04921f3c3ca8d1b020a2cda68dc05102e201da64fc38106f619141614c57a4ae159416d8d1b16ee327c923828318ad48de91b889ea48f0df41c092469a37487c16f8d1b24fb00f48994d1b8966126c68d4cc18c9a176261cc05100f92c76660803d163a0b7c43387c90f0e2ac42ca85b107da30e2676c6af0cf12c76660921f19da2f245ad8b1d0942110c5e74b1d807a0e5c93e8b1d1153323c454527d807a2ac42ca83ed075e20843c3927f0b7d483e01e88670f9e209c9074ced998200f443387cf104e33b425f920f87da0eba676c03d10ce1f3c41387af072e487c1be837f19da2e1c5cf81150952198445483af027a0b6458c83df02da343600b801d23f133b601e88670f9e209c90f8ced076212ec2218d0c99db1f3c41384a9076133065bb8cc110ce00e45dc921905b6496a660cb7707020dec3e787c90f5e1e1c9078b37198218ac93e4cc1a43e3304558859506fa0dfc2df85bd07be33b466c82df0cc22ee416c80390042007408a803f020a024c0b68137035a467a93fc62b07020dec93ec105058549e61be83810bda491a907c06f241d491608591fea41f16c4900cab1049609aa676c6af18f5319604b84fb08292cf61f5924e95632cf49008ab124be33b49078285052610f4632520f9562497c9008b6b050e10f45cd4ced887e2cf65588b3d19da49e4558925f24020a149224ceda4022cf4558925f24da483c2ba927f19d949b65bb828518ad44c635a85c0967b2ac41318b3c991f44c44334b3da4da49f45589201241e15d46478b3d075a49fe41487d124da4804433920ea4fb2ac492f920124f7315c143844519a549e61318b18a4db2ac41319201005e00d401e8b37087e2c62907d20f24f249b42228d2aa4db48049078ab1050e49b293cd20f172a) (ReplayFast.packedGroup 6 0x31248758cea81b3015491d88b9078a11546888ccb09360362243c4fd19d5036602a88b9078a036422a8ccb006e15cc91d8d11012e0ec440f8849090e28d43c84487898a48ec688839b0cae121c08d8790890f212491d8d11090e19643c8c2df18e9195e23f877509fa130c67544fd809a15042a190eb07ae31241fe80511699131611d8c1888ab115424c923b08fb12b46624455816a113c06c923b254613ec2c48c13051e0a146558c5f0e321924078c5ed0c19036691d8cf919fa32fc2b9803709420ec440f884901b228d416f8c7281b333f491d8cf9094200dc2b983b1103e0e742a0854309fa2b94569891f08fe03642a18ad30a822b9458a853707da13142618abb19c2115423a83fd108e259c5a280f10f790f1602a858d00920c8c1ef843d08060fd423983c5101a341a1e2d23b08fa0f1424c886c878b34645a58ce50ade00ac02985930cae20bc3c883c48caf20ec32b47918f2221ec920925690db14fc240c4fb15d111f604b839b247615046888d25169a33ac2b785dd0056014c2c984c3078a20d441786d30d5620ec20a847d12361f0c240801088fb344423e886d0476431a45ccbc717a648ec5e684fb0a7e22e45744aef97be0a4c5d348b9a476217e24c8bcc90b713ec51a480d8526303232bc5dd18ca0a4c609447b8bda162438c82c98c92183206dcaf30a82470a02ac0db1a3e11ec5ec8055059233442c68049064648ec68a928d00aa48ec68a8499059233442a0853f15c613ec32b447b80aa0b24668858d08f605cc9168b5281b7036c164c0552476345424d82c8878701642cd83c285931d3c3a0854108f6470c3628af280ab015466888b90592195e2158d0085930b2421d8d1e859311ec27d8d1524862f640ba8c9280ab34cc5778c1f08f615048e1805480af015c3ba40559a660154329857d058f43dc1d84055a54634cc2be83b1104a21d440f87f3105211ec58b85410a6e14fc68a83a520f231dc94f86550f6215f41cb82c7022619ec33c821f0326195c16582c90a46140c1a8815510b6217c3fc880d0f7a471c02a914a917311ec3a0874f0a7e1af458385410a7e139457e447ba50e340423d85dd117233445cc8d1f18f6345427d84a11962313469986530912003c002841511271f544494c4d98f634545cc8d1f250e340427d88b919a2128423d8cb1146a31dc62682df17b132c62ee884b0efa20ec41284150006224a626c8b919a22e6468f8c7b1a2a128423d803b022a313263dcb991a3e11ec45c8cd10a8214fc1d2907918ee490c5ec803b0976044c626cbcf11252e662218b9924b611ea577c4bf094e4a645ec48b9887622e468a8c4d1a6611ec2fd92871a021d243a0853f1a3e1c7c25184fb0de22bba45cd243117208542a082070a7e124486180170ab20c8c2018180989b49fc2c688b92502085410384c319e21dec0c0804907ea0c8a3bdc5410a861dea23dc47b17321114697447b9a5e4a1c680847b0882347c21e8cd12476345427d84a125451dee03083f907ad11ee9438d01012e34bc69992a11a3e1dec9218d1508f6111c66884a7006e15f41d88c4d103d11ee9218d15250211ec23f92a2989b150c2a09281098633c48758c4d047a4a1c680839b11721dd4026805107ae02445a9477b9a662f6401992a91a2a31ec2cb88250ef64a9263dc115254e00cc29f813918f606b4658871d0a694aa695385410a7e12440888447027a33442cb88250ef54a9e25f92a5888e3342950cd2f254210f494c92871a0213ec6998cd109724a8e29f8ae8a5434a2c45c529fa4862f625e7cbcf10514a760a58534885314fc2a180b10bee10a2946c3f525194a6e38d8534a52f006c06648b9a52e49fc3a0874f0d8a22e294bc7410e9e4a5c35e8bd911724a669218d1481b710ec66840d981b2036c3ba48b98a8214fc45c89bca52f34cc25b89bca283450437d52958a8214fc9155293860e0c24168929184be15aa947c97d1392148c4e7528d898633c28adc0dd22b54a263048476a503150429f92832502347c9448afd2516490c68a84fb094234042158cd0a51708541038182a51315044e15281a50610ec9408cd0a50f10c4217928717314a0e2a08ae4a5034a0c9408bd8a507490c9415287a4b634ba60fc03d183d4a16278885190a22082838c0dd0c3241c2941c49b1a294a0625f84a91a6649fe91d8d14a4fb1d94309822924f343d41c6525b8526307a87ad0f5102d495e2a1807d00ee0f7c0778476a4a7490c5c552478246125a921c5410a7e48c291dc65f218548c60918490a4570e9483c5229970243ac5b4522780c20f5a912c6e703520d028a1c75f0d9e450a32bc6570da20b2a883c06b220d480e1b190b8a2e71db436245bfa2fe16fa4a0c94112e545962b8922484a7016412950e3850a35f2847c551091141fe2d083d899b30cac85346738d5a19ca663c487001a0f1264fc32b04fd31ee0d7877698d71b6c2894c478b2a01441294c09812e2fb62ee841297c31b743904bd58b260fac2e04bcf8f6204f25dcc035005e350258ed08f0761229e45382e116e9142628490c8962700f42c083b0942b160401e824893172854589898a94b715fc32a824905921fcc3e3498b96ee152c635898b17720df41bd84b70962336452d8cc693172ee45588213040a0dfc63d818305de262a589ca15022e152c5588213040a)))) (q (q (ReplayFast.packedGroup 6 0x16c45a9840d24860e740c083b916d216c406c8ac307392da6131840895871d3c2d887410d8a0f9c2a0853f15961ad46458b73098610c42218ac3190e13ec6464b5396a6098c0c04b53935a0e741f383b90b62102455d4a3b807228ea594c1db21992b8e2c48ab98bda2faa406c0a5054e09e23c8c4fb211e31920c0c39d042a081c2d883e715c61e4461e8ab9026226b45e98b290302203255cc0d9184d1e461ce83e701b616c42b98b69157210345f3823b16a60e64261849b075e207c3ef88490f2221ac329865918a20b7c6194ab996d215cc571839d07ce15044d683af104a21d46068c4509862ae2606c5410a7e30fa5b4c03d17cd2b8e60f8c3d0ae63034621839d07ce150429f8c3116d2110c62484ad0752209443a8c35188a130c27d8ae2986b150429f85b1074a41e4921923b186630d42064c31983e30f42b9839d0b62150429f80d90066484c4d6882510ea30c46228c3f874a41e491d8c33186b326c6284c3189862b9260fcc1f184f10fc5b44c1f842a081c10785b1016a036409889ad087631240f2840303622ca40c0817312f530362148c3108622da41428be697a7010c4d6839d07ce1d043a785b1228e1af455f86ad18a126b64d68bc3978612d425b8cdc9787127c4d6923b096a33124d6c9ad247610ec258849f1a212ebe0169248935b12c425b843b1a5122a621e8d24873b0e7423f480d82e626b223fc5410a8620321cec5b108fe10341ce924317a5195e0178866873b0e7423f85b101b22d1432b843f0989195e23f865717862ebc01788a8908f042c86644c58a82150c26246578b6203645a2840d0a82150c9218bd3108e43ac32b8cbb0942110c67546578b62195a423c5b1081a490c5e980d9168a211c61e84a108863122423c4490932312223fcbc3175e00bc2ba817308fe34c4423929517a604549024be58aea2f94006924c88ff12dc24f847e97872f1c5e14beb8e3218325ecc1db23092f1e1fe87c2966f00e4124489f822a2cda44cc4ab0cf1211e2a0854317d511fe23f923b17a51f1636387aa8caf036421f8b44878b208c415860081b7164c2ca85b117b203645a28c0d17a6036c24c849b078a112432b40db8b2a164c6068bd316be16c45ec8847081a03645a280450d6a1d3c3a086c50a8a153c907865708661f1406d847f178e226444f88490fa20924002848909f611241e240db842a081c2c6832301b648244df4c0d8b622f64921840c97d731c48758c3297b3085410381310306164c2ca8b5f02ea1d3c2d887410d8a1ad44e64bd38a82150c62290eb19c92f1e2a2854f19d926564e0834f13292f0e1318c3e975f15042a18b4121d62ca25afc5410a86320c8758c3496a7490c6224b458a82150c9144b21a0c21e3258bc03d22e1211e2a08543108d20d6052827c8f8715042a192268ef743ac13545df8f2e20d222ac02f00a2477a206c0d916be10342228bde881b03645af8b2100aa177c20684551779177e5d3823b0bbe2d145f18b1700aa1dec2ba839b0f86209c5a98bbd175b00f41d64b5381b210fc5af4b45974e03645af8055168a2d4c2ba803d24de219a5d4c82707592e6601e927096a710345a9858d1779177e2ee85df178e10a45d64b5387be10345de8b4b808e0c8a5a2c43f17792c862188bc6962f150429f86530caa2f349158bae95df08fc2b7923c9237341c27d8d1891730b0430640d981b210bc48d88b901b210a41468bea95db148c5744acf87da460248fd17f0759246e45c8c26881b10341f18bc29173036421488b905260a1463348b9885e0362436c3f11109120621d8c0081b322e406c8481123610ec02a8cd7123e309c647886c924b077c29f929a8903036421d8293052a01542b780d90902246c4924a35940a02ec4b44925a486015429f8c0118262fec0ef85350dd61c6c616886d0d5a129c32990f2923710ec01a891a923f15d42b98c00923700dc60048b98882036243dc5ed04fd21b69098054908f16542c9880d97ce43ac603448181b21104577440d8a82150c1ef83f107ae018459040d981b210342408bd28ef715042a185950b262ea48758bc289032f8c02a87410e9e1af4356884688ab0fcc1f38b210ef62f0a206c0d9081a1154406848124861d043a7853f0d7a21b427d849915d921b668e8847895e2bca240c40d01b2115440692430a7e211c68e84990901211e3568054890f1ab4243480d80aa342c42386ad1019211e3a0874f0d792036685924319f2128c02a924319f2203455f83f307ce2d143bd8ce0901b15041fa923319c11f162a085430b2a164c62190eb19c11e462a8854d198d195e2a085430b2a164c262cc3d21d632ea22ac40d01b201543a0874f0d7a115465f8cdd0d5a12bc26284fb09fb490c66244c58a7e2bb222ac74f01b21d0435e840d00aa13143568454898b01543a787410d7a1154243c6b5193911fe2a0854318a243ac67b445588aa342c25692430a7e347427d8aec88ab12e4579440d81b2103401a8c18881b34a49218d110ca601541e2857119fa025c1cd87410a821d3c29f840d1a4a177435e849d0d5a2b9c576892508fe130c3e2848700211036206843d1995103626292431a22194c1e2857119fa025c1cd84a70762207c424886b081a28d463a8c19051e0b6c657440da48634441cd85410a86195c2068ace878b15042a185950b26) (ReplayFast.packedGroup 6 0x3fbc0188c8f10d935ce6b982871ab94bde7b782871de527864f089e9069a29b2970d2f725c14c6e40291aea1eb1d9487a910093c30d4c1a389e0a6330b840c24a41862229024bfcfe705263bf24bbc97712fd4c5e40487ed22b54b1655692c513494c5671a82931e154c4e71b8f8b050a3c32988d1bf092127961a9834713c925de1898976958716e431b4a6595862994189898ca61f3abc2538ea2a1871604861530da59226bc4de84e713994c2e3b2838ca613135c84e530794c60c344e5530582420542981c3e51c8d26866188aa1258a26824aec95d030d4c062ca9156a5ff1a1c36052fd8eca18c497dd0d721fd43768e190dd13794a4e9599292a5234acc0b491c125324a4295cd065257242e297cc7650c690e7e1d0839f08114bde113822312f9496e92d834b06ae278a92dca8b069228424efc6d10322277a281c6cf0326148c28149dfa4b61bfa4bfc9df061a25fa532cac314c929ae4e9830d14d54bd6104821101664162977c05904a94bae1e484d8a5971d8c97750f981ae035451247b78eaa1d4c97590f904c103d63db80f4a17f04b424a495d82ba4baa4aac14b217d253e16692cb067d0f1e02c83c6928f00fc049493f928e24fc1898311129d251e4ae8947061a2552964d2c909da13ac55d52f389ca28aa978c201061125de4bc830f12ed4bbe3ad8aaea5db27b45378351155d29a60918150934f1d8c555498f931e0c3c4d34a4794d2291a975c067259d427e61f91ce95cf2b9c1f683f31b1d2b9e7f683ef1b2927164e284e309da13a457349c5a13e26fc26d89c4a5d3148455452e798e64272972c585255d4b8e2d283d4803f007c00d801304ba416c036528da53e4a32970c9a5043e27b296fc583255d4b763aa87470ea61cfc63892af0aae18a2967c7550e8e1d4c39f92cea5b7028c050821aa5b3011c06652d7887a102296ac06507b14b4e2f8827ca5a302b410d52cfa1820982966c22b0296432c0f38089010606640cd8027048e0b8a965c209060d4b2657984e915954b1e0108150a58b13ac54f52c380360f62960c5f104f54afe1b082d511454af600f83d8a57715842b2862899fb0cf467e833ea573069413e526f8a4a49ba95bc5e70c194ad60ce8361059a0cfa959c243048e0c12958c5f110694abe2ce85d8983f188c60f52ad85aa0cfa955ceb109363a9a954c1a906dd4a9e12c806ca547095c95152a5808a0542951c2d106094a8626a84d102ce0f6294fc3a50742134294dc247074a19ac2b5529985a20c1a94bcf1f07ca3c62946d05d09ad4a1e0cf8494a507067c0f2528181da086a93fc52d0a3148a626b922909a149c6054827ca4df1bf492dc7bb0375495e09a81bea497067c29785188a6314c48845249865609ea920c2cd0fb948f60b4830aa4671cfc3a686bea45b05c46b545df80a648342ef807a8d571aac129522b959213b45854a6986260c34534522982c61252909c20906151de63638778a41f146428981a3216948261f883eb1e2147768ee8076a40b164c8ab51ef807a0ec237bc2e705a60dba379c6f70de63f921e3c59b078d477e0d481a10929475e24a84d4a38f00f401a8e42a38305a418451b7803a024a8dacfa11f260f8c7cc51959cb635241f58e48a31336dc80b83e5203d094e2cd825290b321644094eab9d560fac75c5171832646248cd47d38fa636ac1f08da48fa70fbc1f4900288af115c3e9841483830cac17341bf837e07bc0e0514b8a3614d28a3c32b06dd44e61778ee8a2473ccc6b483f11e3544867f38d8d07e23f3a83cc0a320f1442e0218092a20b017426c50f38a5a1c7a857d0af1615431e0d48342a18b41dc04050c380a2342a857c9cb09d62bc2847c013252d41e60e480cc8d571f6435588829a6734cc6b083e11ac534ce1f483ef1e21340600a8d009a630f946854d2f805a3582694c33104fd34961f583f12005347e01080cc9a2b095c1844d0b8062342a688c3ff00c241fa685c07b1a0f41dc44248a3833a0cfa447c8a3111d340600d80928b7f16fc1d64cfd815a09f2159c2b304f52b3e2b98ace968f15cc5a3484b8942212a67cc0391a6133de30a91ee99e315cc9254ced8eba4702670c34f2189335e114912098eb12cc63a4c4d8b3a3132618d0dd18613346082919e97d716245f549ad8ae626b2663c037076132fe114914e975b16045d64c3f82ca30fa658c35322012ee601e8bb8995f0d448eb4c9d8a5e46da64dc3672369324e111910a991b14b48824c878a5e44e263dc76b215d31de0ce834290db15cc4364c758afa0fbc1d74c738d4a4652638c59d0b3e1d5a633c19f0a2d123636f848c98bf01a41eb4c51841208040f2448d833e12342978516989b179c2c1856a989314bc24a4c458b4a0f62621c065043530fe12e8308986b2b3457a84e9139d24f61118229044e24f2425c4fb10b614ac431884a986728bc06a89729863273426f8b00984f184c06b8819102e1e944228891224603ea60fc61f0ad530362fe875d0c69116606b861308b12f9e330868c97a7029413f4b698e7e1d1c38f46bd8ece1af25a9c22f07292b0e187830d139926b61f188a48303060421d8181158626b45c88c1911530a4c45449ad873a26b424c84c3250526b6561923b0b622e2c06c89ad02ea322a4d6cac3040e16c491d8b8b01b204c44d68215030626f2561c43f0303)) (q (ReplayFast.packedGroup 6 0x15042a183f107ca0154a188cea915310fc4548b90a46f15fc91b9338a88b0294a21c1db2883042c8c2543f8b06191430653b58ebe17f49da8140a87b045425584898ca61222a1dc35f217150e634c84d0a86f0e043128756a86b0b840c1543385ba1f72a18c5a107a950be569942d89d62b7aa0dc52d231d069e0d3941aa7e300fc9f8542b90361bea5dbccad194212ec5db5429a8220e8c28c54278fba42fc3944425a82215ac212851898cf197432f8c66a84706a48928493284550960d494238dce0cfa45bc2330729206e45b881b20a150862d08c36a60f4c1c555541f8aba15a434654078b0a1a321d1c3a30b12501aa0ed3c70cbe196c10984d4a837068c01354198ece1b028a6d06f2299505e0208a68a24b06a489254158a722ba2a09c3690729504636f86e30ad5503e0248322a81b00640128150a58f0054963469d8b3e1a742b5540b8a7a2b4a001c53d0a72000a294c83d10ca14a2a04c5e90bd6144a42bc7d110ad501e2f5856aa80b1b4c8fb5403806e4fa43ea83ac8c7b18f43ab54018a7a14e404f85e5082d4ffe29e85390a762bf41e48adaa7fb14ec540834f16054fee9f693e127dd4fe600e8150a7ef14e42978ac6a7eb4fd41d74003905e1f7c41d881f0822000c1d653f590a213ba9f4c53d0a724fa29f9c1dd23094fbe29c93eea7e3029c013410381464b6c3c48103128d4fbe3788526a7cb14ec0b9849f09e24f94424884ea7db14f429c85dd081d47de29e853b23ed4fae42984f0a7d3025c20853e7836214a29f2c5390a76045424253e388224f863f08860a7bf048c01353dd80a60f029edc6b507e617129ecc69d23254f5e2ee8414a7ab00ac03d53d386fe1a6c3ab53d180d64f4a94bc36d0bc5410e82182609f1b3e347c883eb1aed48269e89209252d4f4e2d683d8a7a3359c6b083e31ac54f3e35084d6a33b0ccc8ce53cd8cce198c3ab53cb89463c529e4c4a71e4d414e8298328a78f197432d8756a78b08841ac80bb03794f0e367851f0df14f0611493bf86aa41429dec22120794eee0a3814f21d142b606e90aca773160c2ec53b78d2e1a542b553b58e621bea9d9c76f275d181e3b686070d2a19fc35f53b18452476407d53af86ce2d4a9d6c5c72759109e2138464a75b173483353ab8ece1c7a9d4c4cb00d20f6a040c69909ad01fe040800100fd46e61b091b8a74f161c19153a5829e032c0f553a38aaa15649509229092a00741ec53a187aa4b8c9cfc5a90ead1fa606e87e8a73b31c42ec539ba12207929ccc58b064540b625084b9205905260a48143070243a410d819b227d4e5e12182b4a72b429c15a52a781064a9a1ebc06507ad2b0e30a8ac2a72731440c1539184524142613c2290eca309c82847e98c2a18d43f482a495871d84561538fa3b203e28d5c0390492178409b45638486158c2ae91aa946f162451b860ca71b15842ec52bd8ac64af29c5c61321ad443688680fca713035c8f553878da246a29c2c66105b14e0e2aa855f0c194e061458f0aa2e308841ac80bb22e14dfe2f4860ca6fb098c0bf51a9868e09bc3b2861526fa0a8c0f881f523514df63f5906f100e204419481ef21fd4bb68ad9161108a1fba88dc18100a905063b2911b070d04ee0a080050275496e92d92eca6f72c1458685231419346e0168d1aa68716049a1533d83ba4cf298ec5fb2639269e3b089a6a5bf18ec96f52998d3e4a62951c69f254544ae30c912a856717c41594c75806231d295fc6e1257d14c636d8530a3831a948e04c9d8dc632728d1c365234541361cf904ca20b01848825337a66e2b2a9bcc2e30e320b9a8e1c2931da530c66188af3238626f2989d37726254cde99b8aba9c0f381c149828d1dad381e70382871bbd4dde9bc9376a6633ccc9988e5aa6f30a5414582911bad4dde9b18ddd050e38129b1c29326c531160308c44a6eb16743145373879231ca457c8af21ca12d424d8eb2a6e33c2c71a82851f114dbe2c583b690c7149c411c86310452e662c08b98a6db37541448ebea6b34d64141828f1c0d4dae77e82871ef14da61478e0ea6cf014c43c53659dfe38ac1428f7aa6c70a3414a8ed4a6674ccc14682931ab54d862d2845f0c51435e86b90fea6bf12e41d852f99a860f8c6a350d7a1ae4be29aec09f19cd4d6e24f84b120513abe25b84af093a3aba9acced70512377a9abc28f050637ba69dc2831a7536c625c84a11b614d5611a935386d242da9a8c2891ab54d3e7938e6b09563cc29a6c49b1e554d2e2be8f349d8f01440298ec69d2b3a2c74a84a71d194d26175930505c94d1e2ba9036a68b12a451d53438af215cc79953418aea15ec2c09016a67f4cfc25f84a91fbd4cfe7e884ab1f9119ee32a867aa67b0114534533b903e1f8420a53398ca619ea99bc4dd15894cd656284df135d1af634386bc92bb043423a895ca66734ec1438d3893130c3c4c45331850a3e82871cd4921c635a2997c05110f1257615c92ff265e4c34118895ca65f0b0415c92ff08d64b74135532d80a24cb297fc73f0e9a4bfa996c57b10f300bc43c8248a6573c6c7c982831fdd4ca682c8186a18b221401890c4a64f4c9c80d849d20194c9e24d84b3205d37e602980511bf14c9602980511ea9275601d84bf13a942fe33590bea64700e46aa53218af6092298fc2e30e360b9a98ec5790311323e6cb8ffb1e1a) (q (ReplayFast.packedGroup 6 0x18c63ae8630a427091c1218245067a0cec3a29212a9ff3cec76182871e9953e64738243048a09bc1a78f3aa83f091c17294f9283d53f61238243060a0c0ca7dc73d29d308041ca46318c62466a8b6c22f22d9231e46d80bb118d49ee422912a91cf239c93d82b712094d8e11990b6a4f7239c15d88e7057224c447394e91232184c93d8245119e08a49c490d7017617f49b188e106da24e293dc8e7068a49ec47b94fb068e2412a7dc2b711cd53e69d98247116e503417154f782be02029cdc22b02964e6aa7ac36d29414f063af93c098ef091c1228c76924324ac4708521124153ce1a3835311b553c6114930aa9df035c8c554ed92120d3c478527b848e091419d833d04161d1c93d538b84524e2aa75c34b272153a6075862724f5539e32482c2a9cb042c06654e385820332a70c5d704d54ec6123855d0ace091417182bf1de23db49d882870c1a3f0aa67c75d0bfa1bea9d8cc9b18f650328f3c75d23cd06a60d494ce9d1b188415a472b8e56126c24f8e8a8e573a3425a8fc88e071d8c9d847018e061cac38054a98e8a1cf41ad94a9067d2ea61f2857d00620bbc9778ba90fb1537e19f833b0a9b17d441a43c58a9a0f12a6ecacd13f2148c56354db8b2a15d42e054d98d2e16baa6bc92709b62482804c4b3093a4022a6ac4af095a126480754d38a42149458454d1844608844ad54cf848e09143738342a99b088c11088c8a4f30e7c10880e501d2061c07e81829e8f1d9493c4d6d9ada3d241f28f46a997532c6c783eb1fd9532e1f283e31b2953262be83ae9ae735cc6c6533388ca11da152c6150549438e99990e28ffb1ff43e454c78e8e1c8aa62c3f11f2d4db63b7876d05850a9612582a4a6af1a6c18447bf81aa1efc9e2505386ba2d4a49bc0311a0d24a61af82c292471d1439141ef83de414a3bcc77900f92456113930a921b4d5c9b643a18e9a11921cfc3a1073d235681f8ea3093e40221cfc92911aa243449184db073e2452494c9371251235646a8928a9871264750545786ae515aa43d4870966126c7ef490d873e2432a51c22b03c624761048182921b2474a51890ca53f1d7c9d84937a53e24daa60c3bb22554ce63b28636873f02441cf48d59246137c46a529f89ba248a71ed3391c7a127472243a18742248c46a929f09d624daa5fc69b0d8152f67808f7d050a38b2a5dc6cf0ebe1bf2a5cc0bb14b952de84483aaa96b083c3ab485b807a160442d4b1d8fa2285242dcb1d10b552ce34d8304a963067419d409b822a46aa02bc09b00ad122e29d8539091503d60df822101e900460088841082d5166166830506061d14a2c526d8d3649b2683cd0700f952be3a2873b0d8152b627d8c2ea5df166c977533b813e179499d54ab8e8a1c8282ac34f20a9479e2fe91e6a95307fc1ca4d3b9a7e34ec69c43a5859a0b921cfc5d7073d0e861d083a5294f057c269529f8d324a7aa52c2090402079aa51c3a509d2139c26d88d5126e51e449446b38d663fe47c382871e111acea5186b31e5d528e14182911f3d1c9e0758726a94308ac0a581e6a93f0aec13e549d8332051c0f3549b845e0d9c0f3549983820baa8ddc22b23754a0e1159282a92f057c0c154958d121b0aa49c15d061216a43528c36a9230d2c8f34c458b521a6461b441388a2104a30ec61d18892a461d083cb152251daa47c5e70bd21d5a940d2db2501523639d866c9e4f3c9c78b548b896a2c5aa44c65f09294d0e3a6873f0d894d069a093431e3615bc78c46858cfe1a142b5544d8ede51325f0c76b17c1521e7e4849d1fa1521675484af1d45520e13e82790bea0cfa793c49b095a3c9c0918e6aa9033a9425b901897cf2f9c17142cb8caa0b2aa3fc5730b2a16faa3ecefd0d5a3c02a3dc16907b92c5e2c08b16a8f3057ca3bc69909a918c68418630a47b1a9491e54519fd2514471651318b2a44c2a3ac179249d48d60289234a8e716b43ee8260a8e3006c00a91f8a8df116c9e840b1816217dc13e53eba79a1252418d3eb106151b62ab8cc0a8d715842ac85d8a8d31614660546788b60f6209cc00d0271519634d9110a21b08a41a980bb2219518e87e80f68feb18543fa9084a8c30d2488048b78ede22daa2fc5d70645517625c8cc6a8b709a40c351638a82458a9efd15d05b143be329811521dd0cb619682d893a3291c4e843778b02331a07ec04127bd03de07b81f101f905561bb81550f795166104833ea8af1d7c0c9852314b951562228724a34f0d248808191234d4ab637092aca8a71b748435451851a3df294bc533252d4b4613c80a925a1513e34386c2a89b1a6c362512f844244ba99fc50b091d3a5699f8e94a897098c8e04b618b92173c2b548a7914e2d82707cdeb0506383a3cec79d017d5126a0f82e4a6374c6c4085447852a376aa0cd0bf23e20b929cbc5810aea3f329a5c57326954ce624d84b31ca54aae2af85570bb149ee1229396a4db174c8b94f938d360c1a167c2cf0605381e8b781e299a702440c24bfd9c0e3e4c78d82851c852dde5fe8cd316ee486493d4cd397fa02d4149926d242a334a806c45b1a2133ae830824e999704144a34c19a55612d424f900c9723089c1148944969b1a1ca0c4095847e02543ba47c38f863062454c5410a860fdca1847c38f8622a45cc8cca8f8722a466583df17222d343e18ceb07c609a402a4b9187be) (ReplayFast.packedGroup 6 0x4bf27c2cce111ed3b6e297819f1db53e0e2c1860c988701a462145cd8b9a171c2b54f818a4645c27b2c0bb223d3b6e11690749da303a40134e158e36197c8ef90b88b8b0004006813c8b8717142a285c2906f00b441b45a58b4a4e7a3d9c7b304a51a1613282b4873f0e7c34240fd873e03f25b0c39f16c1381e1cf94289c0b0e7c9f84425873e10926f7c39f28211a761cf869c834f0e7c0d34d31873e381a626c39f22dd31261cf93ac8c0f0e7c3034c1f873e4eda4efc39f277505261cf814892ef0e7c994493b873e4bd2496c39f252524361cf9290803f0e7c00f4907873e427a47fc39f259923f61cf8c1e91f70e7c62640e1873e038247cc39f239d23d61cf913e91e70e7c83148ef873e428a475c39f22f522ee1cf88ba91d30e7c83e48e5873e41ca471c39f20cd237e1cf905a91bb0e7c82c48db873e4172013c39f004d15ae1cf856a91af091c12190da91970a1c1498dee919337541468ebe918f3cfc1428dfe918b00dc6f348c38d3245ca460c20d29690e36114838c91731d7ca7548ad895e402242dc4a110b5212e3af94909017185499c43ab806e0eaa404c06b28e51ede2a0941c8dff039c95346ef8cce4cfa196c1290659185e36d927e8bff15f4a2e45df8b024d2a2d3c575166d15a63b79412859f05841674471814a46721c2c39f053a239c87442f786a2277a17ac38312ed09361f585de847312dc9ad41958b4e1eda008c24511ce0bd41378011032a19343248f89262611cc234843f257a3dfc7c083e312210656122801111ce0bd41378ed504863cec12680ef032a0324989846b08ea10f408692bd1efe35d47c0858100a234c2012c1972341004617a88e704de0bdc0778195048609140649377121a08e42358475085e10f495e935900220a3c2c08e09021a34ec1f2932e80230654008853323c6067c0d686eb0ad2091c01282451da23b6c76f884b092a3b7217bc2f5068e241415f824c85eb091c122801120ca23da126c011032a326c12642c98c2a435a0cac195048e09140089065053f239c13788f6849b239c0f7c29d0585065612382450022419447b8245032a0d341238f6504863cec01280191eda0bbc0f788ec832b0654008824d068e4d5446e424d848a091c7b282431e76009400c8f6d05de23640f7c2e321b605420cac023003203340ca81ef11c108e612293691dc507be1238243048a0d3479d8f651c0a02ec46494fd118a0bbc9d841958032008c0668247048a004483288e7053a0e0ca7994e7262500464738247004608e41228019283e0e1446b829f03de0b2417b80cd26ee0bd448288f709f21d7c461826f29f21b4440888131eca3b54702906f100a222401a915b23aa0ca437d88c111be07d408c819514b61064151824d1f06185c00842f7853e239c47b826f0582235c1c2855d0ace09143068f8b0bfa24c2164c55d0ace0b2412288d711ce0bdc13781ef070a507c14e93131f1602d406486ef058611cc234864d087e4af47c48f7f1f020f8c47f8cd711950bde14f88f683df0a7c47b81ef11ae239c122826f1f0e0bdc2208f8a85ef091446b88e704de3b541238f65035a0e142b4802526ee17fc0ee8e7d022611246248f7f268a3e120f7c29f11ae0e14a0f88e70046091400c82f711ba236c13786d12352238c0f794e326ed07be368875f292207bc8a242f7853e235c1c2941f11ce11c4478826f03220bda238c29f11ae0e1447382451926206440887b920de20148ea84710dfe0a349bb8287037e3c2422488f50fdb12d478146ff91ce0e14649881120de204c40291d508e2222440c87b904460a7c46b87ed0dfe231c8e947ed91ae0e14784828523a51bfe1c288d7228a1cc414f855d0ace0914160860d11f24c4c97e81050b6211246474471853e235c473855d0ace09148ad88f308e23e2c234860c88e30a7c1c28023048a00642fe937711f211c406642f7a3aa202c40488050f721fb445693c523ce2324483847122b6240214fc247048a0cec0ce81a9070a0a7c17ac2f511c10a7e12382450676067417b80b5053e0e143af818b11ae297447042f79172091c122833b033a235c2ae80230ace006406682c926250bd6291892a853f091c122833b0316067490981a911ae0e14a0f88e706f2008c1218019120623ac46e85390a460a7c46480cd299a02ec3df8df505ea385214fd41f048e091419d819d11ba0e140d489030a4614e490988eb067a1b2446b824311721114a7f88d7070a507c122829f1f1617f41608906853f507c47388d7070a0de4123829f0582241c3ae85fd0dfe3ea417b88ac9173235c2ae8567048a22e498948d7870a507c123824506aa0d64a7694b111b90e16a0f8247048a24241c2834706a623f4a5888e4870b091c12288e711ae09bc47e833b033a0e14468802500320b8c0a8808d2119235ea0f8909048e090c1228f3b1eca3db417788ef2a02436c49d831311ad0e16123838511de5404a24438591ce507c1228909070a23f41a3826f048e3d941218f3b05de3db21c2d41f121208a447380d501de0de412380230486091400c81a90676484c0ce892d031623bc06688e50a720d4c05d8df51c2a0bbc17a87810709226e474950111f50be6408906f10320de406a822911360be40fe48c38ebe4e4464988c285ef0bdc43851d3848e06fc380813123a5540612382432965))))) (q (q (q (ReplayFast.packedGroup 6 0x12640bc878f0b0a0854103818704321f0c2a0874f0a7e24946188b4d0a6a07745cc847f16f60a3c6514481a46a51d4262447f842a081c0c382190f8614fc3a7854118622d3429a814f28bd11e624c82190f861d2410a8541040e083c3a78b27030e05e423c8ba7126a11fc4928c3117f62d3416f833f132a126c240447f842a081c0c388f088f32c9c0168537093205e410a8207030e150423c8c13093e227c3d586c7246a11fc4dd42238446275249cd23b19c919ee438867a926b304c9218ba689fb2f0c27e8cdd17c6126c9218d1c89fb2f0c259849d09fa2ef2490c02f22ad14de10c87c307d210ec4904499842a1d042a082070e9e2ccc49a813102fe12641ef909d07d21b1429b8c828933081c10a8935026205fc5998bf5093200bc49c87930b2e11e46458115093e04f223cc7410a821d3c91d8478927300bc481924f16bd24d649a8bb28f1f015488d878f0cad24d610c87c317ea08543a08541040e1d3c0c38c310d82249463c82190f860a3c1488b73089a3262495c5cb0ad524a63c98597113d19ee33d8920924f175c618492187be141c02a853716820fbc65d450787be0fb4283478f8f1e240e0178c3892030adc13c48f7804209fa438c21908761f0a23fcc13098611fa42fc2ef25dd2076089813c8f231f8442487908ea705d401d8bcf10391b560ba8a728cf70fa41f08b3a8a6f15042a194308a0f0f9c2a0854319760fcc9138b3a8a0300eca5b813e898f130c4414489a7ae003c244447d8afe19ea111c6530caa304c94a8bee843311f410c84c709fe15046188091120508661118687043113fe10a8541040e061c61844c788fa2bca24cc17302ea2cca23ec499043248ec23e8219247616342588bcd00920c8c200843f085303645c542198e821d2428e82230e3e10bc10c42238852088c42f8af4844714fca6982230a3e2842111c53f29a6282a10cc21909fe088c92184af17c612ec26344ff89461284263c43d19b9088e68e84b9087a331210cc429043228043a487410a3a217c57a8723068a18242fd853f0a862b4c5748af109fe14043098223223a2a7a111c22310be2bd43a487410a3a1c8c1af8a7d0c122bc41a29187073b0adc5134223857a259a10cc7490e821474214885f15ea1c8c1a286090bf61d4c10c85410a6e14fc2a18b1506d20d8c5008ad315d22b945788a9f14fa064c3098cb104461d9436a91a725fa206440891a904da203c4388a270a0e131c1ce485f8852280429f8aec8f03035c3099126885323dc480923b085212c442f44298a7e10a43c08ae8885310a41b68af48f0324042148215040e50d43a782dd060e0d841b3851d041e23dc0f280c9068a150429b854312ce2a7c53e8ad315ca29644de822506e61d7c9c8819701ae055c3c0491b8072455a484c57d21ee47ba481c541266e13862708ae49203081c47b82150e8215043a7818308f123de214814b05c223c63a085410e9e11e63608c308853083c28e820703d214fc4848429087e10c465188f1195110a647b890908f21d241aa834f120613ec28f890114fa10a48dc49038e8214fc481490991ee1474103820f03ce490c0f48cab121210c4222891b0522304a484c7410a7e2c241aa8903a75e2aa2480c74119520d3c1aa8a7d20a62a7a23cc5410a7e2c0c584847915e923de28e8207041e07a43a4874128a923c627d84a115d10e7615a824b073923b63ca88368c3f1d3439f86230c3e233436048e1a952253c183873b29d1191e3b794e91f2518f6323863c91b3397c468c2851f45233e302860b183d233634486810ad5226e93a83d890bb05c487747858d5a0fb41d481bd904a208443a87870f0906a60de801106d2239c0d4829d100f11a416141bd837a24e23f5c2a30e6244f22b1c091053f052c0c241bd8352119c0d48469119e1bac14f8229044206f4482429f926215742b386eb0c1a1d744738247048a33842fe88ab22a233dc44a888b016a1e948379057210a01bc14293650ac63bb417786a92a020a7c44d47d98ba61b0a1ddc6db21e50dae34c86c085f30a3479b429f91ce0a7400880bb05860d7446c41efa0da1a648fd41bd85f224c20d4c1ef053e06a40de82f98022239c49c88e106ba3e1214fc1a9002207bc1b588e083df239c0de862b03dd06a646781bd0352088447380d5017603e43cf906f053e42120d4c1bd03520be447380d50c5600441a280bb23d60eec1ad890887770044473829d12510be6315801111ce0a7449488d0835306a40de82f911ce44a40de42f98eba00441a288e7119a1b3c29185fd22ed06f646783bb05f2239c008834511ee238405d81a90442453c49587a103261ed449081bc87770eec467461984de4c5c8ea43bb85f2239c48c88e104de088405d915b225a453a17cc2f9057e24c217cc8cf0022239c17c83bb127224641b288f704de4bb48ad840b0fd614c440391af12550eee008834511ce2404484836511e209bc976915b08161fac2988807235a240a17cc2f900220d14473890512321d7c66b9391103220443d2884520de217489590ad0056090c12388ed247a249c1dd92ef2a021f6449a879509ca493a17cc011068a239c1bc890512321d7c29e861919ae4e4440c881110262114837888922c2456c82c88f718ee06a4364892b051a21c48cd850105f1416613788e6a0130f847234fa98bfa) (ReplayFast.packedGroup 6 0x1ab47144f9983c20e2a7c9c33103920dba7c6c4b5096e12c480a4f858b4a0f6234fc6a30d3e15aa7a4cdb71af60a1c6b34eed9bde3b2e0d385189d9309fc759c56505b117ce2f982229d430a74473832b04ea23341734e0987e60f9c6a14d798bda15aa692cef31df612ec7314d1d866202b443d4d198662086a67bc70b0e26088a67ac311134926ae1ac89aa82ff080c1088aed02fd33966c28fbb07ca3ef24aec95d256d2cce0348b3294e336141f78fba93df27bc1a68a7099bb1abc7f84cd799ae3fb41f38fea99af0f841f68ff2998b46246928da507c636aa65dcf8d197653146bc4cbb87c60f946bd4cab983e1afa603d4cb180e3faa654ce7f02e23dba651cc770e8a1af264cc0a529be09e2645c0a30199292e52583111355320e5fd860c98ff3a4c2588fe298f3092c558821b11be192a63bc68718e31d9c3904c6f9fd23f8c25e8e929887082c10181e6987b1d1439d86be97c730f45f189e8987b0d541a989fa83af075c0e5821a987330e41aa8353140d30e6551835913d530b67628ecb09423b225dac78d0a8a2ed20b5c16b0435304e2ca8f48980f3fcc1f88d90980312fc58b4bfb983e11e23e1c03f128e467c46e87c297eb1c343a041bd8d5a12cc0de8c7497df13044414be386b22a4a2dfc5730b7d2f7e95d88fa979f45cc3618589183d2f366f486af1bd92f1e626821a9787048401340ff821203fc10d4a99953237ac2b78de8953315d42bd8e5a906723744194a47a28e0b9a4e8c0b3004d263e523898f13a1295654c830d14a92ef63a58518976715fc59b4ba7806a09225c5c4fb0a8e1524632859909052e06547830f14992d1646d84d290df17b492440af90a613ba055c0af015615b23d4cb450f5239241428f988f530a1c1498e088f23138c58145118a2223023becdef0a31154e19c8280827f04540d880330f221ea409f44898aee17741cd84fb0ca621bc2a9883b0efa12225bdc1a7084202ca5b9c76f0d812d7e6ed8efb0362398a5a2cde11e420a3476c4b419dbe379c1468f2e967706940d080269667133c8bc4b2786fe057410d40df81ca037c23b4b15a44a42fa0a4c38102be08ac0a4878b02fe02246264aed828a05341c248e1859a0d6c4704a9b8ce214943804a7391de297e1c282b494af0a9c05849d580ce018c10d49c787e22c5a4ddc4b112f5268e2b8905e932f470424948a58afa22924cac1c3043524e649c89951d6612e475049958942128c7544939a61e3ada49ac6dd06be1c8a494c0ad0435249634d86be923708bc0ce835d03c523ce34c86c491e323c40bc81731cc523c66ae81751a9923ae34688e90cb619742a048e9a71a1a3202ac0551885169602a85a48c7b015431e48a980aa4a02438c055291d20b602a93ea8f8701548dd47ad80aa4b423d5c05527bd1e3e02a943682070154081478980aa4c423abc0552739052602a81488e9f015496d474980aa4f323a0c055278d19ee02a93a08c970154821461b80aa4f4a2b6c0550f11150e02a8c708a830154325453f80aa457229bc05511e5141e02a91be89ff015447544fd80aa457a27ac0552081131602a882c83db01540f6448780aa430223cc05511d1111e02a856c8853015430d440d80aa1eb2004c0550011088e02a87568437015410d421984564e4a10ad217085618e2107cc1f0d81081e02a8c4307b1060602a82430e0a1c3430290c10ad5036e01a80331cc50366901868c80ab036c3a0874f041e0f840c084c300aa036491d86c12486111c20382150a82081c0c1909c81b3111c20380db074e150406c8bcd157613f426f933708f226ba06cc447080e036c1d38bc315750156262820f0302130c02a840d01b2494a02ac0db041e0f840c084c30852086402a8487185a1ab4111448781b6083c1f08b16843348ec10c8c12841f036c107805507da13d42438219180d13d65e3844684332c5c06d420f888e08643e185431a2213145c08441041e33d2262c21908861f0a243c0db074e13f424d8938841f111c2a18d110526301a0c0c541041e30c406d83e10a824cdc0b680db07c2111c10c87c30886101c02a857308520ea440f88250fbe214c44184f50302121a214c0db074e13f424d8bc3247610a2107c4c50a822b9406d83a704321f0c3a0874f09fa126c5e1923b179a249465586c5041e322a262c2190f860854103874f0a7e2d3429a84998296060a06dc87101b613f466e87410e9e31fc36086b115e512062cd886a81b708643e1887101b6110c5bd40dba47621c46628447042a15043a7854301b62ef406c8d111976130c16f830718de31fc1338c3d05de297a23cc2190f8614fc343929c841f1d0410382190f8624941ca87490a82083c23c848113460b7c343833f138e0d2c4cb44818a8213a42eb8ac488f31d0410382190f8624941ca82150a821d3c54d89bb05be0c341838a5681b721c491d8cc5088e15042a181311786036c6888cbb09864a2c63f81751375036e43884470a82015428380db1862024499b40db90e2015428380db0d52246c6004447888e19ec23c887117322cea223c74f0e82111c36084fe88ff00348d5444788fe14dc23c849902f21e3c10c87c3247600bc5cc8481089222a422384c5246a51d45a2829319e9131624c8479005e1e4c36385970f924c845ef889f1a311206662848112522ef223fc53708f2)) (q (ReplayFast.packedGroup 6 0x3c641499016a65f159499753c5a78a0f6a9f8c3851d19137e58184df139d4fae50484df12f94f7e2bf90369c1f4ddc70751a58fbe0f0a88ad1a522294f4e81b82931cb9127678e849d1e294f364f788baa78f1d7457a47ed8fda39929e2c6e90b4907663868705214507360ec81cd04354ce60d3851aa2e300440ed940ca0eb07540e4821aa01f1d348b849ef824a4ce24f2c9e513dd24e683a8939097a403a9ddc7510e861afa9cfc58910e21c14306531da73e2bc2577c65515dd1e9e288931c8be71e9c8e645ef8bde17ca7e9c76f06d53f369dd8fcd07c23f4a9ddc3e707da3f1a9cec03d27394ede398914499571d9c65553b58ece1c8a9d8c20308c9428e1bf90a293a331344e853ada45230c2935c33524d60b629d0c8cd2335469e17591a705cd4e7e4e584df15fd4b3601b92cca73b00d401c8dc8a7271a1c2f1538d86c208da9c0c74d0e8e19b447e40c78ece031a997c5590c1904d610f813505ef149417b5279890e15aa2d1c2670b4506f61f881bca39f00bc12441818c160602860c3e928e93d961a98f6490bb12ac42e4d31840649e202bc39900ad040e050810297bf004469842b1856243024aec2c112b9243631d8bde8d0b189c34246a58d4a2432370c6e1265d0b5e3b091ce82c3058416b51d182ba255249ac76b12691bfe01e91d082b7056c37f43ff87fe50829b4c40326dd4d962ac8494a6b7022c043808f0352009a243c24b090d1efe11087be95232a44040535986aa4ed2081c01b02054d561a994b891f34acc47c52a9a5524af275bc4ad1d6d3e367c694849d6f12cc75b507d85ce0cb4175500f894a41f4807534b87d23f1a67ac313061e2642532ca6519e94d164e7830d14cd29361868a58935f29344d7830d151d4cfe1cf86c0a67304a410d532f85aa0cf2270c4e115e54ca60a28182a2832bd453e834b153d0e263af91410711437e4be84e31411435646d84d4a0eb435483a90df12714c76283882ca0cf419c11153178ed21c92989c2e706c60b62063cc1f19561c1411140c18182031c01341a5834a1e2a527c6dd149d4c463a387248c0f181c651530f828e053c01343878ec60e1a981c14d028a009a945cc4d2515181e30392fd8d2e1af2243cab1090d4be62d290f6a5eb00440f481eb00823132979c3cb079a3bb25dec20d177935d61428d749bcf379c1448edea5db0a3c1418e0a827f129409f52db866e4522968ce2f1e060a147bf4f87841202cc46f491fa42a247a7b6c493115d38ce70e8ef1050a3db262acf871c660a147844b758b121a32453c8a71315247e5fb8b75050a31522ddc573123e16ea8aad15510cd05ae27a816aa59b00ec6de52958d4216ba93fc0b3189a06941b7525f9ede387c1428ef29f134a541489295050e3e226becd7d1ad1477601791dca24f076c8934d4f850e353a1eec06902be0f7279dd25f1d9d3afe75f828705223cea6bed27f1af94b0e7b68ef1050e3f0a463c8c71d9d4af61b782cd06854a9e01e947ea53b0a1c1498e0c85370d5414d4d5ba53a356c1458d5ea53b0a1c1488d74a52b4e04770529380124a9251fcbe3033a28fa893c2db224d383e9898e0f05120a3c771529185260a54782528b96760dba710cef505263882940c5550ac21a328e9d1d312ed2176016885ca4ff0a0c6cb409f813e4f5a75fcebf05163b0a93acf7b05063f0a92fcf3f05063d32929c8dd004e00240c152438bea09ea91ecd3d1aba0a4c6c6523b851e38aa915c29105263872913c2931f9d470e6f4828d1dc1380e9b28e03051a470a701cddb050e380a536c15f0d4d081e8a38a6d06fa16945368331040d2a569048cc5052638ea185c1690d4a0b341854a798b3e1a9a536c27b04f2157c9614a3f947e2a4c1a78a6c949f1da43904a3f86aa0d1c53c4987947e26cc4c3830f133919a633482e4947f28fc1868313149d286e50d915b15293ef60ba81791a9d34de69b8fbca42701249cc4d29815a34a22d1c23306f63c4c84685a2a3f7008413c51ef8992088a8f5c0ad04fd479e2c19176a3c7260c9798a2ea3a701140c251cf8eb62c328dfc57d0b024c7479b51bb8b0a1c243ab51af86861b8482c4eb79f1a3ada2d1c5a30c952ae62f680f11572307c38986c0a35b160c9dc93830e261c2c3ab51a7859a0dba8d0c6991699466e3a6873f0d81462637086e516c145ee2d093cea2e31d148b84d199a321eb27c8c6af1f2145e62f580b2a2ef21c430650eda1da1afc34d8260a28f17d48a351718bf21a7a8b7d22b1395431e37390c6a2c71abc772515f8ede23ca8aec38b014a0d8413c5147866609ea89fc7492169449e1a1836ea237155432549258ede249287bc05507b543ce11681e4a1df121c32550e982e63632860d25f040649c42af864aa15b15d48d550a38d3e088a84fc8cd0d7d38ee71d92f907e24c0a84dc561216938ee71d8e4107d6350283ec4bb127141d649c84bf21a925460978026928725644a1830d12a141ce2f486e10ad5419e8b186a10ad541963ad8f80a013402471d83e71c8140261f690089e23419478883e71e3141961f683e11e3d417e82f8a9ea0c7137c4b64a4b94962aca82fc9a509be2a9282ec51f155133d65228cf51559416e265821aa0b31b942b5479d812e1e72821c17902ea355a69bd09b02ea34da820ce450d5e39027f9c50721693ef684d8d3c9f47) (q (ReplayFast.packedGroup 6 0x4bb631c86db231e21ea94ad295141d01b61fd806ca0b74e944838c3f018a07a2520c313148141063098a249cb333844f14de798aa416c5e6cbcd1732410492f492da16e08043b5837b126a2c04377892d0f5531569768de718a9280e10482111405393658092b69b9b373472c84ab1c9929ce16a8a7294ff2c542f6929a945328a453f8afb19c22bda8b1d3511abd410666e828f20812f365e6947329fd07a662681e8a0e7096c15a4d159a2a08448d94fd1a86e088a4e8c2a704b227427c1c5eb1f053e1e8238fd0860f3e1c1834e339c660a3ca2f4cdd99ba3fb25e6cbcd22c60a248398f0ea2c7458c77055438e4e0b0a9a6c4b326991e162b884b30f094ae62f692b92291133e267821aaa8323dc111553f95422bdc4b48ad513ce4e2aa9ec26b2a77095c16155399c3e2c5c6ed52eda5da3152a9bc257238154d635789a2aa331cf4a8c553387f61192839c6af1e1536b68398340915b22b46d6553184ca54be02f82608d3f057434f892c9fc33f943568fe0aa5b09948e054eba9d6061a317c7610c5d54ae49d8186aa531004135419b833602caa93c12316893c9e2568f26aa431a6494651b783a2071427a4af9802e46da2efcaf90bbe3c742b88f18982b30540d88ba2aa3b08bc97a54d5834e5442a63d2c714d243523d3c5070f4d4f2e169935a8d3b1a748c953c9a2f602049dc536180ca03b297bc7050e1a1d5a3e2c7c500f94a5697b8b0ea3df184c4b1505b95e6283c2928b0e8a171d242854d4d806200ec6a6502d892640a41744aeb81d209820e3c1c727f12b4685d92310ac21df24b2cad112ca2a749c58aeaa00b13ac4c14ed181ca3b42580c73f298d248e4f787aa8ddf1cf449144e189c2139c26d8b00842f0f3c94a41d38dde085c97c850d0f11071e0e981c70435142e864850b23de40a27a9c21b140702cc46d46aba00a1aac7a947a78f4e1d34264913e8f4f21c49b0913f0f4e416a4fec8e30e45252650189eb12924e2c4fe5025835e395257cc5df0afe15d480c496b95462be456b938b12d536c66d8951d204940a63a490baa01740b4805433da9aa0cf2812d3cb1e39402e80584a3203136c679893c91e2d367e8199011094e4092456cdb11b3e128c6d346678e7a548219dd225217e0cea19ec8ad202a126c814433b867a0cec33391deaa4b067c28a505da0ba2abaa91ca110a3e282a999c42f266529ce1698a72aa431d143a69066aa3f138499b551d89721284795551b9e0e4d7476a4de39bc630bc6eb55198e8a1d343a89066962b2c5490b55178b4a15aaa8acf091cca06c46ee5513940202ec4b348f78bea0cdc47b87aaaa2337bc28d4d07806201446834b8197022b2a10bc20b042e4be2a87c64d04d5543629a8938aa171ac435a8e5caa135424557835913d954261aa835314210c3e54f8a59061e2bca246cc9d091a15aaa83d2170dce42faa82c8e30e4152d634f9110a18f0dbc16d90c6925302a4494417f82fe0ad2a15cb771732045a68fc0171a3d49c69388d189357032c06288dc93031d3c8c2493d927a45124bcc9ab130225e24d5c35313552176357857110b93a561ed90f7003606aa662ccc519760a1c9044c138d2e52d2549d0b51d29078e0f3844303c51bd62c98c128de71bcc7f486f51fc5294654989b5061a29429b5c75f28554d169a28aae9afb2abc1a38a8a93030d544c04d5b9ab635f23d9c0b1089d19a6334925487871ecc1e150fd8176276617a89d912f20c444f84cbfa6d63f9a1c6c38d21fa32fa7c3c2111f0d16fe15d80b0878b0eb41e285beaa0708844a252f78a462c1a961d2f71f9d49d67e58b991df541a68349275258553fe7788b991f7553f6239930ca6274c4c17554fb8e92123aa7cc741280d4d2e4b3896d09ba25ca92ac2e524aa0baa6c4cd892696361a99ad3351575437e86f89f8a9e703b400447fd863a1ff4124497f92fe38a2266c4cd1fe50f569e883d4938b47044e254ed87e6366aa75c3dd08111dc61198771072953a65998464a9cf08cc4bb54e38b421192a66c24524762332a65c205298b084c0c344c5848a0114052921911ba1312a61c391228e088a840c20321013b762d090f69bcb3b746f2828d1e5152e613b82b4a72b189c39380eb272952de2a1856a87ab47041ea8c5f0b520c22a48c627292109060898240a96b1a641ed54b1860a2ccc181549181d60ad29f8c27527e1523e26894fb09a5521611185a50d4d4fe600993f89dcb1a7c18242f99bda0be47724079806201e293ac28b05223b4a91dc5f10bea111a55cc997242d04761228ab881ff4a94963811f023a03fc8c25069a4ea3bfa70ed0691c3a48ec77f547598ee1d145a649b1936217f44da504f87220e3c8a38b652582413c11183011a3151ce6ed945f85123b4aa2ec5fd2639511e02493a6a45717f456640af904a1ab405750699c3a48aca23467d89b626f233bc67d0a9219da3e2c7c5027511668e6906908b151562fe875d1f01512640b889128413e8e7d18e2c9087116406b8842a86f0aac96954298a4625ba6c4c3ef07c23622a0fd41f181950862fe8632a83f1cc4a67541d8bfa30d2a09c76f16a5387670e8ef105263f0a11ac2350ede0e521a4ca01153e0d2453e5315934e2c2a81fca9f29a627b27c6c0712601235681f88d50962530a75bceb71f19396e1478e5a9ff74c547fd54119c82) (ReplayFast.packedGroup 6 0x1c745e692151f4e1c6438e82451ada33dc4cf88cf1272119ca8f499f9f4e347438e90d90e261c2c2f69215048a35b467b90a31fe6233c4cf80210e4e1f9a5e6c627179a11ac1614ff38e92419c24b4fa788d203c24cbc99716293e9632491fe9edb12cc58b4e7f80b603b26d4c3cf09ad35d61f78d748f8b00b43e24949850a39fa49ec96512d624f44a44d7587c236a255ecabd151a2ad49c5895e927b256429186cf127927964f289e69a7734ec8b1828f1ae924ee6b1893b1acd38c6853844e80f701ec8588bd49c231cf4a4648a3909212122fac27d04f217d44514dad8bea09f24f2c5b913c90936260824c9aff2e646af4ac1951e0d4c4fc4ab3a70603c46d64a138de22b024f8ca1315660d644f84d6d8e261c2c302906699cb0084169887a98bf41941f990e2972302349864b4d811a11d4986424d8f52419412690e293c30fa480f493b87d23c7a460c61727061df206cc4c90b52198c353408d811a0a7c06c45ab82b24ca2118c29d11ce5364a3988cc823b3db417340d9821a036411894c481b30434085818501b24d44118906b211a04741fd9330823b036415e82310572061c8468185058211d408e82df26320534a9f88c11722278208ec46b08ea036411882b90b62061c83581850582053408e801105ca124c2d58583088210bc19e893b01e24b6c9da951e8b5708c483582bd169a16ac5c8cd3312170a443e9411d830a0534235847501b216c4118906b211a42040c382c1068a2d342c191ad088210bc08e94af127614643c4833d29ae242a5a6c2bd04620ae483582c1169a34cc3e9828720e2136c7088afe969b0b045c848c1830a08c417082df04ca41ac4608d330fa633946b68d7f17724c8417787c7052641849778e309183004499b85c9119a48ec70745aba66e1586a3a8be281b3042c0c28231030e0574835908d057211d42b080d908d6317a2b0c2312236503a06cc47504620ae40c3815d20d6423484082c104d6192c2b085ab1fe603642209383169a060419e951e81b309ac2af82310572061c0ae908d030a230417082df01b2425467e8fa481b315842aa826b01b23e965b28e0e918308c483586c3118113862709336893b4d3424e43db8b4a0f6a54ac3ef07da359a460ca95266d01e602880788aa702b446085f50aa535fe7d28d7f07ca3e9aaaac49305cd554e2b29312a37f0df41b7925c831346fc0c455519e2e0a1c7c7554f8d0e182caa24243848601ac013554d9eee3bec1438fe2a2031634a074dad802236b2838ca9f15a62bc45008a2720e24402aa5c58305820ae42e4890d1905345e68b8293181d552614a8d5ea23b184c88e4a75a1c62ff41f890649443288453a8abd19c22b02aa3c2dd235d551600888e327693b2605689ef066a3b22974d2e913d91366a8c84d8a2fb1d0c8be49e193c242e45f155419b4a0a1c6bb407980f200c4932507780620ec483b8076aa7f00442c482df085e24ec95c80f09c771ea41f08bfc97232e445644cbba41232ec1428e3aaa0735841f98f18a5c7441c15a949125c54e7e3a2873b273d446e88d826aa7bf419487183eb0f514cc676e8a61a20e09aa4eeca6713ba148c5304a1386aa0d4c5094eb386563acc92446738ae219ca94ec5750ae215bc79b51c3852a37a2832d33120ca470a6b1c3f307ce358a832d29d26613dfe124932127bd069690f81a5242d2e464fc8a2317222a3a708caa5141228ac5c8c61521e92a865c88aa1044a256a10fc21f2a052a8e1438e1095432e444d24a9d850e3dfa4f5c573075125665508aa312b22a7483289eaaa7b0d548a2551790e2545aa91c0a101d94a9668f92a4933f1d24a4246a38d461e3a4c4c989133d02ce846908101652b6629d853d15b14a661089298aa030e7c60f878e890f121c13051d9825e07fc0c14acf8d6a2b3a805c49b1cd131363ad86f892a331344a840f3845247640794d9fa016367a576c20304222bb40c14be797ce0baaa7fc441085e14525e7c645179d28ee08a84a5147553ce50184d289bb137450454b98f2a003403e5139a2723b12935c5d70d85427e96394f302a12956a80909e9483290452a47818eba1e028e7c0ad24d546c62bf91cea2b303148d8462386ba456210bc623042d4efe3af93bea8e7038ca5c4be186be2f82158c20b05611a160758684a6a31004a234bc3848e2f0a6bcc2451af124c60d482c11261245e0d482c1122d49fe00d927e8f8706a43e151138442444a3dfc3790f7d46ee38891baa13f1a6c84f4c79848631e2244c4a3091123ae2c288ea8ea712d43a946d5896a1b52703c5891c0d181e0088606a0b7548c5005049940247245744de7a86e55025e6d149126a03c24e8c583125524b6222843d08820f7c0d489d1056e0bac1728121125a4cbc5e692c70fce379c1fd8c3118e62c54a474bcda75e08bc8ac873d20b649524e8c2c308820b944e885830b960fec1328bcd0c0a1bbc94d84d118612f3672682eb05ca048499780f126fe0ad4105834128be0b624e8c2e50586111421e846708820f7c2fd81a913a24d24045826b2a7a096c1538b15067a4124302860b0ad61b845e6953ea0934cbc92a922526a1274617582e502420b0c222842f088206a49d290492096274413583fd26b6066c13994730dde135c6185473a65e4954a2fd53718614d4662a8bcd252924b6302860b1259)))) (q (q (ReplayFast.packedGroup 6 0x318c3aa85d324891d561708c6304260814a2d801104261d543a1820d0ea230c43db84d522f6501c8f8933d1c0e45f2631cc6308e64912631cab1049609ac8808c63016a50aa631cb77016a045c90c83ed18c6041c7d282871a551bce3798fc51f7e1bc47e14099897600ec04c46038b12180c97b463b8eaa1cfc3a6863b23cd26c604682c113614dd61348184a6a308ac0a58183269a46f2395cfcd0e562aea9a6c08d035226aa99fc08d035213fc4bb5337811a42040548e7ea6630b0c994c2a704d54c461559374a5eb08241068d18899f133c1114df5a5ea0a4c1488df4834f069c24a52f59e9a0a3c6ff528b8caa1ab42598908a44f50bc4db40c7a686031a911c6150bfa4152182c2db0609462e2b588ef28e5440e51b8e0e9f731dbca5f48998ca6226261bc687186e328a7dbcb611879199e33384d09f63080c10881829f57182489348a5804200541398a5e897f12fc4524eef9012441a4bdc18512f5386e03083f90125360e7778e1b0f9e209c8c58fb1175a3eac1f78d829f57386c3e788271dde462c7d88bad04d20fb47db4e8787de48d270dceef1d0e386c1498fb9087a488a7b5c179126d3a1e777810b087e3ec42c091031f5611147dc82871ed602945ec8b371d0d488e50a8fb0a2073bbc1489102a3173bbc21f8e1b052610f47dc4143811a050c68f5103888a3ee22f0c5e1027536e68818db907da369a881c3ef07e6406284cd06707b54126a3194f0a017509c6184f5380221d9c2e485cf2a0934de55080f89a3b19fc5b04c498e7a52aa61bc01118911ade3b186b694c34b8c393425984b20b0a4b5d5512025259679e82871ea1208e16183a1855a09aa19bc71f066e0e822aec82307610e8661e871e866f1b6436b8b6085a715fc911824881db0844a7440e98c9203b45c884770b12160c22283a10aba2e4432480ed08ee10bc1d082c30e4e03ac8ff860b01d216242ac85552016098c61b949123820b4c680809310f60104a4c42d381120b4c68e856d148d0b4e92a82e505a60cdc45d455d85861b0c2ae826b04b20a9c986908d030a440c9814959986e29821d0c3a101da16242c188e48b17135c269873d0e8a146441643a1856e19245c891ff0b061554119858b04d63c4c1d0458b8c922e448ff80ed0c1611042c480e90b1602240418965046619240768b91085e182c23b844101d2162c2c4855d0b563b4423287471d9625624b2c23308ee15742aa8c3708c2057c3c58183023e069c4acc559092a0cf45788a0115ea2ba4a2a8966927b01040c140ed8c1603b210ec4cd0435050611080bb213103b63248467085e110407683810b12160c36180e9172211142c5855d0ab217ec69b821d125a0d140a0840904d60adca9b83cd054e0ab411b918b0c72256402590c9127925669458f5282832e44076829d056e098c0a0421d8122057c361906d030e0614a9b821d231618e4864833d187225944ac896b2092450a8c5c36f24a934de233858b0b0634dc048877b08113e9e9a580bb140134de3248467085e110407685890b061b0c0748b910b1615642fd892d056e34da6bbc2851ef134de1a2836f0c72123c49ec33d12792776587918b141d21be9479295062227723d3d47d0d6a1ac479a40ed8c922e4416185890b061b0c2aa858b1f4e24b41c791ff08ce10bc07484450aba03b41fe80870116427c3d38c3105ce21bc85f94f28f4f10bc22085890aba069ca7f8ecb05ce541c639849281db19245c882c30b12160c36185550b163e9c4968391071e47fc233844107be03a4222840904d6313c875806b0fba1ca443787a701da4b1c75b89bd11e234dc5cc8285195332a46bb4fa781223c4ca98826a972311d45c84cbb85fe09825c8c5890b061b0c5c84a21a16a0cf2074c5890b0603a4046847511cb1b0c98643a1a11a192a074c5890b0619247d38445088203a415b86230aae09ec361855d0742119c8ac930d244e08621d0c22f08ee021c1b392f481d319247d38c9b088a1104311842f045e0dec2c485830d86162c2ab855504d60adc45080e908ee53ac1b3892c81d315742ac846722b2239465d80e90742067c28c952503ca1cec3a390288743123c19e8a2081d315742aa8c7304c2004c07483a125192396883846107a22394983c14f00954b6e9ca82c29f4f19242c4855d0aaa111421782c3053a3e9c1318141201611dc39380eb292230dc0a480931a02053ca4c887a8283192422085890b061b0c2c585fb07be119c1fe8091125a0d140a08a65259b470461846aba7162b4a0a0d275258a30c485781410982184c56984af095a1aaa7d3c42f088216242c186c30b1615742aa85fb04d60a9c1578259055a095c7d383df08ce102482683b902922994a5e9275258a42bc25792cc9f4f09ac12c855d1f4e052498652cd8eca2b4c22c8966a017021c8055227810623d2805c0610e4e11da78acf15096a402a78acf15093e399a301c7690b0a1c14301863b17ea52da52ad18914a9154e1ea8c7286731eb419c85530be233f28b1c3fb20fd3f462ca84889b833bcc9138e1e98e346747e84c49989231c26decdc11ba20a1c6de511ba73a4b32405d2fb1015428e3b388cf0c0a4cfa838c08d05824c1a474c58511d13fce39f93109f4f11dc2328bfba3fa29825e6c58317f64ee24cfc5a107f6519a49cc4bb24711c767d386490e32) (ReplayFast.packedGroup 6 0x2541098ab1049609ac1db855924160dec8df420588260b1c04a82131562092c13583b724161d0c3a5804327321c7c2ac8205041a0dec0f291be894f1f3443a8898882710fc04a4213812a2924209921d085611ac21e820d0a96129c87987930f1a023407782c704261d4426a90df286230545df82931a2e130c6908bdb1a062e8c24f8b8a8f27487c2a580950b0e0b1c3c9478d8a96292404a8587058e1e345c3921f0f270c8c2158017177a52244c4478d94921e342538b5a8f1b29242a58b8d08262c6490e80ef156200b43c684a516e2346c0b887930b2e04f24c4c4a705cd1e36089811516de487c5c3454b88760252253c2c7288e0252225c171036204ea209d1f301290e06520898913710dfe2bd8454858f11cc23a91fe822f020c0448026812b025408b82c71316112c5ca42c7812a045c60d84a7012a1e3408b837f169d045e08b8381022e2fc4163829319290b1e08b878d0825045e08b8b77006e2b3c5584117956216545bb854b058e045c4c5803d10ce112c3e38b9f16de418417791ce914f15cc8c0478d812a01bc90044a7852634aa209c37f165d0e064c5844b16e10dfe0868fa486fb2be40a842c7a622229a04ac41316ee2ac41bf837b17e209a459180952996235c1f7878d130e1f7c83083fb18064bbc26382ef24cd02561c085d7082609a45918bf1012a2fdc5bb8b2b006e0b1c1be837b0d0e05e41f78993133a0d2c4da42c78d5230a4172925d0afa487c3288c0f094e0b1a595c117082702549958413114e152c172491f822604da209d32b012a0a4c147891f19650e06046921c812b02545bb8269243a03bc1c08b2308260b846144413956201442be83ef1a150e0690e80ef04d24cac5bb8ab116560e041498bab16a90e0693b8b7715621d0c1028381114e2e7c5b8854b17362c645b791b1265a0a1c1778ba90f8e0f7c5b58b8314b62df43f085dd001e104c1034b2b84d24cac90e80ef16ee084c102838117ea110459588a7173e2e3425c923896572ac41428b2b17570fbc861409596ee2ac41098205070209a44c580950b020a4c142921d01de2e8c5fa844117562cac6298c6100a205c425d907697472ac45aa8bdb192a01440b891dc812b09a45bb8ab117462c8c5f8805102e202543db8c22812b2ac41348b2300a22fc45d1926913164cac93b8b77072e084c102838117ea48745f480ef012a1e3468d532b816a4c46225898a8ba744049dd85d29ba31abc5ea4a9d953a0a441418e84953b39bc1458e60836b2a7499541b383663a746e881b51d6942c60d88db2934701441f986ad27aa42c44d15025875e20843c3882510ea19e42a790a4836740940d981af1cad409671b81b11ff138d681281b3036238d2812d0251fed01ee1f5805300f512061cc8480a5ef01441f88d0a9daf0a447364a9d9dae0a4454e4ed79dae0a2c7814f2ba5823caa845cc0d0bfa1d7484552f59a7255246b452ed81621eb492192c101da088a95cd54f2725473e52d800d04a9462e2c983e70b811c962b588e310e21c9288dc0391766481ca5c87ce96f7008c5bd495d8e32257288cc02323153a1e10592f48be317c498848d780623a1a34fc8d70d3d29860758a6091ef1cec47b44cd84021332262c08d0989040e22581028a6f112c29b4dad9b5a4462206c44b0819386e0218e1a81db1d340764da986be514a350c6a11b51109e1d3911a81cb039421341298252473a878c5ed21e14ace310947283030b040c040cd808a03344cac1cf0896265293fc381279949c600a927e878b15bc1e24a73848e29ca183d2b3060d488ea0694c69e570deca614b7b80362dea738c52d25d9394e32293c89303112c4c048f78e8e23da266c211099903fe22580fe83b316240ec4dcd925209f20f4c011045607a2495c5d11255372e6e68dcb1ab212947294dcb894612f46e54e69a69e39a473884a51e5539a625184bd1cd148563858668a407182c3ab8543214533960108ce5240621ea8a4c0e901e12e4639694dc83032e4407892150572452436e8181011a11d422093b5261948562f682bd1a52060404682b904fa452492480150042480c1b08151148d2fd62f6921524e10606086818092bb48545fa866105564ae20c0cae30b1217b41228181287e4854382870d0a8615ac33082b9257106064ae858901e248545fa818104d525762c4895c9aef1d7491146299bd23b8414493708bcf179c31445a99aee3bf21ecc4d509a616a41ec52e3a92a0c8a957cacb0ec62a3a922c029019a40ea7bec2871ef9486617591e7a606466275ec5890c193aa684a93430bf1374e1739499242d2b3e2ca8ace9ab33af46e98ea907de0fb46ac4ebd9ce2374c5cc8ea89ba739c421e8ebd087e0a4c6e948b18d6a05e44584ebb968a30c26accd5904d23aea8bec49305de360a893c42d0e4d411e00a80a729a93f6e105820303c90f5e883949107ae4b8a7e2d0131b660f9480e4fbfa55e538c2ec416582ca0c0a7d5c983139e33844cc4a3995120c4451c4f879f563e1c7f24fab9f563f6c2538fca9f57411c2518fc898c74e2456947b787de15e449b475583ba178a2e9c2130ea230c498683f909ad112e92280b50eaa174c225854a8ba71d5490c85d30e9608341bd8fab05c91d563aa80b50f6e10fc2a547b78ba60b923aad2190ba61d2c3a1820d06f6449c221871e8ba7)) (q (ReplayFast.packedGroup 6 0x12e4375803701d202bc67f864301e20a1462e40af8a7602ba5b6c53927cd152e40f88250fc22194a00854b16da1bac07848638a7217fc25c886297434fa43ea8cc696b315f4812483f907e47da057c3ed015e53222a5c5390a4d14a61f191f686ef30ac2948d3506ee2d6421e8cdb085e34242228ba107de152a1bbc5291a6a4da466d8c2b18d2342422084451a4e2e849f487e1103e12b41bb4c698a5210bc69a454b8b02500a294cc2b18d214a43e387e127da152a1f2c53d0a76014c1f283c08a53042c2bd8529008a2cdc6ac4c6985262e822a5c4311a1114a629e8539050e0a442188c69196e34241c5843f03b63e642ee81ad19b6349c207854b0a5129b613d8f2b0f12157c2b2815d14d91af646786bc98c31bc4257847c9887310c3a541e7833a0d740f34c538d5e4552623c229271d30a6148828323691d2e04681a90112020c3a54c23811a06a423080610e95306e992807c982b30541f68d74982b30541f483e71b453056a769000981f51249e04c0396c2425249ec15f04561d2c49e906a97ef0244a704bf5887e1022526ca4d13792fc66fa8dd497d31c6400886028b5f459c2d7872497bf0abc161423984723abc6ac4bdba1fa24fa5e6cdbd051a0a4c7304bc790ce3dfa5dfceb91cda0a4c6e74bbd9dee3be427d8efa97532ea41614bab9aae42c46a44ba98c4a41ca5d1cd150585025604a92028e4b02543924b9f812a4bb2267c095099d2e6e04a933e818f02540634603812a180a055c09501552e5604a91b6843b025410e4339812a0ce2494c09512512e3604a90988b1702542c54667812a199a5c5c095209d2e1e04a8c70970702546b64b7d812a2f321edc09507b52dde04a954a96e302547644b6f812a545a5b5c095213d2d6e04a8de683a702540e94b55812a40a20e3c095038d2d3e04a902c8a1702542854923812a248a59ec09529f52cbe04a94f89657025474a41d7812a075a47bc09511ed133604a84cc964702549e24b19812a5212567c095227d2ac604a8edc951b0254a664a51812a48ea4f7c09513dd073604a81cc949302548bb4a41812a4e7a4fac09520e917be04a85ee93ab025467b49c3812a419a4dcc0951a3105ae04a816a936b025497c499d812a494a4c9c0952375262e04a90f692bf02548d6490b812a3e12475c09521dd22a604a8c82905b02544ea47ad812a23aa02ac09500a9169604a85a48c7b025431e47ab812a22a23c5c09510591e2604a87ac8eaf02543d5474f812a1e223a4c0950ead1d0604a874e8cfb02543a4467b812a1d02325c0950cf517d604a864a8bab02543c5456d812a15b22a1c0950a8514fe04a853e8a0f025428344ff812a13fa27ac09509e907b604a81ec88f3025423c4447812a111a004c0950011088e04a82228437025410d4541a66a150427484e315c9150633e89c2874b257c05d89f4856310643934129812a070c98781cf00a9019e2a08499014a1754994826b04f2264c1d28067106a157c07f810902520b8a033c095093215042ea9329014a09e441a855f04d6264c1d28c4f087e09844c5801d00ce0204939953105621f9c9d985f503ae0b7c395899d121648224ceca5106aa23545464993906a157c05282790a9a50dc19883610212186c085936c82130254130864b0212423a4c5c26b074a2b9ca988261189e019c04093348bab15040528a43265209f22a0c095048a150491d86bb16c21d0415588348a830254a03865d0cb617542a088e88bab501c2c28a430932175404a8bd3255a4afc0ff820b25262f9a2eac0950baa501c32d865d148602945e9827d05560d6c3b98222886f14d421b93389313416c8e494d315d122668098b991e5d12661228899045626ac24c4899811a0294866919f030921c601f91d28a9712ec2a5480787c61ea23d9d2110f650a0604a892905011e4e0ae946521ce1e4c11988b705b64df23c9d26d28ca0234a9d462d812a08ac3a7862c8c4318849d0478d8d061a2c2b54751812a24a4929474b812a08ac5e34743861a0e2238fc4b3096a3562316c22b17bd0e7e04a85830d761ae42e48871073e45da2e9c49b162d1396aa3836e86370c6c1f483e11b1d0c6e7f583ef1b2103e673280f91d2e104c74e843f0526371a07cc0f91aa6098c07c8d5306361394732803d1ce6104c74e85791d120eb42098e9d0af220843c3913089cb03e46a983ed063709a474d40f99cca00c42098e9d0af2174c74d83f105260a1c73e886d103e20a441087df20c21e0c3cb878709ca3a6418d8e73254e4bdc623890301aa4214112912d01f10c6e2098e9d054e313c1768e8902f21ad49ed831b00fa01fc31680d3223d174e1f784131d3a15e4744817904ca341c739454b89723562209ce650a960f7c2098b991d2d104e20993691aa5152e2098d5326de3a5c7328b991d2e152c1f68e9a882710f42a58e9b1d2e0fc420944e5a41a2cf42728bd48a9710f413482651d2e354c73983ef1cca16046a98051126e05e474444139cca2eb441487d10cad0e96008869b28b20e944a7825f0d121a0482c437b88d6201a163c2c706f63c3c1498ffc86f70a3c14a8f36858f37b472f82911c71084e04a8dcc840b020c0448b3a80db101c0364095812a10ec102420d8d5e3562102c213058e0254558824b0e961d0c135804324164e6438f8205041a052c2e9420d858e) (q (ReplayFast.packedGroup 6 0x23320fdc37717fe325423d8cd4835f162438686050e0a2e3207dc55d08ce0ddc28488310aba06bc5dd853d0a7207cc0fd872f15b6067c41e89630a5e07ac94181e5068a26dc1178a97272220643d2817301f520f628488310aba14f45dd808d011e26dc0b98b38835f2eec29e846713fe02bc0d781b10a7a3324650871b15c21104239847510a1157629d8ac50a1220c45dd83770aba219466481b1107921962ae80af106214245dd837713f206bc650871b159a14f455b844108d211ac428cb6d19a915769fb88310a1231441bb80af0a7a14e45638ab71222319c0cf86a10b121572350c6a1084920c628480af0a7a14e429d858d1062214428e842b10ca2b1c55b8ac51222319c0cf842511fa07941e793b090cb147462881eb015e0fd4432846715b121962c684d301020db4910485188762142431c6672872290a428c377182e10f41498d2290630ddc21e843b106220f40d8883f99b6348a41ec53d13f2119c4ff4831887a15de5ee8293174911ee057828f050a11ea284c0af06ee14242a58bff05260a3c1428cd508f7328423d8c588a970fd488045098a1232e421e8cf305263012284c5090a9619642bb8c6919a919661e3885110c515de2848c948a9714242a5855d992a33522a5c509199e31a48fb4509815e10f4880842b0802100c245882f10764fa468a8d04891747dc4288b5086ef02bc1bb8b5d09162de421e9101173a10ac1ef83f508022e145bf8b970aee4fb2245c50916c600f4245855d171d122e5b1850909162dfc2a58b168a1312b45c7849b171220c442087d10cb1122e1bb8b5d015e122c417883b107a12b424d8b8f0a122e2241ec48b0fbe207c1f086ff16c5122e1f083c707ca47dc5b3848b1635152e25683ed07de2e5c58d8cf70a9520c61bb8b5d015e142632f8509170a4fb42208b9c8cb328545b1448b84ce2e5a08dc6590236122a321c3ed0ae60eba1bbc865171e14ec258883116f200ec1bb8b970ae60fb41d7883f104a2dfc42984f102e62c6c1fe8aba86ef21945c784b10c86101c1fd83768c8709a44188b7910ca2e3c2588b1b07de2aea2a5c0af0b0a40345c28b6311262c4c5ce86430a9520c64328b8f096202bc29d922f0b1a2c6c418817316fe0fd42158323170a10f40098abb173a0fcc9f68b97107a168483f885308d2498c279486590ca10ec5bc4865896a10ec5bc803b0ab920fe41f89ac8abb11042168b9d11262e12293c5e9088d0dde58d883116fd02be4f5855d015e149c4328b9d06ee10ec2158b8f27f62e124f5c8650aba02bc1bb843b095e2e3a432c43f0ab920c629d817307d220c4428c53d0a764f722aec37713d6157442884af19912146638855d90a227ac1bb88650afa00c42ae83b110521f448d8455d8a4e0ddc60b855d184921961bb852719aa27ac66493fb197a02bc2188b7890a327ac057852706ee21445bc8cd5199221949fd84311979219642889eb156a3322428c37709662142430c05d00b62652428ccb713d6149c4288d23182e00f4449843119f52146293885124723092428c3770afa4fbc2ae885110c2219401e87e1104a4fb41d483e1183a2c94605900d180932de1bb89eb015e2e3c25c8cb719ef00f45b1455d8afa157265bc3770afa02bc2938b9d171e15762ae93ee98bb029c0528c5c974300c401d8b1e9127224c9f649eb815e149c221842d173a2de45c293ed0fc2207c63889ea8aef501441c40af996e340c1bb80af19ee10b42bb8ba11a2933de01b8577076233dc4124d03815e340c685842b1a2b0a4c6054d0b9a0632f465b94150832502a681ccb706ee02bc29e8c09107a21949f78d03199214f429c8ad315d211a42968af11a1317f457a4d03887614f4604883d19ef21949f78cda996f02bc55a8cb719b70a4c60b4cb7815e0ddc259843b192932ce5a482691a25325e29c853b160614b457e43c78a7a14ec1e34b6d8bfa02ec4b84ab5895e0dda3bfc0970a7a14e49f18b6c815f149c0578cd50efe149c1bb84af192d1dfe29380af19aa10ac682877f0b0e34b46128cb3156a1f1a659c03510cd1dfe04b8527015e33543bf853d0a72104441e8865281e2f745b68c978876348a55ac7e127d102be3bf852706ee15f401b84b3015e2e846968d05192e2ad46794c978a4e0ddc259853b07c25324412885309de1ac464b4ab58a7a403422d8b5707de2ad23bfccb307be149c1bb877f19aa0fd42008cf31a5a47dc2b886ad0fbe21dc8c5477f99660f7c29e853b0efe31f464a8401080633bc5a88053078220bc41d8c09085633fa64ac29317fd31f61fa83fb199d1dfe65983df06ee14f429d86ad0efe0fd41fe8b39192a12bc664842d197a302441e885309ee05e463e477f86ee32cc35683df0a7a14ec3bf8cb9196e13bc42787e1181210ac66f4cb786ee12bc21d8ce88eff1ab42bb83df23ee164c3bf4cb386ee12cc64ac53d1907119c5694c7189660dda057c4b3015d19ce375867298d320bc41d842f27d232f262ecc591857500465e48639876099c59c452790c610f4222837701d21104293857d09662e845c78851172e190c2a589eb96262d8a428c53b0d5a0fb4277885113d5149e074853916f2332425793e9108220f43e888650a4e1bac5ff80351856219c6674c2b8c8603c41428c5890c710f4217844506ee2e1465e8863088233ea431c8631816) (ReplayFast.packedGroup 6 0x41f6811b0376301460883fd09362aea0ddc11b07da03ec022803d03e6174c0008ce300c206ea0f9c3ed0ae614ec0b683ad104a214c27884f709361ad464441bb87da000407d853b020e024c1fe8ce309361bfc412885309de1ad4640411b87da02bc0dd8b4909362c9437f881f1092046c16f8b2c83770fb42b9853b006206ec1d7882510a613c40bc89c717e506ee07d849b000712b42218d0e800300040f983b903763054001848a837700041df826706ee06ea1dfc1bb0a520dde1f08003837603ec1bb84430862000a133c3c704c6312a0ddc00103e6333c1f391f7105e20ec0fb400183e600040fb88390da606ea000c0fb0862110c1bb800107c2000e3ef881f04ce20bc41d853d0a72000c2a3840e84cf341467d8579095a0ea2000c0fb086214f429c853b07ca0f1c1f083c1077e002c0008545075a207c3f084111686099c6204377888a03ea1a8c8fb0b0a4ee4293856a8697042c07d41fba7da1f545d641f781f611142188cd527da32f20f9c43f01f506ee1e38c3b037647dc32c8cce83770fa41f38b3904ce333a0cfc4b5069503ee29c80fb033e282c1bb853d15b611ac05d896e81f7067c1bb80fb281611aca8940fb81f611040dd837703e615da07dc0fb0582067c1bb853d08d227fc05d896281f7067c07d83a7015e07ec3968467083211ac22781a90b122904460918f0a26082c43d865f11fa11941c481f7099228dc524876f24b60dbc1a841f78e6607dc29d8a8127fa25b457f8a61230e28aa1c4c5890e1a18142d2856a83f7067c1bb853d13fe02ec4b1808d08ea26dc0fd8ab686a306ec07d83a706ee329c2098bb70efe32b20cfc1bb015e067c2348351088207ac1c48c9d17d50e260578351037611040f58719068a17ec0cf84690cde1cdc39985390e5e2c1458486fb116622446064351833e11a407d853906a214bc2998b0516122ba425a81bb0bfa2f721a8c19f08d606a423381bb01f60e9c057853918a2113c22e845b0832159c20d8ac709ae0204a8c8b070b0a13b460a874b13910bde3278222833f14f40dd819f085a03ec56982f7069712b45e842f78a7a2b4c0f9c4b501f5067e29c853d15b6067c56c81bb01f60e9c057866f0e6607cc2988ae10a5e113c0f5928303ca17ec1a289b7045e50cc54b874314a506ee05782e1079603ec1d38351089e1474057855d0b32197c85d82f708d606a41a584690bde0e2439382df284a06ec50889e3141a35dc4eb43898aba02bc20f855d0b320f2c07d83a706a2113c28682f708c202bc32f90bb0996086c22f850b0a3a11ac0d4834b08d217bc0dd8a11141a0e241c9925a87131cdc399908a86a302bc07d83a7079615742cc865f21760bdc23581a9069617bc2c4844105c22dd447e86390d320d44288876f07a50d4605785990bde15741e584410c720bdc23581a90cbe162447e82e101f60e9c85d834b1c0e14641e7873b08ca080c37e434b8cbe14bc0cf844f0b120b8482586a085ef17bc05785990cbe42ec2ae83cb026203ec1d3866f0e6614f40f98ad312322b841a888310c72113c28c82df14f617ec2c482e116ea1b8c3ee8a5305ee27fc825916d02962a4454b89b710a20d2c1c442f783e61cbc17b48318a7a2b4c2ae8131015e19bc39981f703e61cbc29789ff037649bc1a2841e86a314f456980af0cbe19bc39981f703e61cbc0cf91df13fe0d4453d45ef815e166432f90bb0aba0f2c07d83a70db6185c2968209089e1624170870d0c0a0044a8c856b16de4f3a2ccc131079615742cc85ef0a2614543a2820909a91bf61ca83d3a4b60f4a2f7c55d0796449439b87330a7a1474296852f037627fc50889e308d228341a7908a83771574296851d02620ddc057866f0e6614f40fb81f30e5e17bc0dd87b9116a1bf4570846b017625d22f7c55d0a5a0d341ac8a8a8b334494057866f0e6607dc0f9872f0a762b9454085ef192e14bc2cc45efa24a14ec54080af0cde1ccc0fb81f30e5e31aca928b030b330d44504455d8a7216645638ae90aba13a44e445998a7214f42338ada8abb14e457485390a762bf405791f128f22c1c29e8adb294e0f242738ac68a1f166408d441f85be50921e9c0fb06ee329c5fc93e9163a21021e5c55d0a7a14e42b3883115a62b6c210841f0a1e0f2c4db883d0a7a246429c8adb026202bc337873303ee07cc39782e1119a1a1ca1283d315c229ec987835113fd0f2e28783cb28de14e429e883115b6108448c808d08ee4c0c030950e8797143c418853d0a722b6c21089190ace0ddc1e6847512c60f2c47a80bb13fd0f2e29e88310a1e159c1e5853915b6107c48c8ad3015e26dc466883c8a1f20c429e853915b610b420f842112322b4c2b380fb074e02bc41f85ef0cbe048c2878865136e20f434c85cd251a01042044865a32654642c2840902fa13fa41fc8310a7a2b4c2b3883f156d214629e830d152e0af415f8476907f14f427489b729ee139c56f483d8a7a50b2418c0af106210648f8483188b610b42b385ef8a721344a1c84d3294e1d14104851715d22c1c27589c88acf14e429d8ad908322bf21a8c35124dd157616f80ae83f713a4a0540fb86ee03ec0fd842b087a02bc1ef91010aee10ec2ae85670526305c3bf8c0a8acf348c3bf8d048abb12c441f450997d6159c1cf92aa88f71934057858507be176435d86b90bde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15fc5d98249005e353c6ab453180b611921c6ca23071a2582294cd01033e466402d80cc8a4f05f43a8452382ea43a228cc02f2645143e01c850e8a23252ca1489748947128c2528d588a1f2ecc3e787af0f8e212491b943d0a461dda286cd01007e251c83c880309e913de2be935e89e7387483484f1814a467a277d0bf1c29122e34290a70e4d12167e2889888f73afc79d446f812230c222fc08f0812043c080846f00aa51ec10d4449a9220dea219c6a32231103e1b6840e883f0aa413c4417a6e64c32209c641044510463a58954881f14cc20782df03d5103e21880cb018a14c48b38687048e23fc85f90d5186110361f287190e2e11140f5904b081a1c6400885890e0a1c3438b865f21762dbc9e78724881b0f9438c8717088a1034343904b09aa1382206c7190e0a1c341f2863d08ea10345a982c2881b1c1438683e50446162434183ca87cb1a1c38c80110b121814a8c8c310e321c5c47f43d3919e088a1e5c29d11ce23ba1e3c2ab25810f062999166877f432ca528c42800300048b4437780021efa0aac00102a90d2e00091ec866f00043e041fd800207f2133c0010f7907ee000873883ef000443941f38d061a2c47e41bb8ece0cda0cfc05d2331041e36d918e81f7181430485a116f903860ed875481832b344b089f9151e1d7c057cf6503ea4d52032cacd13f2149455d400593ea0dba001c5850cf615aa000c005000600ec25a806507de14ec0b984f110a620941d78579000203ec2228c2480cb00040328b248003030403280010006001425a80af0a7616040708b51166205d4326811b0d522cdc42b84f281c3000c00284b507de05cc13340c1800603040b98065000a12d451e8b2480cb019413480fb0002041c0f9816d183a03060018005096a00ec29d83ed250a190a032c0fb086209a407d80010006001425a803b020e07cc0b6826707da33fc44984451a59000600080c100ca2cfc00283ed04d233ba060c0010006001425a8c0504ce05d464040658002000c00284b507de05cc1338c04800b000407d800500ca030459c800304d22ffc667819f0b4d0306032800301f602bc01680c1199e16845ff81bb0216111454681a919aa316499087c701c21f8423d8c2a837702bc326811a8183019406040e1815e019400193e51986197c0b9802d01c214f429c853b0f8e1f3c3f0879510aa240c03e84f109ee30ec00584b10d5251bc6648cbd24a2105c2ee8cd4833f1f1c3f081f681c301941fe8b3918fa03060fb88410fa2195c5ff406581f603040574003800203ec057800300ca2eec5e080c18b1a0fd45a54065800603ec03281bb039e0304963817d033e31745ff8b39108200bc3e880fb088a4c8466a40c181f6073c03280af069603ec0ff8065008a02bc046817d035203041bb8027024607ec880843301c10dde03280af0a96019403580af03f6543c32f90bb079a0f4423b41bb8006019407d81bb011a06a41bb83bf0386015447a43bf800606ec04681a901f601141bb88dd130107ee0fd80ae86ef03ec05780a1014e028c2ea82df22d60ddc2248c5d1986143c63643778a7214ec28a8afc837703ec0dd80c5258d06ee03280af03760d2e2a580af01f6011453481fb99860b7c636850f03ed06ee03280fb0253076c0088128833f152c05740e18a2a4ffa032c00101f6001621f8cb88007000c00280fb015e47c4022806505be03840ff81cf14d205f411982e1284a03ec0608431088a436492d8ca7196a2cd45fc83ef03f5030622180fa80cb03ec057865f217603040d48123008a00040508ed1004e502c03284ad088633a2070c0fb015e197c85d80c101c2082405180cc81c303ec057865f21760114000821b043a17540b384cb244614dc60281db18b60a0c65240c1824601140468a6922e2070c0e780c101c2059c10d400581f6042c00280fb08ce067ca054005800a2c7c1f780fb033e2aea002c00504d22f5a002c0fb000a067e221819e800b0fb407d8001178207cc0b682671749000e00080fb0a7214ec0018bcb1782126c1a5837703e605b41df8bd707da06ec27880051146213a1dfc00117820ff42d0900d07fe2e945e29479007a224c6668bdc86ef000c5e58ba1163e0fbc0dd8179176107ce1fe8061128d046e2c2811a800703ec08580028237168462b40038236000c1bb81790936322208dc1a9015e046c2c2800306ee05e41f781f301f6011400085390dfe207c3f08849077e338c2d083fb078e267ca6a8ac6877f000407d853d0a7214ec2428483001e154420b8c81190a0f1c4cf411b80060ddc0bc811b19210dde0f9811b00020d2c1e5837719de344c1fe849b07810dde1e5811b03e60d2c001816d080e0ddc1df43cb823607cc1a5800302da00045a88b3f16920fec24d83bf807a000407d83bf16a22cfc1e3899f07950f1e00d83c6877f00048cc80610782338a001c1f30236000c1ef83ef077e32cc07d810b078200f407d8431079711145a1889316ad0f1e034806501990f060d480fb008a103400080fb0a7a14e429d84311626207c3f08849090a003c0888411004e018466f43bf87de046c1bbc49b1965000e0f9803d01f606ec00182678a764a1437f41bb8a76126c0dd84f083e7046c29d8c1d1822126c1348b2500620fbc0dd84f102f22fca0ddc5390a76213c4298849104a120c2a483ae8237) (ReplayFast.packedGroup 6 0xb92151c61501aa415c89682a28f7f057c3dec8b709c1081611983950e7600440c18187040a15b427f80a906811ece0c28011294600fc419479782ea481a2ccc173096e0fcc2cc477f90521e5c46b47778d5e2d623aacf911f29180e30581a90e1a1c64233842f0c061d5447e846504060e523aac60b0c0a06a433f865f0cce1382301c42f2a8503ee30180fb26c61dac0d482b70bae172c486892d0c0a000a301c0fb216e080c10093630ed606a42eb85cb125a180c3a688fb0cbe4bac6184603aa6617ac00140fba16e080c0d4844101f60e7c30140fb83522c0407d93328c870fb4898917f0c851d2e789826322211d2617f84868e8753444f647398b924ae239bcc3d0dc61b7c2e6473387be47f46c4472f87de3db2158c2b108ed07160e281d104351cae21584088e4b00f46a6403b807600e4697471d8abe51b238bc54319811c3e4c1880b13951c1e3b1875f16211bfe5e68dbd1cde0a1474241e5a61e0792095c12b250d128e251902f097a3ac237eca410e1a19ec1c446fba082435a377c7e914391b4e048908c8d470b0c1328e8c8d3b3a0473582871d6915de9569153125500168d780048187030c05280a1175114ae68f838b14bd143e197836e847b274c4c28ce11335085646588c6827f04fc10a843f1bb5085621d843f042a196409f8e271c4a1294287922f0d39085632c813f0806098c8f9936924161a7411e852b0f9a21d421f8e27097a1bc423e8e13217e124c8e082148a5700e45e3423da6d210fc715413f880604348f993690cb2482c34e843b027e0a4c63780331fce3f8c433857703621f3c1f387af1faa04ec0b68e1a827f10ec9b48eff085604fc201920b0d3a02d408686591df62d7c77b84bd0de2025c1db8559047a2be424a84f927ae4f84295423d816a0864500413fa45e04fc13191f30d3a10ec21586a305263bec77e8ec11dee08f47e846a385263be209fc65926d23f7421d842b1fc604fc7ec469d8d3a3c02350d2070f9e0034476469d887e38b4a5e8293015a3fa232cc69d1b8a110c32c41fb8fe207ea1f1c3e328fd196632c8dc50d3b398c149869d1d2519663508e91087e196473146a19d1e10fc74584ad07da398c21f8b171d15196632c82691aa11a7614280ad1cf5196632c83ef1d1519665cc8e8a83cf08bc0f3463d806e00c401e8d3887cb0f9431e86870cb206a43b388cf0d81196631e860b0c0a0f943438659195611ac5bb465986da004231ec53307ca1a1c30dc76721a61b0227ec1a903750f9629984fd06da4e941f28c3f11f2041c8054609880654a21f2d16707ca1bba2f7c7070e1e088a0b2c25d02c9174ea7e898e89fb326c532446f832209bc3f54335a31242520ecc73121ad06be2fe953c8343420c676416183fe2472056c1610c9217b4056816b81d21832056c7e7015a060432482c30bda09ec3b583352875058632485ed0302091415382ab01d218340b0826b09fa175c4e8895d0bde19242f680e90c1a0914153816104d613f44e8895d07f6175c1ef842f088a110415b843d0302334ca5a869d211a2b4419e94f5061e3e9ca9c416181d210bc32485ed0c1a0a9c15582b721e2091413480c702d622940b0808301120814672802682c3058432485ed01d21834155842f04d209140c092890e4e01840d788e482c30a9c155864921e20adc074842f0bda18341228269018e05ac452818126b602440458087034205840ec892d0e2611ba0ecc6dd21e2060438c840d12ba42e411b927e82d717b4074860d087a0604122887b23d600842e980910bde2904386840d03b2270c11b816a8bdf24b45c18c308ba721ec00d85ed23d603a40c082451a0215b494487270e3a06bc17544fd855606042f68245287e03ec2178727251111be36e82ab04460a9c22085ed048a03a44e184fd08de09ac2a1800306c61c8a237c5ed048a307c23744fd855603a421786490dba09142f689c30446307c2208335087a43c40c08749265213f43918d29213a15b438e928889fb468c36e8181048a1c6419f9379040a4fe48cc43358dba19240c085ed048a0cac19a85d305860a9c15588a5044613f422087230b1254040ec842f13862c64672872714f24ca49ad92888ba70cac36e85d30bcf110439145d386560e5410083350dba19242f682450e2e1624330842f1af223041c48543217e13649b182450d7a30c22ccc571223515de35680391766455c3e6854f10ea45922b3d12708ed154623582c10be21544085859d0572179c7074551857a09942a8810b0b3a0b0413485672336173c23585f121c6380c16e94b30aee0fbc1f48bfd11361ea22bbc08d135d159e15c82c108d64b722a8c73f0e9a0b0428486c125bd125ea1c865f245110a62cc82bf0ace10fc3248551088611a4239864d0fb2190421494d908620b040d4857688531db433d86870c920b0405a826d014a13c415d949f1cfe1ecc2a68dad0f8610a49a8861b003a1a6429484970e5623545508a271286035469b879f0f4641bc40b8a1b22b64efc56b45998ace543a2bbcea91199018e03195228acf193436182630c92193421882c103521a1c03391731d521a5c466455d8ec6311a2a8c47308d24f44a878d1122e63114a87454b8a960fbc1f68db68a97405c1f98da48a8f2a54a814545a4161b0a29ece091c8e0fa46a3453b9a9234e41488d3e8a73)) (q (ReplayFast.packedGroup 6 0x3cdc81a808f1ab2169c25881b10bc1023e01e91f3206e131c1f39021011e220c230855b281d220e047803d23e640dc263810d07ce40840cf8e1b02fa06a403084c11cbe3cdc021875111a1131e79b84c11cbe00d401e91f3206e471413193011ec1130621f803da03600f41f684c0807b3cdc80d803d03120eb4410878704d2098c7f4903722623d82047cf370122023c260c269206d023e047901b0b620ff48e28cf12041023e7f4808f07be386c20291c5204240dc451918b10ee1f7c83082631ec2220c26392ef098245f481748a38af64d1a44dca4d01b5226600889fc90f7006c43d83d6912716846664873811a0b048b7487186c2516416692b504be41143728a5490d3179c3904865871e0b0a430c4411c99216e6ac81711b7521664b48af715aa2beca778a048a0b307c36244bb8b221bfc25d8bfc877f324c42c850483c7052c0e5c22b077e072c0f144db953e052c1159497154a136c6698a8e90af052ca5142198296086242ac4eb144d214e5fa847690a3175ca23484f8b2a01c44534849973206d241cc0212a4d033e06781f5117a0ad22c8cb410b220a1c1498e0a83ef22240fb4831953e08645264645867a484c11c45098c8a142240dc5711ba1200e01188388e0f0a9c5c54653802a2dea093c1271035109e00a8652883f0d944014033884e00ca207c7650e0d02a6054841e881b10342074519807a146231fc1ff1d0d17c631f85f08cc7082c41844cd8cc6133219cc1ff067120fe9fc8b6a907b008c938483b8352479a41cc01b208d0876331821c906307fc5b8482f972a4fe2412d23f0b4d16ee78185bb1e15206e265909b2751202e9db90d69007468c2078a4e8fe30d4c05d82988fd7185411389151e8e20641f3927a8fd305cc32c469ba1c6380c0b886fe8ce70adc1304655830a47cc361453b8a764bd4149828f1b2d194e01080a514bd190e7a890031b4a094c5908c1a8c7b12d432c4143818a20cc11581c302862e6a2ffc03f09e22ca443087bc8bb315cc32142a581aa08a43b29391101620442d8906f054a09aa2d4d05121fe4c522c8ce57050a3e7a2bec69b0b9e11e22a1cbe105be50ea280c4af142513de31e8bb91ac200ac6ef40ab81564c0a261c4c31c7e00d478b44c3807a23121e9c76707a5067e0bd819e8943109c019903b23e6128421380330a8a40ea250c4270066100c81d4033a73a377c0198e6688df41bc402846e89070d6c9c64481a61a548499a447d97b206a48cf803f106614321d5c3ab1aa210fc33a8d86875735cc6c68291288a36121cbc223212a2a3436042478036004c401810520f213d211fc0db015a387206dc7e91c66026406d82e12979036e7018099087a497c3f487eb01b60a147bb8581006e12e42ff881f0fc208fc2d482470bb615942f58f73012e319420a8f7509f2491c26083ed0d5a4fd2123c5ff10421e1c412887509720a1432480e925160fb435684a10c1a3d8ca6d870b0e26091c93c8f38847f10bc7b985ff104a21d440f88490fc212e4324823f1eea319427d885b0ca6176c2418f63287e130c123870b0e2602541fd8f70847f0e5c2ed823f0caa0b6c7b143978b0650fc375870b0e2611f42a1929b1ec508fe2c1858104760e5c324886b0b22242435485d907f609947b884811e71036e7018649013210f492f83970fd61fa47698efb085e3bdc2f280db07563be417094bd0afa12e42ff881f104a21d427b8ed3047e0b6c773865510d6164428086a923e9140632485d907f6099477a84811d8113de77b8ed30bfe207c3f08c2f09f2209443a84b90afa00dc2d487a707da128492384c127e912863288673265d0eae01b84a1295a1f8440f83ab076213dc1ef85730fe252f206dcef70fd63bec3f48e03087a497c76985590b1252f42ff881f0fc230bc27c90c917790266701843d0cb2380c3f587e924be036c2c082851eee12ec66388290fa202645d994bc813319641428f77097606c432482dd01323d8a06dce030c921fac3f480db05ba34945af8efb24be1964773809982260264280857307be1fc628485a881b7497c3f487eb1df63b4c06d86591c0652f427b8869103e3b9c3f0842f1dee30bc27c90bf17791fae2208e028fd3380c6ed8441087a389c70f803d0b0212b489947e79ea6328a3e0c75f103652ea314d3710c520a0c1478e0c8f7f4deca6e85b925291ef600890cd014a070c0e78bc3004e32641548008860f403c183477f812226fa0f4c40303d10df69a194d883d3482c17580432732482c00881e9087e1dfc1be817d02f6020c8f389291c1d1dfe046934883d300440f481cf0386032406284f511ea14a20f4c0430efe020c21d81e88eff482c8f988e4894f129c5d941a58efe31d20b0c8b7046606947d881610e971754270445d9ff6117472d8f3288bb0a448e1420581f23b5c75c41a58ee2023423b8233072a1cfc39e88b726c6004410287bf030e1d2c22e85310f7a424c07e8d31125206943e0445d84661efc0c380410ee2023423b801108ba1074041899c840b1dc4046847704660e5439f801108621f9c4d582048fcf08cc3f3808d030e040c29887e91a3e009a298c0610a611fa606288f48fcf005443847c388ee1074232420584660e5439e8771116e4d8c04680110f7a424c0af906b09ae060c4c08263010603f4a4981231252081490b87c1a206) (q (ReplayFast.packedGroup 6 0x175c35c86bb0aa20e5a152c0250b9209a41a8810b151a1a6a064c88d1112533a012c5d70d76000c2d880c9068a272c15282bd056e251423b8983004a2664829835f12fa122c4e74025804a338489789c9139e44ec4be42a58bae000c06489cb11a60d142e482690d7216142d889a5054a0ae42a88983088e1b2419a91a913310a964e589a50eca234c4a282a52722260c40b8479112250844e744dd8216383a064c003139616c426e86872826273c4d280c9181e2512064c5c90022233452883510192383a26ec003139616c426e82bd0572269497089830d0e18544bc8fa9139d1376001897d139616c44a2848b0d0e273a245c48b181e2692245c2b72252260a1bdc7e905f501b60759532800719342c2806d0006168466082692102423404681a9091651e4558823306f62332245c585000601b42d08cc104d20614840808d0352197c8b58b6120da0dee52886a280074dd403680030c9a0dec97f92e486f701b4001848b05be0dea245c71d0db2111a1bdc00304d21934846806d011a06a468e899302c20dea001c26921024234036808d0c9a0994474848b00061d1c2e482df03520b8419f921b078e3a34466400384d2193447485c9210202340d48003151a1a8c0c2848b85c205821bdd0b908ee122c1bd406d88021374669806d04d241b48b586d30b960adc1a8814b011a06a42c290cd01625444227814b05c24d8c29a44dd99a601b42eb82690da6172c1a8858509ba41b4840916b029602340d486b705c20534a7386b30a6a200c32944dd98f601b626e868319a605340a28269210202340d4892b04ca486c95988dd00da009a36fc6910641137666982e10b0a334c2eb86d30296137435bc51d0d1a488432e85171311137666985d709ba0994134835107be05b435b8cd30bae1b4c2e5814b011a161491081a90a6a10b4a8846b79b263d2c7fc837f1e111376369814b0b0a1a34956925a88f319fc1e5847886e3137450043218d6e0dc41904693a442218a31bcd610522369227ec97d1332273c30c898287a74c843e7879506fe493c7a743ab953a03e21b9cef124723eea1a5c613069500ee01d8e6686af47c4171434b8ec218da17dc35105f63632194cd5d075648f217dcd5d05f60c9e1498d3c85f70d441d58d5c85d3110c6c541af887e10f491e40cf94420cf40918eb680eb0ba447682e900ea29f4578839d153e259c0d48af522821b4445c88191026211444480cf032e2ba427e8c9d035e492c643840b21f62b4a0d7c6df1f6d033e1ce8a9f12ce01d453e8af51172204c4448811100a1b448a082e915e20c9c16280cf035e533c33782e4835f259c54f8af10da222e44088805064e0b14409888903b606ba067c07514fa2bd4368839d22822a7c4b388b910222014194826d019e2bc447c85fd144e4e2c56994912a76226a0d7d4cf0cde0b9a067c39d153e259c03a8a7d15ea22e4408880510321e9440a87f90da245041748af10eca08a41b9822b0296158c1ab9497157629645728c2702ae1a4c569834b0c1e185451380eb035e0ca40fe826d019e29841eb824b05f6159c2188830835f052c11586d1045207d40c58bc9043602d4628851d035d0d5e873815d058a2554193806f23c90ba61ce8a9f15e201d453e89671402518440988891022201440c87b903220d24114835715ea1b4465782c507a6544c0db813105d213f633794ce87a701d41ce836f06af0e7454f8af100ea29f44b38a0128c2204440288190f7206441a48765045206a4343951326aa4e240db851d15a604c41ab84fd275617ec1e987e30c4e289a27ec70b09f90d5e34393b505d21b2489a4075873a01d4396835715ea1a1c36e836318ee11049da43579402259c54f8af106ae17f49c58c828e5b0e7454f886115ea0d54396486186c21a1c3b386dd10d11cb61ce8967153e2bc41b0807508ce2b4c9c585fb186e342203acabb15e2259c1ce8a9f0eca06a439689bd00ea4434500819d06c221c44768a4d15ea17f460783551f8616c4a4a8ab28e5b2bc43b2935114020d4c0578c270a3a2b4c396898906c6242495c439d873a2434500896715e221848948af4922b0d7c36e868718ee2446220893490c30da434381a928ea239c305886107a517ce2f988be921b1dbc57888ed15ea0adc8298a2719c229f2484c5c925f923fe00e8b2a91f7466c36094af07a6434a47cd18712cd140e2e7949489f7175c8af43bf877e140c27d91428f232b343c889ce91eb2cec1a047bf8f7e18a2453c595114d23be4f489fb228627da1fbc58707ee4982476c687035214cc473836d2769239e36c86d71f6d235e73482931b952346343864d0c9214cc61e884c8007000c35d9468919f0194060412f82b204ba465c2332a5523163b785048f630e4c11145099efa3fa21cfc10509e104ee3d884b502750d461a8864d0b96175c23a81a9146e18143c643518c9a0e7c28483510b924a021a8cccd0d020d42284c50900210e7e3268be90e3200441cf425585de0954460c7f706311a862bd81730d424c8245ec43108c922d629280bb24ad22ce1b6853311fd220e09881b88dc7453444544dd89ba283a2f0c6df0dc6300a263d2732aa9130601e846185f20a4c5514093812614c423b41a781624b4c298408f8436141c0d3403d807a10ec01e91f3206e131c1f39021021a386c0b684c11cbe) (ReplayFast.packedGroup 6 0x60470e82b9020208b41b6836113720ae413d855f0c7e0054086826b16ca05a422f802c83630d1c88a4199a0e2036a087cadd0bfa2b8203cd3d104d50066173949923f63aca00ac2bd011a11d423580790aa64cd421e810d087e005491e8e0300320fa41f9897f0ae2388203cc2b9002a006421f843d08ea043408786eb0332440432c923d02e601e44d883f312fd066623a8015003217f443986eb057210f421f8e0308761bcc361863f0b0e503c8798a46821f043421e843f002a380c00c84750332440432c923d047e043c03c81730c7e451c4bf826b07e623ac38889b0833310f421f80151c06091421d8475011a06640dd930c833311d40468c34802b0054001843b03320af40d8843d295e4eac00c81b3811a41c42fe9344836302345324015821a0af40cc8019087e11ac23a808d002a261c13593d10a7a0a4c49d4015821a0ae40cc843f08ea1b0c84a858d220209ac81d846b08ea4f4400c843f087a043407783230026005413084870abe1d9c13e824d0059066623a846b0aa602342a0402d811a0b04a2e879080332d3400c843b087e11d404686c3220200b48798c511db60664a44807ba8ee1502016c10d00f60ae421e847500321b0c8809043057a02344be802d134904e604b80bf044e3eaa05fc2c90df5025e5578a1d19c229ba016c43b087e10f40d9834508ea0b040168ac9226e288a016c43b087e10f40d98345057a006403d846b08ea043401683d520e244dc88e8a24805b46545d583eb03623aaa00cc2bd011a025c61880970572000c087810100f610ec21e8475021a02349d394470032410c19094af017e3b6c01689bc817f11d49d38017011a511c21d842b12f202fc2638512817f02349708003021e04042d882c1005a1c3c54f409784ca11ac23a93a7002641fc00b944700f610fc21e810d011a0ae48e0800305d60b9c75989af21c60fa43d4407b80f61aa45a6407b887610fc215843d08ea043403d910101de36347ec8e2b1fc6196404b802b036202fc3cd87990b2e1b1c63f8523027201da03dc10d087a363421f8e2b1fd211ac23a80ef00f63f9c77f857f050a3dec2b88fd507d24d9a2b8c43f087a11ac23a943122c6168496a82b902ce043c4dc8e1c80f700ac2b889a300f63d149e88fd48bdb1bbc54b44df89be2bd224bc699092d0fae81883eb203917869938e3d0526127210ac8c7042a23222cec14b07c90e7615e839c820b04142ff45858b0e33022c0c4af061d15462cf859d13aa4e0a2a7c68525a913be940826089bb0bb418a449f84e64c0c0c2448b8e3e399c25b8f1c888f0ff4986441b92020dba1e9ce1d0d6a11721d7d36506450dfe2ba89210a9e19e20f9c1a903e61bf4301437b85d60b9c1ad921686af196424f84b71fbd0d46041817b02fa01040468263058611dc04681a901d61d44a4843218ece23ea17dc5ed179e03c211ac64f0ee500968b5849305c9007600185cf0ede004400e8565041d007601282350bae193423b85cf00060c843b78395040600443b7836b069642d400e82fa869722bc1ce4321800649ac326823508ee000c45b94130ede0e5410193f90022173c17dd19b0d82083c609811b88361192016c74f04710096428835705d5000e012864d04ca046c13483570696122c1ef8351080200b403c800317320bec31b8d8e85f700bc17d4003804a111c326807909160d5c00182650b62470433790af08ce0c8217dc17905f600bc1bf84550b02486c14e864285f70f4c7a8407988ea122a016c357000600941a5848b005a01e423a921b0b960044326811b0b0a0bec0ee80450862070c3be91f1018a3aea17dc35106960d5c012864d0006383c70e82ab07ca1dcc5974079891611d4016848b06960044012864d02360dec012826506ae486c959918506a20d2c0018c312382299470e402d891610041a883df069609a4012864d0236099401684dd1abe3b1c3f68f031e1a03e441b80310af24992016c48b08020d441ef835704d20094326811b04ca16c417d865902e600b47798ec11dfe3bd431e8579075e01e45788a9f103e49f48d244dd869609a447884dd05c6000c1a5802509161004008864d023609944de88d5217e265c55c86390bee0dea26ec003069600942c28be707ca122c200835704ca4c7c27791c128b2124c78a84dc89df0c3c78a852d217d137654f90bd062626f2245c02500064c321a5c0250c9a122c23a80250c9a099422391c106ae000c33785b11542299423383211556298c36f8b0a86432a841a5832123de3d1a190c34b1e8e49f439a832115bd0d2e54b89a5155a29144d3834b111e472a245c9930f590d5e22382bd0c9a0d5c0d480250236161434943978aca19743308cfc86af0e5c1a880250c9a046c223848b06d242dca478201242e135c8b3852d06ad122e1af8da9291e14b42774447804a000c6184397804a099400192cc86f7009400185851256197c3338c30866b4884346865b09a9008e1378a38800b008c05280a301420012152c6db2835009632685c90d760a940d48335119a00941bd93af028e053c90d83850d450dee170835100064a947074025804a09a41a885d706f61a1c19a82a50352099423b861f0892111c9d985e10a6a26240ba869c866b0a940d48a510b921aec35c93a1072d0a962e4833506a20a9417084dc88f3438c0bc8e02866b)))) (q (q (ReplayFast.packedGroup 6 0xb040e5827d057e06a4324806f0286467c278836f057611a421480f30dce110caa68511207e4a5487c870281e710a432480b50582110c8c7954d0a2240fc94a92cb21f203ca0e5c27d05120b040818649039613ca144c289057611a43248e1d0c9a0a3413e863f266e15b409f8dc11f9a18f455d428d8c9a0a34150cc4522e50a3615f82a10c920a3409f897f07da370215cc27d02960b040d48832854309f4041828d1f620b040d484e1127a0a241608649027e233ca2582bb00323874058871b089d0a6e234890a851b09f4160819f02fa040c1468061051224a441d428d8582040c13e817d0582067c02081a9051224a408b883909c10a263248e0284fb4c3432688c30a8109be324826f20c909de020852684df19243158bfd0f520f8c10a424da0ca0f9c3d4401980320baa125cbfd07da4192122cbfd20ca085437f822d896a1762081c1030a51089e0d48ecb2212423a081c14b033e040c8cf41fd839a0dba0f8c2a716c906fe00081bb03320b0a0ddcb812a6e13820ccc19903670aec511419983664abc5c0819902ba18ac48b80d5151e08a47b281bb00de020c04490570f46205c828834513f2052c3168832837706cc95780d503322e040ae8a8f1eca25544fc41b3858225820ccd09d170211a42a941818b12192438c8ae3270613920aac5930b2a3d3a09cc0d501ae287a08cc2e505ce4c3c1b7410f9dbe2c5c7c7410d8aea4552085c80921d503769b5873121ae2a0a046c101009202f40be8233011a06a40a28401087e10ac13582590586009c99480b2817b02f466980bd0092042c06e8091011a06a483589770e5610743bd40dd811a02f4085804901ba06a42c385c7080a420483589770842108c3a78c1f0b9a233470886c0821702f42eb8049017a02340d486c308ce0b8445b810b119a07a404681a9030e25dc1ee8bf5016609dc161410b817a1b0c02482e1011a06a484a80dd0abe100c4bb908d067e0fd421f837d114202ca06ec0bd01ba0b7c9354101a88e5254a0740ef8afe129a06ec655245e061205fc57f114502f605e86c3220216341db8184817b161ca07818523e6151205cc4430c7102660c881fc812f1c7c6d384b71aa900de38f9480805b470424991972169000623a808d261a000404684752342150200ad2fb0c65004653280da80030af423a810b058200445868001011a4b84555846b15ba4efc408906f002a09b48ad8096802b005428e8001011a4b84016950900220b045868a0d15564efc40c880f077e2c1440888051396043401b8a8723aa025e15c8a2c806f18e4912842f218e1a6a00ac001011a4b84016950900220b045868a0d155611ac5648add277e206440783bf160a204c44487e5108a24bc499914510961c0436487310d9a1b2c5438015016a02e405e8037052e09b491292a9033100de2bf82490f8e1f844358415077a114a00ad1450d9a1cc49df881311121c0440c880f077e21143dc875f053629740df857f007209240fa818f08ad0046235847500025424016808d25c20054086803713da2abc5478a97134a1d743098635112a225c42282b9002228742f680dd22c244aca60824b08160ee4552830b148a05540c98aa90c7211043e94037857202fa016c475005a48ac01682c108d611d4000950905720054086803707aa043c2fe8613142228c455790f5196216c440c8c07108a0dbca609241160500de0d9802d058211ac15c808d021e17f451889cf0fd62aba016c2c108d611d415c8001145a2c345068add15562b24649861910322044543884520de4584a60915b08162bfc136828d2482515c0d98b050c72489486384430131004604682c1012e06ec09c4001857200b4046803707ca0b0400080e90c1a327415e822d02161104077801108d617ec04b8227037602fc8288a2d150e4c6c582402d845a042c000808d006e0f9422080ef057a0402000c001057a023401b83e508ea11ac01685530365004604b875f0eca2c32000c2b9023214740c082bd011a00dc1f2810d0582004404b8361000205e46cb4001857a046428e82c103020044046803707ca2abc04b810b045a0d840ce91bd00021b24376833f05be0b1a000c2bd0582023401b83e5155e025c50e8aab11562234444810b06c22a7c0f88a45111641bc30a83790eba005400086f905e619bc150826d05120cec71e41f1920a21c495a8aad0d9219c46264011857a023401b83e5044e0c4c18681f1068a06ec0088355161e21c453341f1857a023401b83e503e20b244058a3083e302341f282c1126241c45168b0b161a21c43af9145150e1cc482a4119806e060404683e5045a042c077810b057a0ae41608097061a06ec1138015058207c45168b0d150e4efc13786d11022204c9b588050fca44f419282970232471c52d41f188d602fa0ddc3551af9025e04b8aaa8303042c15e808d006e0f9411681bb0a3a06020ddc08d006e0f9415e82c11396273c4d2810105720d544c1880b0c2a22ac0f8908b11161b24837910f237106060778101811a0b044e589cf134a266415c9387130503be1b090a8806f00dc08580da806f0ae401b810b0302005408680b108ea113c70e800306c2077c13d82790032159400d80212a5a2a4c3998aba806f06040d68015021a03bc08582b9016204047e78fe71c5644847ec80370ae61e741d641018216) (ReplayFast.packedGroup 6 0x19342a686d722ce04e421482c10352066413185af2746138203cc6490c9a10fc09c8193109a11c400c8cc50c9a0064234807883271924320843f02721da423482bb05821c240c9841f018a07540e48279036601640cc41b38c964d8426741998c9a192466241938e120b043b4908f1216006409c864d182904e623482c112c20aec0d98383032606640f686eb05ee1d7c326864902724a7c623806f016a4c340a5822b23a209ac70191bd16c907b632481ed04f62b341b683c083db07b413dc2bb032606cc1c192af03320b044fc896101760e320f6c2bb032606cc1c181990c922b340f6841f06da09ec83442f78582233a0c9c193057e0b044678059053e1f6433781b303260afc1608aa106160bdc5668ac706aa1f02185c64d0eda18ac48b87d90d12327428242f7958e2aec28f8acc83670afc547419391a227e416081b312c2035432682f7158e0c2c0c980bb2226148455d430b868a181a17bc6490eda0bce34383ba83df1dbc0f742c9a3460d9420685e2857b149492b42b98c924cca150c00304d50a3e148828f1c850a369748a9e85130a2421e8f0c85130a840f48d5f051203e40249101274e050c1f9843b1e1e17ec15e8f0885130a841448f0f096e04c421d843f1e1207aca8a828c85130ae42c68b4b026207a46af851d05110af62f18500857310ec78442a183d2357c21f8ddd005610040a1856f07ea3c144588ef0851b17ec33786f10bc6281a144d51503d603e4784806f096205cc4bd42558c7236b4921918c840b21d463041439f8209547f6814301f212d412a82051fd909f64f6894b141a09de114801484ab07a46ca8143030a03e40b8843f01f210ec7fb8e3503d626ea0dfc1790f6d050e0df814304aa10fc7f64255874e2b9c12a414384ee11740a1827783d23fb4000825507be040a137c2ed19d509565cc8f0a840b48e478541bf88ba050e0568628821b01143de40fd835200fc1c588f481e706a40cf827680b311cc00cc10d0c9219340a180fd0542006410282631d9a166c02c86a9037e03cc13e816d04aa084c16e86c281fb0a2407e42139dd638641498fb481fb09f404182bf003206fc0a1864d01e6192416090650576084c0cf817d286a03f2109c0f3057e066410984e7061d084e13e864d028600641608213045604348508de8842709f47d881bf0032050c326864920ca0aec31f874a80330ae4146826f028603cc13e82bf01060aec144801901fb0b040d48649033e05f44948213061e03f42ab940f0bc10ae614680f30c9a050c15c82bf03321924144824b087616042c842b984de050c32484c0853713e46f1428d8fb209be0df82e1037e0b74326826f0286128415086a904fa098c04480f302da1924315810d25c63c449a085c310fe22044138783075a44e418c426f851a06fc15f80f30536066417081430942482c137429b82861924326920b049509be0a182630c9a0a84137428d8c9a06fc15d9147057e03cc0cc828905c20434905830f1e223c5430e80d905ed04360df828d05c20432146c28d0512050c32482b905361bfa15cc0f30286193413e82c1035219240cf817d028a1b0c15f8117033224a4126824b076e11a42ad428d8512050c326864902620a34832810d05370aec00c428d84c619241468293050a00e4098828901e618ac2ba829b007a1abc62980ef0b2a3d646e98f3e853704c4086428d82620a240a182630c9a03cc324828d1bfa085408681311c02374c35780ef1bf50a36324864d02862a640798b370f921e1c315828d0b2a1ad42de428d8c9219340a18a9901e62cdc3e787af007204c414481bf20ca0a3408682e6851b04c416e8dd3113e393a086c1bf05ba050c131864d01e609f40b68649021a00e414684b524164d0459b87cd0ffe0af4149829b1ea20ae480b42bd9bee390470b82b98d6a2272086c6490c56043454c8dbf1b86373c2ca82ef0d6a0c642de87ff10f90436324862b052600d473b810d1d710a363248039051a0a4c14d8cf902263d7c3cb813d05de15244ed429b8c9218ac7a0810d1f690a3601c86490c562a6490381131be23864086c5950d6a0432144c26304fa05749ab91c109c1081678f8e470526407a0e5c23314d906fe0a182630c9a03cc13e8771037e05749ab9493033207a432481ca837f06fc13e877101e607a410281990c92050c70780830c9e19340e582e311ee0a6a102c14304fa215c32480330c9a4d0422e877104c618ac35482a10396158407c86f5104a16ea0e5c45d07da0f9c8049291200506fe32481431c1e09f416081a9033e05f44948145022d050e21f814304c6193413e82c1035219240df911121b610c4807858f05ba06fc0a1826304fa192432682bf01e605749ab819929263c446148cd6837f0afc0a182c1020600fc32680f30c9206fc8cf8c8b014e10a40cc81cb088606d435983ed095a3e2491c8f32839710a41608d1f0886072c144861704090a2621482c10886072c68f836f0c720816187948911a9072e75b830e837f09f40df8247007e0b0483c82bb08d208ac16081a913561eaa0dfc0f3057e193421481bf0582040c1718649028606d4160864902060c3c58a83ed040a3e24254902a828700fc160838b014a0ae2079c289007e0b0413e8083035203cc3b484690286467c68f82a508521904270815f0f160f62079c289007e)) (q (ReplayFast.packedGroup 6 0xa941d1842f0c924e0c997920f0e761d1c3668597169e024429843a3888207cc0b582a50c924e0c9978a410746483a152c605054a192421786171ce207fc10581a3216e1cac9ad86ef257242342cb416b83e610bc0b587190c0a182c30b82fb0da630c2288cf191ac23c747338ef30d5e05c44e644f1895a0c3a17dc5d70c3907ce22081f30b06192417d8551098e257c2ff932f1f06483a17dc1f30b06099400184410c923934278801d0b921444263954505f617ac8c186a289e3160c324871d0c1a03ec39b41f3888219242ad85ab03e64cbc9c185e908821dbc1ca81ff09e21b0a2f4c4410ab616ac0f98649265e110451b842f241e1cec3a38395169e07fc28a41f38c921b6c3b5872303e617b22d5c55b06d205ae2208649265e05ac2f485eb241d05ae324816a8ab71924161808f04d6441c15841b383661b5a298d08d01d2156a28fc649229102b605680da86af023c666826a857319242fd835715e24b143558364830710f482640ed8d0a1b22063c3910b2d023e32482b9270609a499780c7080a11049b4842f01d21d0c95b838f07220d6c1b38531149203b43b685ab286a060c36180410ae6147c0478989056e0cf43998a288edb1db43a18649137a0e74964476d885e192420282b901d24adc298864b018e1d0c1c88a4926d2110475b8a370d32150230fc82f0c950ae632484050eda031c38587130c0a182c15c862700c2187a3b6c76d0c9231ec161476d818e1924389870b012a1c6447244258c921012063c4250c0a182c13480c70e861d7e0b0930c8ea3192410180eb216e0b0a212c64927064cbc1348751080a110422280e9015a07ac3af820b040603ac21282c318aa0e543b787be8ebf1924074860d015a10143af8161261a192495b811b0ed31dbc524475f8586098c74647518082192421780e9256e192404981610e87098c39bc649080a02b42244435886a452a39ad50b1f451cce7f086b50d6240ca33fc64905722bac35e46038c9219fc38283890c05189620f821a835318940d442b98c4e03ac15c46e588ce0f02144c2891e050956058825488e31a64238465d8cba1b941f14731830a0234204420d841a1962392cf431f96476c6c546219b6a40548ed8f5c84cf0de406a82668a3308cc048906a836708a41a3403b8e4a146401d41a983521882000c00103651cb600088ce8573000415c427d800209f2086c001021903f600080fc81e70004079472b80022ea2113c001044d04660d48118830306a40c042fb83520bea0f9c00103e51c3e0d48950893f06a424f434b80020d2a381c1a91189045e0d4811680eb000403a47018002442a37ec1a911950c860d483208df706a447346f9800223b237ac00110a51bce0d48838811f06a404743a580020e92377c1a90f191bb600088588dbf000443240938002024a183c1a9060d15f60d4857c88fb000423e40ab835202aa240c1a90901120e00084828db300043e146d780021d0a107c1a9041d07960d481e48d9b06a439b46cb800228d2295c0010a5515de0d485768d47000435146038002180a07dc00101f5159e00085668563000415846c98002486a081c00102051436000850c8d8f00048ae40638002018a35ec0012665067e000819e8d7700045ed40c18002030235cc00117bd1ade0d48862871306a41c4469383521af233cc001174513960d484e4886f06a421b466783524c3a32fc1a9125502560d48094819b0004066465b8002491232ac0012a75192e00091988c8700040d49218818f06a4063464180024b6231bc001104518b60d493028c53000470d461f83522e3230ec1a9195513660d484d884b3000412c461980024b6a303c001157917fe0d490a28bdb000494445d983524e022e6c0011541087e000821e8b87000441f45bd8352280a2ddc1a91d9516be0d48ee48b3706a499c4597800224b22c0c00120c515d60d494d48ae706a47684571835254622b7c0011a3d15ae0008980891b06a42464561835246ba2adc1a92a21154e00090a08a930004847452983522d12293c1a91385148e0d492f28a4306a43be451f83523bb20a4c1a9029114460d488a88a130004645450583522332280c00129a113fe000936c89e706a45b044f18352381a271c1a91c0910960d48424898f06a46f744c180024fca1d1c1a9074512de0d48c1e894f06a44ef4493835225da23bc001128111d6000893e88e306a4946446b8352241a230c1a911f9117e000907888af00046194453835213fa211c1a911c50e2e000838a883f06a446f441d8352236a161c001058510160008476846f000411b40278352009a1f5c00112ad0f8e0d4856a87b300044a643c18002258a1dfc00112e50ef60008960871b00049a5437d800225c21bac00112a50d96000896686bb00044a243478002252a19fc00112b50c960008974835300040d44313808a4d22186c5091e010c2e1ae904520a502661ba809885f3440409f42f79352138c553411b800206a460f8c4502350b065668a8f0f822b1a0ccc1990a7602b469d427b8bfa079a0ccc199087e363c5738d7e83db000499841999abe07b40cc8d8e83db000c6cc8d5f096648e20f3c139159106ce16181e72421066621f843d1a7e0a4c6cb419385f2118446c4079888611cc32684690c8210fc03c819327a2006413541938c924c5c36d87690576) (q (ReplayFast.packedGroup 6 0x1d3451b84d3012a110406e82c30d4605fc10585970b16048c37b40dd80d6119c222844125ae0054040864901d216c4008860d0bd603c426b874d146e31cc269932f0bf60adc1bd906d024643242c58639031642bc06d8633112a225c3d280dd06ca289c4de822502de099a06ec0950022489c27e84eb02ee05e445f83be80d70054047806b279e31cc72984d70e9a109433f826a80d7004400a80dd00d6162419a406b81ba03ec074808f0b5a4f4403580150c92039c161826120da105a073c0110c9218344498015056e11043b98a490992191407340fb81ba224c047826a81cf025400894090365037600880150c921a64a3b80dd0d861b042c1826522f603c430684ff0a9e3a3206ec0150d32023c00186810d8a1dbc13580110c9216240788003012a16b421e80dd09ca038e8ef836e81bb023c04a80110676496c573872c812b0044324809506c206740748ab2812b192404a82c306ce2d4c39d873d045e0044997801501ba10e422680cb018a089ca4e841d23ad03760088649265e0254161836716a61cf4117801508825274825916d23ad025622080e90022147c06e80e30c921114997801501ce1ca404a926b24aa0d9c18780da81cf00443249383002a12349978011002a192424a90c9217e058c17380750669038e008864927060054246860d088a10f41ef932f035a038c24a90c9025604447ed949b0d46039c5cc84b51e4d039e21e80e71e2e12c473340e7888a10f406d80fb096205d407340fb92923722073cea3215a4042071c43d0022005419e8095888a10f42178649265e1a3435b947707fa02542de40dd8022147c3249383002a023c07182af055a10bc21e8445080a1af49cd819b07a2199c62881eb068a0d9c132809501d21234472866f05ba1c3c91080e70b9a004432485fb186a037482e89a509d20b02073c64900e9038ea48842480231924008801501c61b74302860b0d4a15c416180e72429004630280150c1615c432480e30586039c00887670e2603ec2cb909321c2064207dc0fb011e00443b38605002a182c2b8818309a2224c13584450e7e192407182c3055a0054302860b0ae21d9c12d92a10d7a0f8c3288713054e1b8413280e705ca0484a07808f0d4a110437584f702d6090c8ac81e5115a367c7c38db117020fc44f28ff119ba0b4a0f2c30f06920dca0b5c6050c16192407182c304b60f8c38982a70dc20994a07808f0ece00542b880e70d4a11040a7864502d5060e00887130c0a005430585710c92038c16180e70306096c0c8d29b05c9060e071873682d70c3c0c8834914e103ee00887130c0a005430585710c92038c16180e705d50046302860b002a149c32480e305860aac35c862725fe17b400883fd07f609aa008c445002a181430580e30d4a15c48c9801081cf1c34382878f0ddd038e1b490b70406192407d869318f61dac3058441002a038c44c8b010b2e1af41e7840481c70054302860b0ae20da485b81ff085e185c32480fb0d261a0c63d870507124eb200ac0150c924cbc00a864901c6039c2c18f8301e209a4222816b030a053437e416b8306249c073c0e7030605ac24786c301c600540b58441087a0cf40d9864906ce158c2cb41b38d8626243998af281cf00543248183270605ac24780e30006162434693b3289a14d44c481b307fa19249c1944d0366098c1ce86a907be10f422284c301ce2e6461688a71e5906ce13582b7087a54ba0c1c16b091e038c00a8649011e060c00185890d1a4d0c381944d0abe09ac883867f0809060e27080e3002a05ac32493b3073a14d432240e38c920b0c07180150c9210bc202851f14c1039e78b9011240a3ffa071c64901c6039c12c8263002a175c9c1818281cf038c93580150c924cbc9c185891d7a03c488c8e8d0416080c07380150c921624078816b088211140f2898903023152071c0150c921dcc0d980e3265e4e0c001858914820f2c0788a490d4e095c16791b308664d6c1d041b38c9206cc88382ad055e1af20d9c0150c924e0c1ab40e3802a19243b9932f2706147c0f9823f0e8a1d3435382b5059e038c0d9423f8c9203a452441f3802a19249c1826304ca09640c141b38c924e0c997935b04d6160ca1f863b14921a8c0bf8a5f0d4e082c2cb83b5257a02560659306802b02543858713002a19241b48363058603ac31384670d7a21ec1ed4095802a119c00a809509c1064655f83a50e6902563a8860b0c0a110432486030c3a551458085a10b8e1af200ac64903220054001868314820e2421e84050122102200ac60b0c0a064434f801526c6110404a816b0c9210f4222840519a648c419e830f047d064622086050c16005461880958d0e1ce430e40158c920da41b680150d26035c04a8aab0c9207cc324828d1419035e28081b2812b0da41b680150d2602542fd8aad13da2a5c19f87610c26035c81e4095868a05ac2fd876521fe206440888170f72201444891cd06da0d8c1a289ff14f60f0456d8191017627cc0db82c502624de200ac34506d20db42d886050e32182c04a82fb0c920054555864903e617ec13e828d86fa3d9406b8adc83e71d8c5854015868a0da41b685b103e6181438c860b012a0bec0b585fb0c66005444a89a113da1ee43d28cd3051a220c1c640958c921c2c389809483e719242fd850104f905ae22081f302d6) (ReplayFast.packedGroup 6 0x19341488143001e01e415f807700520dbc15d950f0a920a1c02b8f69059a143c327848680ef3d24033d44500af019c5234029858a003c03c864d0522050c15f836f063e10a415d950f0a920a1c01793210f8e1f3c3f987950052015ca228469021643047cb40579d06019c1734029858a04c412082e705da13ba007c62b048a1774326829102860a4c2bd839b0476192411f8b931c520afc15d800f1b9e00e459b87c70f9e1f2c3f987af0f2a20ac30086eb0052291c1b782dd063e084c089824105da0bbc1788dfd04c6313c6a38e4702e2014c02b891f0eea01dc110809d066d00a62bd864d048a0a4c714800f1b9e2cdc3e787af007208fc14881430576451c20581ad00b2492c6a381710136247c72790bf1c31003e11f864d0522050c15d9147001e01640e883612a1e1e245b283010119003e32682450bba18ac1498291028608fc3248e290576095c15f82db04260b8472e857b06de0c7c01487c70f961fcc3f0882b0596180400786f127ae395427c853480530a4c326829102860b8472e82bb057e4c848d88029048600642368091027d095e1708e5d0c7e15ec31586eb0b3a0d8c30082790152221c963856d0fa246c46a342458c9a09140a182910c9a09140a186492046192432685bf05063e82122c64d048a192412b9022848b091412bc5bf086208fa122c57b0c9a3f5c14982871c963e6c15f82bb00f24844a228f93106a0c7c1958ead0abe3ecc59b87c70fe6090417682ef1eae04240ea85f48487359c1498d46847f193432490648067380c019824484070eac0ba906882bf02949e59210827f08dc2e14123818a199a087c6ad26b1041e9e892d5056904160c286d302be041420484730ee6052c002850b212614d43a2851a800b057c0c2814b0022113ca208011020e0b6c170858f0009041e0088107036a13c4834410780221aca082c3f5087610ac07d858a815b035c14f85cc8087000413481ae800300d40d78001088a02b2000cef3272e3f3c6e092c3052200fc08280a5073e3eec2218659035a01640ea82471f96000401382a90a0e28ec7e44035885606bc8f9840305f21b0c21d843f006a010c3d38ddb1e023bec37884af15f6043c3654043835e100c09f843b006a10fc8f982f90d86098c021823b04061cd47148df31c5a388c71385950de212bc2448e2503d2048c30f8afb075e041c08b4203852600d60d79369027e10fc715840308763f8c88080f123e61b0c8e284af006a052c3654035a3e64da47f382631e8a165409f84032202471477f843f1c5600d43148fd507ce455a0d7c203035e361a101c20300223632101c23f1aba080c14881988407080c2fd94451ae508fe1938d5c84070e9c32c85fb1b0e357491e893905d108066048d9c83e7064c2c884b917f9033e1878b81019e30544c5812725020cf2067d46b0f5a033a0f5c5c90d2e1b12099c1330ef1005e34386c3002e19343b380110d0e0eec8d0919b06422cf422185e100e9005e1ef86870ece513c2c39447274e005ca5f9553041d079615d82b083af10142158726834f235c2518eb5204e12ac81a419b8d0e1d9c3f386fb0bcd064631b872a82b305648ec418ba16e42140ff917483070afc1ce418193ea07342274177807a216a073c20901cd05be7de909682d7006c0d3416982961eca0b1c91117c104ae1148a8e80db189c036410f80224a5a07dc0170de5038600880e081e300f46dd40e980220b22073c63f0671038e1a6846e81bb171c84a40c78b9215f204ac3df0c4e1012047d34d03ad023632784128103037c36c406b811a1612011c9f901760ef200ac39104450046324801500d608440118011270603a4078860d011e10f4040408f800633047e986a28103004432480e90c1a17ac9bf92b701e2008c00a806b2706023c0b4816704220804104809504d6098415b8441088a1af429085bd099e262402580c70ee5008e22280110c924e0c1ef801500d605a40af816702c6082404a8081083a0ed407480f126fe4d6c06e82c304c213ec150859707220d6c52484cd29fe10d44c4833d24ea26f40878023144d037600a806b010210741da86490422058c00880e901e218349ad804b26fe4adc1008209012a0adc35184090882132c26785170ee62624063c6c305c23152040c01100d603a410882090c9203c48bc860c80d71114008806b002a02041e680c70a3e334c316842f07fa02ca063c06b002a02040088649265e025406e80ff01c613248648a69076a03a40788a49018e1dcc863833b0882496c03a8c55095a4b42071c0110c9210f4074860d08825024008806b0c920054a3b8a370102025419e83fb03650376035801501020f240088649265e025406e872928ee135451b874501c60fe4688907d115e10d428b81b281c7038c035801501ba1ca404083cd21a20adc130826b00d60fec04040e3802a0374a3b806b0c92004451b8597068a1ca404083c914ca0ae206ec08100221924035932f012a005426480e91492031c3b985d70d860374071818081bb0044324806b002a020426480e901e24adc33c90d114fe0b8a063c64901ba13ec06340dd8c924cbc2c487690d190206008864900d6005404a808109a631cc26b8a370e9a037413180910b2e505c1bd86f705860dbc452935a81bb01ac96b8015010219240748265002218342f580f109ae))))) (q (q (q (ReplayFast.packedGroup 6 0x11142c74169885e10c40b48a57085a10ac25d8bfd1c06098c34d90e30dfe09948328a75268224dc0068b4682d310bc52b843104ca41947018e0f085610b4170819303e61abc131906517fa29d427b8b5882c737ac6eb8aef1bb1042620c827c81cb1dbc919834a802b01140b185090716539405080a7004a0b8407f8233164e17542b68169002a155407285d109c1039613582b7021100560b1804507165394053802505c203fc05085090ada05a411985d506d2005439d874716aa10fc15b8747014208cc2ea8b2702da029c008854900aa06742d18109189e1ba407282f0833b0624135819d043a0f7c8fe8080833b127417c8a270c2a4f1c57a84e106e20e342fe953321f24ef200ac163008a0e2ca7280a7004a0b8407f80a10a1215b40b482330baa2c9c1b482db0a9215bc0ce80150e7e0adc475826b087e1c5c1ef81ff088616ea10ecb992a822e6422a896483ff183c0b685351312124419e87250c42176435882e8833b058c022838b29ca029c01282e101fe0284284856d02d208cc59383690022152439e821d056e23ac21b851504d6262421f8717067a0fec17c8d09090905a60088b730a06466ca5785f9096d0096022816329ca029c0508011071614242a480ff04664d8c2ea8395004a1cec21b859b13121aca0b1c04500aa08bc1b3941316a6052c0e181470e7a0adc0b18211014215cc229846b0252018c150925506fa15942ac866b09b230c20b1c1c30296011410d80c5083a30c207ec75d0bfa116206ec62701d622f202ac35b01ba0674829873b068202940b482b7106a1594058873d282608bc07e81dd021a442402a93ac81fb037415b819d20a61cec1a088352826058c52182ea81bb0374a20884701460d0439d8395046603fa06ec1ff0ede22dc1758003056e1524470868901ba09ac1a8848681bb03f466580dd0cb907fe1758003056e00440b182610e761b9c2a6839504660e6c47081ff04d601bca38834d10de110c35941ff856e0bac130873b072a07fc1c4439b85d6098439d839503fe0adc0018cd104d60e260b182eb11c24a040844261856e152400180fd07120984135873d0e9252a21c4c54901fa000c0b1834103fe09ac1ca873d129e13ba130c549106a09ac2af894f04c1058e3b5835f0dba0044843872102c610348d141638dba0d7c0b18549000603f415b90b703fe537c85592b1106a17bc135855f19750df60ed82e4857b0af417c437387060a2a1abc4e705f10d4684a8003295d062e83786dd03150d3603c81ae8133088404c434b924a1d5a1a4c6690e410c9e193862c867f397c6f58e430e5e352219dd0bf0fba1d3c94c848e867351c4150415f8b4a23fc1ed411da17e522417340bf949633d4535408580e21e9c361840309162bca038c07907be01c420186b10d6a00dc58b901880e3100c0428d5905ce004405f83df023a01c458b8ea480e300441ef8a3d1d4e098c73a9301273a01c4143829d02be47a208ec0110b1e0b9c872811d0116098c8e08ab906f6374c539828a810b0f7c01c8085080600dc98082631cf1021603c81750d861dfa03cc33900f201bc02180850af202441ef826304d20ea47608efd103e20842ca83fd0fbe1e1c8528ef517de437219cc07900de010c1ef8b16810b01e4037804300220f7c58b8efe80f301bc02183a7002201e425984ad06723fa4a438f011fca0cec042817d02f618b4494874128a10cee99e82931c590ce60378043093612b403c801107be0244170806f00860e9c70e927517324cf477c432f989e09aa061c53301d2429a05cc28b014a0314061836f0ac20cbc16a83cb0171042e341810a84f709ec5664335938217f417c43278026006c041849281a30a7414540b7816e034462340958e7a11aa007c00f012907b600781ec8323003c0c840cf801e033a035c00f00d50c86007873083af003c0eb40bd801e02f2180c00f06a10bee007834a85f3003c5784075801e01d2178c00f0de90ba600786ec85af003c36f4093801e024a167c00f0b5102060078080859b003c20740c3801e030a165c00f0acd0b2600786b8858b003c32a42c3801e3efa160c00f0c6d09660078258857f003c30c42bb801e181a15cc00f28d50ac600782d681bf003c06f42af801e42ba152c00f26390a3600792ba8517003c161427d801e1012133c00f15b9095e0078a0c848b003c4e54243801e0df2120c00f155508fe0078a2c8477003c49941d5801e24ba0e8c00f161504fe0078b0c8273003c519402b805622c2085c423017317e41f1409d883e0c0a046d23127b2432203cc63d008501ce7828ed905163c82033c9f50a91006635689be801f11cc039800f0c9a192409c80191ac6305421f806680e701cc234847327a2543a03bc3f30a7501ce1fe801880cf14f41f983e7052636aa02cc28f1bbd015e21880b88053352c07882931ad5003e2398469001e0064a87400fa7a2098c31581e7001e193449d400f80b2193400786491b6e543c315846908e6079c9e889e0801f19342bd829102860a1c0078029035a016406280cb03b607240ea950f057620b4013811100ce015c7bc406781960314039855f18f211a403140579af63a0c0b891aa805301640078079050e19341488143057e00a40338f788053192432682910286003c03c82bf00ee0a1c0148057288a0b6c7b440578c92) (ReplayFast.packedGroup 6 0x3794252843b0b2100e6002804f002200ac37f8e03004e0e0c2558de5007215fc3fe80498056013c008800504c61a6a013c027009e00440028e0304ca419402581930d5e098c871802b0dfe2174173903b05160ab4162803102d2008441e93130dd6194433582d31bc9009e008804f000a00ac13282630096380c832819321c61bfc42e80270b323792013c011009e0014015826504c6012c701906503261abc34d82e704b204b40c286c30092009a025c005009e004401586ff1c06098c34d90e304ca012c5fe934114ea24dc006875280970a2c12d82c9009e00440b4858d02160b24025867b0d0208d2025c28b04b616341f1804f002209940b48ea90d1901260258c5f076a26ca015c031009e0044002816905c2380c0158259058a099413186c314ca02cc316402b80560bb41c180050062013c00882e10326380c16d816904ca098c15b906521c61abc18b88010ffe209c43e886d10362ff43d480491dde0ecc183402b800a00c4027801105c2064c70182db04ca098c15b906521c6313c357929d0f524f7c5ea83990b2621dc490802b02c500c6018804f80a607c402782a70516004403182e3284a0b9418594a9072e019c3b580e70a85019e00281690022099429a844f0b1a1a3427f86c480c7014c1538c4f00220014132804f08ba3874131828b0706018c16f82c70d5e4a7429d807702f20c7440087ff104e1f3443e88850cae462c1448de1052a3c82031c05303e20a9c0088005009e0a2c0b4891b00ce1cf41ca823300c6066c34c8183054a508c26f853527d6534c1ac85fd1ff1018e153828b009e1cf41ca8233000a098c008853b1c3a0994031405980b238ba033c053054e0a2c02782eb0cc6019c1c9876f0ed64a042fa406791ee0a9c243801b16b5014e02782a70516014c17182fd05fe2384159878924861ec2029c2a7009e09941458053124a0b7c323405380220014132804f04c614ec70e805300c70f4c0bc89cc80a70a9c12e828b02ba08cc494862c809f0a9c145835b0e0d00c600880051c1d00660648c0c800b006421f8005000600c41ef804f0516098c15384090772119c98c80ad088a02d41708053048a0d7402fc843136d014e478816f050e410c5cc92c2809f006400282dd006210fc002800304c610242d682b700be20248264031800a1114001826300620a9c0f68055242100c61318005000605a40188ea90a06141438181908063098c002801905c20614986401980320154406800500320054171866104c6000c21f8011268201541c181b520d20eac6ad803102e222144148783027606b42b784dd05b1006621f800500060a2c13182a7088a0064018cd5b036a0fc47c481431f420a0c8914019800a10fc131828b054e111400c816d1ab641a40019341036a096c1d082c5059202d40b490c5126e22140058053103e20a43f087d100c6013c0188a151e0a546c76a8f0708a2023c61740319ab6000c9a081b5110a20a43e8881f0fc205b449b80530016431401886eb00ce285403940678006323a027c169000a000c131828b054e10fc22280191ab605b49a081b5218a24dc0058885103e1f843ed804f00a6034c018829d016a2e6403386eb00e630847928ee30bca30bc1388197015a0cda039cf890b660f145f688430452136c06b406785160a9c002843f04c611146ad8003268206d400c816d126e014c8348b9900e605a416283a1218a002c442881f0fc2018c3ed829d04b60b2403385b317da4f5c228808f89f243ac0c2810523e251e2033cf251dc617949ae827108a20c7c1ee841124b5018e05a8b8103ce04ac0cd827b159a1e040318a3f17c6023ca5040639fea339c7c5401985160a9c002826304b210fc6ad81b520d2000c9a0817907de24dc00680190756011e09180fe80330fbc36a4005887e0064175801505160a9c12d826304ca0b041628259008a05a402386c30022163c0da90691ab60fbc0bc8b81209a102422185230bc61acc002928e808f0bac0e78009008d0066131826500c60a2c12c82c505820a9c03381db03c227d417381250031011e065809e8033061400880471d6e0062023c047013f03140134067887e019c00880450a120994a21806305160a9c13182c502d2163c05c84430dd60044361809f061e06bc1868cbf037a4b0a04fc011013e25ac2578f1d0147406c1438f94813f12b42598f311b722e62033c263030a0044031828b054e098c13282c502d2110c2b782e700323adc11c8047023a541c11340198d860c3c6b98659061a32fc0b9801880c70adc033806308c60d9c00a82e7056e0e441c780670416027c17f822304be0994050856f0c824d4c05180110b1e131c29a81b2814700442c784c7023a543204fc055032a0d9c2b7875680cf0054173838f0722015415b806704360bf40ca892280cf110c0e4801505ce0e3c4f78055014606ac27c82b704ca0e44104806721da1904131865b212205a40ce8747259e144c176866b06d211142c7846102d2111400a8055056e48441c1826304ca09f41ef8eb703fe027c1178da5202e3a9c5f28f1a845f48e479987771e6d07fe6b992c3197e271c4368ef726763b4a04fc5df013e14441438ca90eaa08f4122409f875a48e440f88290fc21e0c18a831703fe3c8c04f8ee083ff1ddc916820c833b005417380551246097c17f8223098e)) (q (ReplayFast.packedGroup 6 0x19c03f832b21b601ca03fc0111c6101ce145832b066609cc08b815906c60a2c1558235044603642a9900880cf0a2c15580050e360dbc16e833304e6436c08b823502b2088c06c82ca80270004027800505ce0cac55c88af15e50006134802b00de0a2c00283a70002075c13e9493292210ec90583010022374c0d3830e801b00ac145800d0106004c033821904fa0b2c29980eb0a5e08d40a48b2280cf0224145806584fa189c07588bd269a308a009c361009d0036027802b0032003400983610a1a51c4686826900de004403280670087010c1f6897e80cf0a2c00283e500ce524413f855f0aae15944ac91c105b21a3408c406787720f542e980bf08ea03f41c04065800a0192006c04f0a1a51c4686834504d200ac037828b0032004400291f9070a018402e8b95039a019c173809d0cde09348ce836d06c20afc853910900e6174c05f83810c260032039c043074e3f32033d1f9009e019c1b08061009e1434a388d0d068a00ac00c800505b20afc90b85650cca441413f82f701b6174c23a8c270701019e8fc805d009e00ac1458d0d070a018400283090e9a0ad41958065857e09f2027c02b0516013c03181e32619018e08182e305d6198401f800519a215bc2a4852b28e21d343a391111175013e02780111c1e09a422e802b0516006400283ed00a627c44f3827304ea09f498684e1042e020c377864280a707a4026404f90ae4c32026c011051238bc1498fee8093004403b845c80570adc1df802b03a228bc30a80d513ba00ac51781d10aa6283c110912f229e2a243cf835f031500ae98681d11936052c0138a2f161e3384544402780aa246a00ccacb00321be49d9828b053a09ec0d68011000a009c001826900560b9c1758361007a01241948f450cb23fa402880ef17663f743e3826f242d012600c81ad15961be413d8027000609a4015801105d60d8401e93b305160a74002804901e23d840bb805108aa2ed44814049803206b456586f904f6009c0018269005600441758361007a0b9c00280491aae03bc55c8dae809315fc008800523621f3c3ca80491cee05c423f924c809300bc91a403d85ce00440028d691d9e3bfc7378f3700a205c43e284ab15723ca2015c5cf04d2000c37c827b002200140158d691d9e3bfc79b814f06460122015c5cf00061be49d9828b04f60044002814f028e0c8c015834503be0d840ed803d1c62297a01ec28b00220aac31381f3057500ae2e7814f06464ecc145804d002200f470e8269007a00aa026c0110556212201ec14f02964ecc1458005084e04a4240402b802200146fa8003002214ec163805123c1009e565801927660a2c008800504d6009c0cf81030296129c9ab81c5135e3872013cacb00324ecc37c800504d60a2c14e827b0022009c1758689076e4d040158ecf1e66213c78d402b80224d0414e800500563e345cc8f50805700440154027959600649d986f9000a09ac145829d04f606b40088027009a05b41159497017a4d040278f8d1d72405c8d5809b1802044481592730079013e00880051cee522c7a8404d804e006456586f9000a09ac1b0827b00221434250804d240a219c98087cf1eaa209c3148bad1ea10136a38801120ca09fc2ab83b700572e6480b402780322b2c9d986f9000a09ac13d80111d9e3ccc737859500561434250802680573ccc0d6816d045602f49a08f1b0b8204ec440402780223bfc0028ecf05160a74013803d0d120edc1168f1a804f54d443b887f20c2209c12984bf1e4218a478d4019959600ac3438acd04f619bc0278027056e288c00c827c804f079c06b804c80332b340f38027115600640d0404f959a0d644fc404d951e012e0ec936a805700ac13486c3159500ae565803900560adc00e82d70ad2288c1ad8027159900ae01c8acb0b9e000c00880050056066c175827b17c6503c7e18f4d1ffa06640d28fee80570a2c01c8acb0b9e000c0158011000a012ca07804d04f61d9c360836b041e1a5495990bb0982178403a404d8b9e012ca07828b00060044002804d0ece1b041b5820f0d2a4acc85d84c1264e0e9419f404d8a3a0302025c28b000600140258a470061012e00182e705161d9c37d81a9030a0dac063853f046e0cb44da82ca8093069478d4039800a09aa018d49104f900ae565800504d600442d880030c3609ec015801d17c601947fc402b84f6079c1a2802b056e288c30a803104aa019400880051e5e36cc7ad8fe3206a1644028857f002a493434e4031959a09ec0f394dd0c622b1a015c34503ce2b343ae827b0022001406b836f005653744778f2f1b663d6c81a80510afe21e47c08ac68057042431c402783ce338453b40198a3a2e42006ca8500310016006804f0022001470186b504ca4192006c26300720014027801100561bfc7018031004e0e3c1c1816921c61a6c81d831d0ff620043ff87e10f5e1e543e68049175e01f403f87a9001a01342d681370ce602ec19d84f91bc62ecc433819300064192024c265009e00440028c5e807300e4002804f002200ac37f8e03004e0e0c024831d10021ffc3d787cd0096098c81c404b827a04546f293211f3a0a147284039800a013c008802b0dfe00e40c9800300962ff42548de51732098c53a404b800a013c00880390326000c832802b0dfe380c013838300920c743ff87cd0b4e) (q (ReplayFast.packedGroup 6 0x3a40f3812b151e2b1c53b81b12615001e4fc80130d5206ec1de801d01ae004c0f387610d522a3c489890f15820b3c55d90490aba02dc40c81f501a6001c3dc84eb026606da00ec27b004602d429982190033004c354930c802700c4015801302da0a2c14e801d0032004400281a915da0ad4029800304d217240c2806b05b613140c4806707de00a4259807480cf13dc00880051b82022403382490f9a1ffc44e8df705263d42033cd611d8a014417788c1049d014e018828b000a00ac00981a915da0ad4281816d053a007400c801104d61b0ca27807f24160b7424c84a1268209f408d86c50eb2019ca088dc1011201ec04784b101263b142ca80528127044c008800504921ff48d587cd015e1ffc02e889d1ea1023e0088dc91d4e0a4c733407b85f216d4029807b1ce902260088faf1c2e0a4c774407b99f2014c762406780220fb41098067096a0ec4844881c80cf00445df40179e6619d475c401380ce00ac343801901125074018828b002e0014135920b0a8201ec00e850d0022004c03f82a904fa116c10b844f1d4207f49d48c1900e9022617c84e9048901ee0f2849680cf005c361802a802f004c001802b00620d4400b843f003a023c19582db051600140eb843b00f6019c628809a802f00740478cd90656000c01580310b920d4400c808907de0b6c14582a90b620044002907b04fa0d741229395002e019c0c093a9186a22bc6078a9e811f000c015801901120fbc2d8801d068a004400294b305ce51140fc8093031237040bc835d048a005c04787fd04ee303c14989911bee0bbc70b408f803200ac00b82450022507478d4089811200c4145802b0b92000c00e8005011e024c16d832b03ae01ec9d4809ba6ae374a03dc02b06a200c414581d70876019c628807a812700ac00185cf281e0b9a047c011006209a4001808900520a2c154802b06a2173c2e4801d003213dc04790a719b217dc8678483066212dc328866d04364ea42168d330fa60b4c14986f11a89023e0018011031200c4134808909ee00a40d7828b055200ac1a8919b0b9e0074049808f05b609f4227846503be08dc0338275066213cc25b821b024e19b2049c4f71a7235946b08d6904fa177425983b108a21f5492c4089806209a40d7802b06a2000c145801d0022022421f81890076023c4788d69088609149d5941c811f025c00882490f9a21d491c8da71b4a355433b81750bfa0912044c0052886466c213407f8056007417086c2802700c4009407381da09f2033c03100560074008836f046e1d9c17991a102bd017619285fd0485014e17783190fee0942018c05300620054015876f0032004402e8bfd00ce01cc1b58e3b07de0ffc8714073803200c400a805300ba019c0088bfd00561dbc35f8a7520ca311440340678022000c125405d803a00ac3b7838f056e09f41ad8b9e80a700c4080802a806300741c7802b0ede00c402982e7065602a41e38fb91245014e02980688063014c018801d071e00ac00282a1087e02f41c1801121c6380c34d86ff032610ac18e843b0ad24ecc3fd88010ffe16443f087af0f9a12f4947844b0a720a6a029c01d071e00ac01880bd0032004413487010c52143402e805b056e26e4126403180a600ac0188687000600741ad86892766060c033807300fe004425d824709c63aa4381407f856e00741c7802b0ede01de5cf827c80e70044010856f083612ea033c03100564ecc00e82dd06b6014c3438003071e1dbc00c80110a6a019c0108d0d034604bc2b7841b03de074c126406780564ecc01886870a6a00741ad80530006004400280670672143420d803280cf1a243b78083011207bc08b9273084207ac2ba405380d200c60158fb900560dec17d401d80220074134803108ba00ac00c83ed00a61b0c90580578022015a018c01d04d200ac01f8431006222dc9a18092806310c401f82690516018c9a180650125007600c80110062019c00e853b07de015e1478059052a3c6a00ec067006200ac002801d00ae0a2c150919b05ca0bac2138121008a0e1409488bd04f9015e015803100ce504c00ec00500ae007413540578336110c002925b1872015c15082e5217e0cf2033c43f0032004403b806708b900c600c8011006210fc03b814300cf000c2c3940f05d500c60cc802b00320014573831b000600742d0919b05d60a2c018804f2922041a027c2a9009e211a018c3ef009900ae015828b000a00c4000930d030a420426280050056000413582b9261a0614034828b00ce01cc846801104fa323457990c90bc101a600282a080cf0004002826b00560a2c000930d003201cc0348067000a01fc0ad831b06de09f424f949080ff000c015828b00024c340c28073046a4204008800504fa116c3139491098a113c28585e115e501ce002826b07ee075a034d30d00020a7a033c02b155a0d4c000930d053e283a027c1cf132a01a429b401b86520fbc6e0400d800a47041eb8bfb0036327c0b24001809e019c015800d00e60dbc198828b05520004286947104d2006411b823509ea086c5c3870116663f3480492e70d7501ce13e802b009e00040028363088e0afa033c02b00270a2c002803080030034015828b003200140448001001e14aa000c26900320044000824b0056020c14582a901e60004006804f04d200ac00c80050026) (ReplayFast.packedGroup 6 0xfec29680a51c7a005c17c40a5a17e1e2c59e80fb05cd02760138011013a027e2218b68813b06b404c805f0516009c00c80bb000a14ac04e83b508860d1475b800f85f2119c0074099804e006405d8011035a178c04c844300b10276002842728810166163800517e214ec1358e1d00f6069402c40998122022c9a4405f804e00443b58be106d21c8417580151c1e0adc92140298cbe09aa013c0270e120b74388868700060064002826b00f200a4145809101162994951809d0d1610ca014c369004f006404c81ad0052000c002801108863fcc013826b000a00fc1cf852b040600541454027802200a40d6801908863fcc002805f007e14ac013405f848a00a400c800308ce02ec11082f10772017a014c0190052026604880688053004400c80bb00062a640028bf107be00a404c8ddd05160a7422e80491f19026634383532589010e021807f856e0082021c0bb044203548a780e30f3d00a6001800504d6088415b806f0022383c136868700420a8c15740198052018c1b4806300524d8c00c402980260ac40038021017608848a780290f4a225456183568053001c01081e704f64542013c28b003b006c63d801b0042326c4be8043003a24544cc401b803601fc0108005048a18541ae80d506f2273c4e6875d0bfa43748e0898d0d2200a44cc8055004e188c29789bd139219c436781f7278501fe010801b048a18541ae80d50ede175c362868f139e1d742fe80291332414c013d3bd12f9006e03f80270ac6095c0488233004e061c0a98cd300d20054098800500220f7c0108243027e075411d81d101aa02ec1ac873500f6006c27b80b1089e14741fd837701ea37e40c6818f0ef1009e04880110042026402a8027013e28441928b0f0176334c09880690e6a01ec00d826d0162421422787ef0a3a1ee43d281b8813f009c02a80210c2a02442fe8069013e02941df845713b902962fe80210c2a00448e285b100f618bc00d833f111609b405d906f22b61b9204fc61500220d1c50791c50b6218bc371801a804f052c01340998042024478980910a32004404c809f07d62a242fe8cd30ac6005403489e3238a02ec03d833e813f338404cc3251606299c54580d502ae46443f7856301322842049c011000a036c0c9821521c606945fe408982e60d3203fc5d70f260244197832080430dcc50e8a2700fe00840498a31145e4d8c802402180fe289c1b98a1d004208fc00885fd01120d644eb9413004e2384517814b0616285c338898305be0c447f4408980fe289c1b98a1d00420f6411f80110bfa015471b80bb13ae504c0138a2f0296401203fc373143a0d6c010c02100fe31ec4c14081800a1aa4044407f804201fc4c1856306ce058203fc0211306001403f801317ee28ba03fca19010228c41ec823f13ae088405d85fd00fe445a04dc19320ca1abc00940218042024c42a8a2e81271aa4518868724d6004a010ca19047e008404993b313ad024e2fe875d026a289a010c3d9047e17f4517809313ae00845134093945e28641a7823f0bfa0014008816d06ce3f0c8f183112382285a044cbf7002502063b0875b027101fe2928a2680f7100413e842b288e47cc0c2858700261aa41fb85850586167c108930880eb1aa438e924880d71aa4009406785620b345564063800e0a2a029c2eb270a0b8a027ca0109d6283a021c35d225e0912014c61506f21d7436881fb2321008e1df819b064900861ac8a9b0f7622d200ec983003a09144e6876106ba02ec10f8781225e453c8a889cf13321e7c02a835f20de42141369376803f0f0c724401d88ce26da00bc365001f318c54f400d802235841498da4800f0034007800700220014135806f0086004c007800d000a0adc135800709ce005c00886b50d62008c00e941124720b74009800509ce1aa478894b1061d007600986b50d62482c011400d801e004c0088003001a006e0c986b11c050036009800709ce001c00782b704d2003400b80130d520b6ca23801b000a0c3c86d89c48037004400d400d802e004c354871d0556000c15c826905ce0cac13f802105b20034040400f802e004c354800f0e3a000c00e944503822f4a00ec00f0d0a09f2007c017000e001401c847d001e109a00bc013003e012421f8013003e0074024803f009e47e40308103000e00447888cd7052200a42dc8017202d013e00e8013003e0124031803f00c9012600883d280530074003803f00c601940248012803b007c0038029003a2b9a024c4ed04890076008801d0a9500c62e983e5005717f405f4029800e007c21f8048803f004c0088003003e387435882c6803f004c00382b704d200a4154800305d61aa40528847021a013c26080cd039e070c0708167003e10fc0678d88805300447078d5b07de10fc0da402380224f4c79a401d8522151a003c2b7000e2a3c1aa8acd00261aa456088b32619001e54781e700261aa40dd83bd29e2001c00e8acd10261f94002827d292209b43f88023018627e2011c0130d5206ec00380111fb2079c00986a903760ef4a7888130fca001c002827d292209b414c8817112218cc2db87610c6a18449c5925910821f44011401d800e079c00986a903760072011c299174e0a5a00ec355070e205c44888131112043c319400780261aa40dd800504f609f4a48826d000e14cc89d83bd04f6)))) (q (q (ReplayFast.packedGroup 6 0x1c5cc8017005e4c843e687ff004a0024019826500060b941498287005a511401a4007802e009401b803300060f7c003800905ca0f7c000828b05ae00541c8835b01262e7c1034037802e00bc99087c720c200240008c1500760a7413283ef07d200da01dc017000230541ef80250012000c14582e5002a0e3c1c8835b00ee38ea01bcf4f1f8e3eb402882ef049d00d60048f951e7a3d9c0148f6e805b00247228df71c3e385c014c6b102f22272012c001001201a417340098012005e03d8032801300240198003002e001c1ef802d0022000417585d7004e00942e585d1053e00a2016c01100623db416340298012005c00383df05d604840028001005a00dc0a7803505aa4fc40144035802e001c1ef80110012495490b8565006a07745e9833d061e41a201bc0110002009c70e86bb00b100b60048017000e0f7c175800505a200b488c8035062601140e781c3094e189201ac0110062178458b4017802e0b7c0048001051600940088bb9031209243e7882700020b1c29d8c750063015c026401fa16e3124978401780120bac0008068801700fc6a0400985b60b740048001002e2e640054017800206140088189000a0874a4c8ab9115e26f2005d07b035e05d46aa400987be00440c480010012002c00b9239006a025a00bc055056e4844008801325861ac4051400b87be018a004c009002e0f7c01b40098022005c1ef80010076062412487cf0f5e1e5400f907b120601f400582650011002e73c85c51ce90026000907b031200ec12487cf0f2a0f7c03e800b0f9a21d43d787c70fc2163c204803104d616b402085c50011010675b88af085a42fc94d84f90bb6105474f8599200d005e008801700820fbc01bc71f162d00d6000803b04921f3c413923910da00dc13280348083000404b9238807f0f846a14017802e00ca01ac8af15720d6ca4c80728067000401c4031800200ec01b90170d423a9200fc001001b00346a04017800e004c03a8bfc80133564106837e800300240488001001201bc00b803526d201ec0be817b029644041db85570ad6018c0b0835b056e0a0404d401780120244000800900c6004463d817b02fa052c2b58083064e02ac494844f01be194c29a4009802e100c0008009002a005c043801f06ce504ca8e852f28320ff4a478c30803f005c00482b7000200541ef8b99002201040a892c7260a047c23385c3071e520c5fe4009802e100c00b80870002011c000801707be2e64145806f069a004404380090cce119c00f83fd055e4b146188c73051e00c423a938b0701007e131826924d64d0c1fe82308013000400b83df17320a2c008804102a208dc00482a917f9005e000864b00c2040c134806f0022005c01a910104fa075c0b5809a802f0044000864b00c2016c081819f28e2010441781c7089e0424a0c85290a81000600b8403000100662e684df054a417c1aa85fd0095005e00080910002022c1ef8b9904d20044037834d04c60ff400c82b7003a005c0aa81750d6a3a9c8ab8291050e023c07c86c723d1006600083fd08ce0064037834d0b9a30c415792c518e61d9423a8381001e17cc01882f4803300041349343289e022c1ef8b99002201c413183fd00320a2c00e801ba766060c27d8581001e4faa00cc6a926820a741188471054a137c2fe90171f1a3d4200bc1751d490006000843f0002482c03182690002005c2a282b700de00d400882eb06b6072c04d4017a416343417582e7002e4c32000c0010032006c0b08081046600fc1b3845f19a202843a5401b803200041458263007e09f4224806507150066000826900c6098c15b816104fa08cc008839106b62e7c01940019a1a51c4000803f19a2332c2868061003201549d7809500a5006614580dd04f90006035947104c609a403182b700320124000401980220d6c13c8032802f0d6c072400f803e001413581ad003601b400f8017003202ec00185d7002217441ef807b004e010c0c282e7068a15bc22183fb1d6e30c40078c7300aa0adc1c882d9051a1d5a021c015008a510c28480a70171009e0c4800505d6211c23d8d5b20d206d40288f6a803701b405d801f002e00640088221035a009c15b80210036453c3cf906f08f209b48ad908504cd009e14583df000a004413582a10c12175c2e88059012608d4523836f05b617c413a85af0cbe19f471e830f2a71007e037801907be02ec00280110442017c02183fd004e42cc2fe8781003e37fa013c0430032101c201805f00de009c002801104420adc01082a304da41945fe8e0f00661e1417081928087017c013806f002e015401f806700862a2a033c0bb01ee1e9444a8005044206b48598c0d0042183c295405f80de02ec07b87a10f6a009c00b8019027e0d6415b82bd0035009e00c806f012201e4013926b0cde005c0d69509017603dc3d087a30f4a222440b889500be32c49e0813e80bf2abca0f8240804f005c002806714ca44348e089a0802f006405d8005002208840d6802700be0a2c04c8345002e01bc045826924d60214098814101ee07d43d180f5102e14745b4852b0e6a0b3c556406d88ce006200bc099004e004404e8017007201ec03683631c6101b603d8092802f0014135809900be0a2c00c8005002e52440368363214d005e013805f013a006405d807b01321c541a280930be2) (ReplayFast.packedGroup 5 0x9940c48185029a051401c80630ba2172c00c800900160b946249111061e017c94d8057242d002e006800300f600e4008800102da099413481850312018c00c82db21b60c3c02f800906c6423400590a707f6185c046400b80020034134801104ca01ec001800901a2016404f809280130044000816d001a0994134818500f6000c0c480630032172c2e88039028a0a7c84680d1046a002416d836f21b615840238333061e012c2938acf00bd0026000829f211a003400b925b0aee011c956865e8003018c000834d005e0344002826b054200cc03d802d008231d440f906104a60fec0214001802200e4031802f01a20014006800300020f9401e8008800301ec01285cb0ba20f7c005804d0002008417583fb0056009c0e781c3008a014c312402b8a7600c402881be804b00d4015803b034a0092000c5cb0ba201ec1ef804d0cbe0084000830505b61d140b283030232082402383428003469c0308055035a0d8419a80008073018c01785d7007100f602d8c30805f09a4006c00d00c500661ef834d0082341c01940178332006400b81a5005d00a60ba86b50051007614e801c8003000401e40618002122a010d1190041017e000849c80b754dc010405982fe008202bd3f10041015600088f080a7129c010405180023b1a026d2a30041012e1558020808f09d4010404380023bd2020c0011de500fe0008f328077000478d403780023bfa01ac0011d9d00ce0008ec0805f0004761402d80023c02015c0011ad100a60008e6c804b000479b401980023c3a00bc0010511003601c800d0516024413186c30cde4d0ca27808b07fa08c42388018801b00e4048828b00f2517c532400b8056174a004c475001e2762003c0890cb100060008445001500060008007002e00341ef8b991b4a00241fd803280130f7c5cc8007000200246c0800b081209940018443005a369c6d082050fad003600080390016002400182e505ce511400a807280170044000803300f62ee41328003031209243e39061001600341fd802c801b002c1ef8b988017002c000803300f62ee4001818904921f3c41387c70fc2001c13e8029001a0004019807b1772000c0c482490f9a1ffc1328007035e002491c84e90966139c6c1889d1ae1002e019807b04ca00045dc8003031209243e39061005a001c5cc80250526002a016c001000e06bc0048d6f1b02217c6cd40298002114422d8bad1b4a08046a040078022001c0178009002e00cc1328003031209243e787cd104e1ffc0148bad000e0024017818904921f343ff83ef00533f3c7d78f510052406a012c00900021f4c5cc8fcf1f5e400c42f8f50800f)) (q (ReplayFast.packedGroup 3 0x4400381d1141e2c3c1b385fd004a3872004c6a90bae004a003c00106d21dac00f8be106910016000807f000e000400286eb06d231ec011835d09d60d92002c001000a004402e8009077e002c1de801d08ee47041ba8311006d002e12180110b7200fa004c0010d520204009801b06b9001e000807f0016005c000801d001e001c64d804e800f000400e8225001e0014135806f001200640038015009100660e890b3161d005e000800b00fe0004007800d8ebe00041b4800980020d9c1ad80091421002e000800f01021dbc9d9818311e64faa003c029000d002672c825680030044006807b000205b4068800304d2) (q (ReplayFast.packedGroup 1 0x9940048011001a001c005805c801b009401b400b8002003c005801d0019002e000800f0022001c0b68055002a11e4136800b05621fd4157400b8002) (ReplayFast.packedGroup 0 0x807f000a16c403d800304d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33485 : (runProg 6 (evenMask 217) (s33485,get4 s33485 0) p33485).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 51] [30] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33485 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3586,Z7738,(R u1 Z3 1)⟩,⟨(R u79 Z743 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u104 Z1856 104),(R Z6196 u82 82),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2774 u38 38),Z6931,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R Z167 u20 20),Z3800,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1075,(R (R Z5694 u48 48) u112 112),Z1075,Z1075⟩,⟨Z2102,(R Z6459 u92 92),Z2102,Z2102⟩,⟨(R u90 Z2995 90),Z7078,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4522,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1387,(R (R Z5858 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2304,Z6620,Z2304,Z2304⟩,⟨Z3202,(R (R Z7237 u82 82) u92 92),Z3202,Z3202⟩⟩,⟨⟨(R Z613 u108 108),Z4920,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6068,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2551 49),Z6808,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,Z7435,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3633,Z7796,(R u65 Z28 65)⟩,⟨(R u15 Z760 15),(R Z5466 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1906 102),(R Z6225 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u127 Z2847 127),(R Z6973 u92 92),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1151 u24 24),(R Z5736 u106 106),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2141,Z6495,Z2141,Z2141⟩,⟨(R u127 Z3061 127),Z7131,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,Z5960,Z1452,Z1452⟩,⟨Z2355,Z6694,Z2355,Z2355⟩,⟨Z3225,(R Z7263 u82 82),Z3225,Z3225⟩⟩,⟨⟨(R u79 Z656 79),(R Z5005 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6099,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2623 113),Z6844,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3393,Z7486,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5600,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6263,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6998,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z275,Z3903,Z275,Z275⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5773 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2189,Z6546,Z2189,Z2189⟩,⟨(R (R Z3120 u92 92) u108 108),(R (R Z7176 u82 82) u92 92),(R (R Z3120 u92 92) u108 108),(R (R Z3120 u92 92) u108 108)⟩⟩,⟨⟨(R Z485 u26 26),Z4740,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1497,Z5996,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6721,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7330,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z697,(R Z5041 u106 106),Z697,Z697⟩,⟨Z1787,Z6135,Z1787,Z1787⟩,⟨(R Z2671 u20 20),Z6886,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3464,(R Z7640 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3742,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z969,(R (R Z5643 u48 48) u112 112),Z969,Z969⟩,⟨(R u104 Z2010 104),Z6334,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u113 Z2947 113),(R Z7038 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4174 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1333 90),(R (R Z5834 u48 48) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u44 Z2250 44),Z6572,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 Z3163 127),(R Z7199 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4864 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u90 Z1532 90),(R Z6034 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2531 113),(R Z6754 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z7397,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z717,Z5128,Z717,Z717⟩,⟨(R u44 Z1820 44),Z6166,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2713 49),(R Z6908 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3524,(R Z7682 u92 92),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z7755,(R u1 Z7 1)⟩,⟨(R u79 Z747 79),(R (R Z5179 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1868 u108 108),(R Z6202 u82 82),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u102 Z2793 102),Z6937,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u84 Z181 84),Z3823,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u22 Z1084 22),(R (R Z5703 u48 48) u112 112),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2108,(R Z6471 u92 92),Z2108,Z2108⟩,⟨(R u90 Z3006 90),(R Z7107 u92 92),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u88 Z393 88),Z4550,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1392 u92 92),(R (R Z5865 u48 48) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2326,Z6627,Z2326,Z2326⟩,⟨Z3210,(R Z7244 u82 82),Z3210,Z3210⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),Z4983,(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨Z1629,Z6079,Z1629,Z1629⟩,⟨(R u113 Z2572 113),(R Z6820 u92 92),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3337,Z7441,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3641,Z7839,Z35⟩,⟨(R u15 Z766 15),(R Z5492 u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R Z6230 u82 82),Z1923,Z1923⟩,⟨Z2855,(R Z6979 u92 92),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R (R Z5743 u48 48) u112 112),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2145,Z6504,Z2145,Z2145⟩,⟨Z3071,Z7136,Z3071,Z3071⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4680 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,Z5968,Z1471,Z1471⟩,⟨(R (R Z2370 u38 38) u48 48),Z6700,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3229,(R Z7281 u82 82),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z660 79),Z5010,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1733 u38 38),Z6108,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u113 Z2634 113),Z6853,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,Z7586,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z888 u20 20) u26 26),Z5606,(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u102 Z1968 102),Z6280,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z7007,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u102 Z288 102),Z4006,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R Z1259 u26 26),(R (R Z5783 u48 48) u112 112),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2229,Z6555,Z2229,Z2229⟩,⟨Z3124,(R Z7182 u82 82),Z3124,Z3124⟩⟩,⟨⟨Z496,(R Z4761 u106 106),Z496,Z496⟩,⟨Z1503,Z6007,Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6729,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3255 127),Z7344,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,(R (R Z5047 u48 48) u112 112),Z705,Z705⟩,⟨Z1796,Z6146,Z1796,Z1796⟩,⟨(R u84 Z2682 84),Z6891,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3489,(R Z7646 u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z5650,(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6347,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u113 Z2956 113),(R Z7047 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4422,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u44 Z2257 44),Z6587,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3175,(R Z7217 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u79 Z557 79),(R Z4887 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u90 Z1539 90),Z6040,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2538 113),(R Z6762 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),Z7420,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z721,Z5138,Z721,Z721⟩,⟨(R u44 Z1827 44),(R Z6174 u82 82),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2731 113),(R Z6914 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R Z7687 u92 92),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,Z7763,(R u1 Z18 1)⟩,⟨(R u79 Z751 79),(R (R Z5189 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1893 u38 38),(R Z6211 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2808 63),Z6945,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u84 Z187 84),Z3829,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u22 Z1094 22),Z5715,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2131 u106 106),(R Z6483 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),(R Z7115 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,(R (R Z4574 u48 48) u112 112),Z406,Z406⟩,⟨Z1404,Z5872,Z1404,Z1404⟩,⟨Z2340,Z6660,Z2340,Z2340⟩,⟨Z3216,(R Z7248 u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z621 15),Z4990,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1647 88),Z6088,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2594,Z6830,Z2594,Z2594⟩,⟨Z3353,Z7450,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,Z7849,(R u1 Z39 1)⟩,⟨(R u79 Z789 79),(R (R Z5505 u48 48) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6236,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2881 u24 24),Z6983,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u65 Z239 65),Z3875,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1167,Z5750,Z1167,Z1167⟩,⟨(R u44 Z2149 44),Z6524,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u44 Z3087 44),Z7161,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z459,(R (R Z4710 u48 48) u112 112),Z459,Z459⟩,⟨Z1481,(R Z5983 u92 92),Z1481,Z1481⟩,⟨Z2384,Z6706,Z2384,Z2384⟩,⟨(R u63 Z3238 63),(R Z7289 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z689,Z5018,Z689,Z689⟩,⟨(R Z1737 u38 38),(R Z6123 u92 92),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,Z6873,Z2647,Z2647⟩,⟨Z3420,Z7596,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3726,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z939 u20 20),Z5616,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1977,Z6292,Z1977,Z1977⟩,⟨Z2912,Z7025,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z302 15),Z4046,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1265 90),(R Z5818 u106 106),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2236 u108 108),Z6560,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),(R Z7189 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z507 u106 106),(R Z4831 u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1510,Z6019,Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6736 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3259 127),Z7360,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z709,Z5054,Z709,Z709⟩,⟨Z1809,Z6155,Z1809,Z1809⟩,⟨(R u84 Z2689 84),Z6899,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3496,(R Z7651 u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z152,Z3771,Z152,Z152⟩,⟨Z1049,Z5660,Z1049,Z1049⟩,⟨(R u104 Z2066 104),Z6416,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2977,(R Z7052 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z364,Z4470,Z364,Z364⟩,⟨Z1344,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1344,Z1344⟩,⟨(R (R u44 Z2264 44) u48 48),Z6592,(R (R u44 Z2264 44) u48 48),(R (R u44 Z2264 44) u48 48)⟩,⟨Z3194,(R (R Z7227 u82 82) u92 92),Z3194,Z3194⟩⟩,⟨⟨Z579,(R (R Z4898 u48 48) u112 112),Z579,Z579⟩,⟨Z1553,(R Z6054 u92 92),Z1553,Z1553⟩,⟨(R u49 Z2543 49),Z6778,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3299 127),(R Z7425 u92 92),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z728 15),Z5146,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1834,(R (R Z6186 u82 82) u92 92),Z1834,Z1834⟩,⟨(R u113 Z2739 113),Z6919,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3543,Z7696,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z7767,(R u65 Z22 65)⟩,⟨(R u79 Z755 79),(R (R Z5450 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u102 Z1899 102),(R Z6220 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u63 Z2826 63),Z6968,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R u22 Z1100 22) u24 24),Z5730,(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨(R u44 Z2137 44),(R Z6488 u92 92),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u127 Z3050 127),Z7119,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4634 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5954,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2345,Z6668,Z2345,Z2345⟩,⟨Z3221,(R Z7254 u82 82),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4998 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6092,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2609 49),Z6838,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3373,Z7459,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z811,(R (R Z5594 u48 48) u112 112),Z811,Z811⟩,⟨(R u102 Z1960 102),Z6254,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6991,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u22 Z255 22),Z3880,(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5768 u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2153,Z6535,Z2153,Z2153⟩,⟨Z3099,Z7170,Z3099,Z3099⟩⟩,⟨⟨Z481,(R (R Z4718 u48 48) u112 112),Z481,Z481⟩,⟨Z1493,Z5991,Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6714 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7295 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z693,Z5034,Z693,Z693⟩,⟨Z1765,Z6130,Z1765,Z1765⟩,⟨Z2664,Z6882,Z2664,Z2664⟩,⟨Z3456,Z7632,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3735,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u84 Z949 84),(R (R (R Z5634 u48 48) u106 106) u112 112),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2002 u40 40),Z6311,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),Z7033,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z315 15),Z4138,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1287,(R (R Z5824 u48 48) u112 112),Z1287,Z1287⟩,⟨Z2241,Z6566,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z7193 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z539 79),(R Z4852 u106 106),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u22 Z1520 22),Z6027,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2527 113),Z6747,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3264,Z7386,Z3264,Z3264⟩⟩,⟨⟨Z713,Z5116,Z713,Z713⟩,⟨Z1814,Z6160,Z1814,Z1814⟩,⟨Z2694,(R Z6904 u82 82),Z2694,Z2694⟩,⟨Z3505,(R Z7665 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z163,Z3794,Z163,Z163⟩,⟨(R Z1070 u86 86),Z5671,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2084,(R Z6452 u92 92),Z2084,Z2084⟩,⟨(R Z2989 u26 26),Z7067,(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4502,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1361,(R Z5851 u106 106),Z1361,Z1361⟩,⟨Z2295,Z6608,Z2295,Z2295⟩,⟨Z3198,(R (R Z7232 u82 82) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u44 Z585 44),Z4910,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6063,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6784,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3319,(R Z7431 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z5153 u48 48) u112 112),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1848,(R Z6191 u82 82),Z1848,Z1848⟩,⟨Z2750,Z6923,Z2750,Z2750⟩,⟨Z3575,Z7728,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3587,Z7739,(R u1 Z4 1)⟩,⟨(R u79 Z744 79),(R Z5175 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u104 Z1857 104),(R Z6198 u82 82),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z2781,(R Z6934 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u84 Z175 84),Z3810,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u22 Z1081 22),Z5699,(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2104,(R Z6460 u92 92),Z2104,Z2104⟩,⟨(R u90 Z2998 90),Z7079,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z390,Z4534,Z390,Z390⟩,⟨(R Z1388 u92 92),(R (R Z5859 u48 48) u112 112),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2318,Z6622,Z2318,Z2318⟩,⟨Z3203,(R Z7238 u82 82),Z3203,Z3203⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4962 u48 48) u112 112),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1606,Z6070,Z1606,Z1606⟩,⟨(R u113 Z2568 113),Z6817,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3328,Z7436,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3635,Z7815,(R u65 Z29 65)⟩,⟨(R u15 Z761 15),(R (R Z5469 u48 48) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1907 102),(R Z6226 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u127 Z2849 127),(R Z6974 u92 92),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3860,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1153 u24 24),(R Z5737 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,Z6496,Z2142,Z2142⟩,⟨(R u127 Z3062 127),Z7133,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,(R Z5962 u82 82),Z1465,Z1465⟩,⟨Z2358,Z6695,Z2358,Z2358⟩,⟨Z3226,(R Z7269 u82 82),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z657 79),Z5006,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6102 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2624 113),Z6845,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,Z7488,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5601 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6264,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u104 Z2897 104),Z6999,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u102 Z277 102),Z3978,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5774,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u44 Z2191 44),Z6547,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R (R Z3121 u92 92) u108 108),(R Z7177 u82 82),(R (R Z3121 u92 92) u108 108),(R (R Z3121 u92 92) u108 108)⟩⟩,⟨⟨Z486,(R Z4744 u106 106),Z486,Z486⟩,⟨Z1499,Z5999,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6722,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7339 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z702,(R (R Z5043 u48 48) u112 112),Z702,Z702⟩,⟨Z1788,Z6136,Z1788,Z1788⟩,⟨(R Z2672 u20 20),Z6888,(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3465,(R Z7641 u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3745,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5647 u48 48) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 Z2013 104),Z6338,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2952 113),(R (R Z7041 u82 82) u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),Z4178,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z5838 u106 106),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨(R u44 Z2251 44),Z6579,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u127 Z3164 127),(R Z7200 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4879 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 Z1533 90),(R Z6035 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2533 113),(R Z6755 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3271 63),(R Z7411 u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z718,(R (R Z5134 u48 48) u112 112),Z718,Z718⟩,⟨Z1821,Z6168,Z1821,Z1821⟩,⟨(R u49 Z2718 49),(R Z6909 u82 82),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3527,(R Z7683 u92 92),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z7756,(R u1 Z8 1)⟩,⟨(R u79 Z748 79),(R (R Z5183 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,(R Z6203 u82 82),Z1871,Z1871⟩,⟨(R u102 Z2796 102),Z6942,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u84 Z183 84),Z3826,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1085 22),(R (R Z5704 u48 48) u112 112),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2109,(R Z6472 u92 92),Z2109,Z2109⟩,⟨(R u90 Z3009 90),(R Z7108 u92 92),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4562 u106 106),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1393,(R (R Z5869 u48 48) u112 112),Z1393,Z1393⟩,⟨Z2327,Z6628,Z2327,Z2327⟩,⟨Z3212,(R Z7245 u82 82),Z3212,Z3212⟩⟩,⟨⟨Z618,(R Z4984 u106 106),Z618,Z618⟩,⟨(R Z1630 u24 24),Z6080,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6825 u92 92),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3341,Z7442,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,Z7840,(R u1 Z36 1)⟩,⟨(R u79 Z785 79),(R (R Z5495 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6231 u82 82),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨Z2859,(R Z6980 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R Z5747 u48 48) u112 112),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2146,Z6512,Z2146,Z2146⟩,⟨(R u44 Z3079 44),Z7143,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4694 u48 48) u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,Z5970,Z1478,Z1478⟩,⟨(R Z2373 u38 38),Z6702,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3232 63),(R Z7282 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z669,Z5011,Z669,Z669⟩,⟨(R Z1734 u38 38),Z6110,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2635 113),Z6854,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3413,Z7587,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3701,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z917,Z5607,Z917,Z917⟩,⟨(R u102 Z1969 102),Z6283,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u88 Z2903 88),Z7013,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u102 Z291 102),Z4010,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1260 u26 26),(R (R Z5784 u48 48) u112 112),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2230,Z6556,Z2230,Z2230⟩,⟨(R u63 Z3125 63),(R Z7184 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4764 u48 48) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1504,Z6008,Z1504,Z1504⟩,⟨(R u49 Z2512 49),Z6730,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3256 127),Z7349,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,(R (R Z5051 u48 48) u112 112),Z706,Z706⟩,⟨Z1799,Z6147,Z1799,Z1799⟩,⟨(R u84 Z2683 84),Z6895,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3491,(R Z7648 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),Z5652,(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6410,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u113 Z2958 113),(R Z7049 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4426,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),(R Z5844 u106 106),(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u44 Z2258 44),Z6588,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3177,(R Z7224 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z562,(R Z4888 u106 106),Z562,Z562⟩,⟨Z1542,Z6042,Z1542,Z1542⟩,⟨(R u113 Z2540 113),(R Z6763 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3294 127),Z7422,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z722,(R Z5141 u106 106),Z722,Z722⟩,⟨Z1828,(R Z6176 u82 82),Z1828,Z1828⟩,⟨(R u113 Z2732 113),(R Z6915 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,Z7688,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z7764,(R u65 Z19 65)⟩,⟨(R u79 Z752 79),Z5192,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1894 u38 38),(R Z6212 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2814 63),(R Z6959 u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z189,Z3830,Z189,Z189⟩,⟨(R u22 Z1095 22),Z5716,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2133 u106 106),(R Z6484 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),(R Z7116 u92 92),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4575 u48 48) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,(R Z5887 u82 82),Z1413,Z1413⟩,⟨Z2342,Z6663,Z2342,Z2342⟩,⟨Z3218,(R Z7249 u82 82),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),Z4992,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u88 Z1652 88),Z6089,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u49 Z2597 49),Z6835,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3355,Z7451,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,Z7850,(R u1 Z40 1)⟩,⟨(R u79 Z790 79),Z5507,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u102 Z1957 102),Z6244,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6988,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z244,Z3877,Z244,Z244⟩,⟨Z1168,Z5752,Z1168,Z1168⟩,⟨(R u44 Z2150 44),Z6526,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u44 Z3090 44),Z7162,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨Z466,(R (R Z4711 u48 48) u112 112),Z466,Z466⟩,⟨Z1482,(R Z5984 u92 92),Z1482,Z1482⟩,⟨(R u102 Z2394 102),Z6708,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3239 63),(R Z7290 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z690,Z5019,Z690,Z690⟩,⟨(R u102 Z1750 102),(R Z6124 u92 92),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2652,Z6879,Z2652,Z2652⟩,⟨Z3451,Z7609,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3729,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z940 u20 20),(R (R Z5628 u48 48) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1998 u40 40),(R Z6302 u92 92),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2920 49),Z7026,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4106 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1267 90),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2237 u108 108),Z6562,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3137 63),(R (R Z7190 u82 82) u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z512,(R (R Z4834 u48 48) u112 112),Z512,Z512⟩,⟨(R u22 Z1514 22),Z6020,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2524 49),Z6737,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3260 127),Z7361,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z710,Z5056,Z710,Z710⟩,⟨Z1811,Z6156,Z1811,Z1811⟩,⟨(R u84 Z2691 84),Z6900,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3498,(R Z7657 u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z154,Z3773,Z154,Z154⟩,⟨Z1063,Z5661,Z1063,Z1063⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6420,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2986,Z7057,Z2986,Z2986⟩⟩,⟨⟨(R Z374 u24 24),Z4482,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1350,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1350,Z1350⟩,⟨(R (R u44 Z2265 44) u48 48),Z6595,(R (R u44 Z2265 44) u48 48),(R (R u44 Z2265 44) u48 48)⟩,⟨Z3195,(R (R Z7228 u82 82) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4899 u48 48) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6056 u92 92),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2544 49),(R Z6781 u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3316 u112 112),(R Z7426 u92 92),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u15 Z730 15),Z5149,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u44 Z1838 44),(R (R Z6187 u82 82) u92 92),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u113 Z2743 113),(R Z6920 u92 92),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3553,Z7702,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3619,Z7768,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),(R Z5457 u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1900 102),(R Z6222 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2834 127),Z6970,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5732 u106 106),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R u44 Z2138 44),(R Z6490 u92 92),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u127 Z3051 127),Z7125,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4649 u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1419 u20 20),Z5955,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨Z2347,Z6670,Z2347,Z2347⟩,⟨Z3222,(R Z7255 u82 82),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z646 79),Z5000,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6094,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2610 49),Z6839,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,Z7465,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5596,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6255,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨Z2886,Z6992,Z2886,Z2886⟩⟩,⟨⟨(R u22 Z261 22),Z3881,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2154,Z6536,Z2154,Z2154⟩,⟨Z3108,Z7171,Z3108,Z3108⟩⟩,⟨⟨(R Z482 u26 26),Z4730,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1494,Z5992,Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6716,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3248 127),Z7296,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z694,(R Z5036 u106 106),Z694,Z694⟩,⟨Z1770,Z6131,Z1770,Z1770⟩,⟨Z2668,Z6883,Z2668,Z2668⟩,⟨Z3458,(R Z7633 u92 92),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3737,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u84 Z950 84),(R Z5636 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2004 104),Z6315,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2940 113),Z7034,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4142,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1320 90),(R (R Z5828 u48 48) u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 Z2244 44),Z6567,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u127 Z3153 127),(R Z7194 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4855 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1527 90),Z6030,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2528 113),(R Z6749 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3265 63),Z7393,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z714,(R Z5120 u106 106),Z714,Z714⟩,⟨Z1815,Z6162,Z1815,Z1815⟩,⟨Z2700,(R (R Z6905 u82 82) u92 92),Z2700,Z2700⟩,⟨Z3517,(R Z7674 u92 92),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3795,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1071 u86 86),(R (R Z5683 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2087,(R Z6454 u92 92),Z2087,Z2087⟩,⟨(R Z2990 u26 26),(R Z7070 u92 92),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4506,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1366,(R Z5852 u106 106),Z1366,Z1366⟩,⟨Z2300,Z6615,Z2300,Z2300⟩,⟨Z3199,(R (R Z7234 u82 82) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z593,(R Z4914 u106 106),Z593,Z593⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6064,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2548 49),Z6790,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3320,(R Z7432 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z739 15),Z5156,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u104 Z1850 104),(R Z6192 u82 82),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2753,Z6926,Z2753,Z2753⟩,⟨Z3581,Z7730,Z3581,Z3581⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3589,Z7740,(R u1 Z5 1)⟩,⟨(R u79 Z745 79),(R Z5176 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1860,(R Z6199 u82 82),Z1860,Z1860⟩,⟨(R u102 Z2787 102),Z6935,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z176,Z3813,Z176,Z176⟩,⟨(R u22 Z1082 22),Z5700,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2105,(R Z6463 u92 92),Z2105,Z2105⟩,⟨Z3002,Z7080,Z3002,Z3002⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z4538 u48 48) u112 112),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R Z1389 u92 92),(R (R Z5863 u48 48) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2319,Z6623,Z2319,Z2319⟩,⟨Z3208,(R Z7239 u82 82),Z3208,Z3208⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),Z4964,(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1627 u24 24),Z6071,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2569 113),(R Z6818 u92 92),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3331,Z7438,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7837,(R u65 Z31 65)⟩,⟨(R u15 Z763 15),(R (R Z5484 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1911,(R Z6227 u82 82),Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R Z6976 u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3861,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1154 u24 24),(R (R Z5739 u48 48) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,Z6499,Z2143,Z2143⟩,⟨(R u127 Z3063 127),Z7134,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4665 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1469,(R Z5963 u82 82),Z1469,Z1469⟩,⟨Z2367,Z6696,Z2367,Z2367⟩,⟨Z3227,(R Z7270 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5008 u48 48) u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6103 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2632 113),Z6846,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,Z7578,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5604 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 (R u102 Z1966 102) 104),Z6272,(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u88 Z2898 88),Z7000,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u102 Z282 102),Z3998,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1235,(R (R Z5775 u48 48) u112 112),Z1235,Z1235⟩,⟨(R u44 Z2193 44),Z6548,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R (R Z3122 u92 92) u108 108),(R Z7178 u82 82),(R (R Z3122 u92 92) u108 108),(R (R Z3122 u92 92) u108 108)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4747 u48 48) u112 112),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1500,Z6000,Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6727,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3253 127),(R Z7341 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z703,Z5045,Z703,Z703⟩,⟨Z1789,Z6139,Z1789,Z1789⟩,⟨(R Z2673 u20 20),(R Z6889 u92 92),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3467,(R Z7642 u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3746,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R Z5648 u48 48) u112 112),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2029,Z6342,Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R Z7042 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),Z4186,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R (R Z5839 u48 48) u106 106) u112 112),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u44 Z2252 44),Z6580,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3165 127),(R Z7201 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4884 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1536,Z6038,Z1536,Z1536⟩,⟨(R u113 Z2534 113),(R Z6756 u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),Z7412,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z719,Z5135,Z719,Z719⟩,⟨Z1822,(R Z6170 u82 82),Z1822,Z1822⟩,⟨(R u49 Z2719 49),(R Z6911 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3528,(R Z7684 u92 92),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3596,Z7757,(R u1 Z9 1)⟩,⟨(R u79 Z749 79),(R (R Z5187 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,(R Z6204 u82 82),Z1885,Z1885⟩,⟨(R Z2801 u86 86),Z6943,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u84 Z184 84),Z3827,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u22 Z1086 22),(R Z5710 u106 106),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2121,(R Z6480 u92 92),Z2121,Z2121⟩,⟨(R Z3012 u106 106),(R Z7112 u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4568,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1400,(R (R Z5870 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2328,Z6658,Z2328,Z2328⟩,⟨Z3214,(R Z7246 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4987 u48 48) u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1631 u24 24),Z6086,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2575 113),(R Z6827 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3351,Z7444,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,Z7841,(R u1 Z37 1)⟩,⟨(R u79 Z786 79),(R (R Z5503 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6232 u82 82),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2870,(R Z6981 u92 92),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R (R Z5748 u48 48) u112 112),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u44 Z2147 44),Z6519,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u44 Z3085 44),Z7149,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u65 Z452 65),Z4706,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,Z5979,Z1479,Z1479⟩,⟨(R u102 Z2382 102),Z6703,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3234 63),(R Z7287 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R Z5014 u106 106),Z671,Z671⟩,⟨(R Z1735 u38 38),Z6112,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2636 113),Z6870,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3417,Z7588,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3703,Z88,Z88⟩,⟨Z934,(R (R Z5613 u48 48) u112 112),Z934,Z934⟩,⟨(R u102 Z1970 102),Z6284,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z7023,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z294 u86 86),Z4030,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1262 90),(R (R Z5785 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2231,Z6558,Z2231,Z2231⟩,⟨(R u63 Z3126 63),(R Z7185 u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4809 u48 48) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u22 Z1508 22),Z6016,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2514 49),(R Z6731 u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3257 127),Z7351,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z707,(R (R Z5052 u48 48) u112 112),Z707,Z707⟩,⟨Z1800,Z6148,Z1800,Z1800⟩,⟨Z2687,Z6897,Z2687,Z2687⟩,⟨Z3493,(R Z7649 u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨Z1023,Z5653,Z1023,Z1023⟩,⟨(R u104 Z2062 104),Z6411,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2961,(R Z7050 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z349,(R (R Z4454 u48 48) u112 112),Z349,Z349⟩,⟨Z1341,(R Z5845 u106 106),Z1341,Z1341⟩,⟨(R u44 Z2262 44),Z6590,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3184,(R Z7225 u82 82),Z3184,Z3184⟩⟩,⟨⟨Z565,(R (R Z4890 u48 48) u112 112),Z565,Z565⟩,⟨(R u90 Z1545 90),Z6043,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2541,Z6768,Z2541,Z2541⟩,⟨(R u127 Z3295 127),(R Z7423 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z723,(R (R Z5144 u48 48) u112 112),Z723,Z723⟩,⟨(R u44 Z1832 44),(R Z6182 u82 82),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2733 113),(R Z6916 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3540,Z7694,Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z7765,(R u65 Z20 65)⟩,⟨(R u79 Z753 79),(R Z5436 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1896 u38 38),(R Z6218 u82 82),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u63 Z2815 63),Z6960,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u22 Z1096 22),(R Z5725 u106 106),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2134 u106 106),(R Z6486 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3045 127),(R Z7117 u92 92),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4576 u48 48) u112 112),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5922,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2343,Z6664,Z2343,Z2343⟩,⟨Z3219,(R Z7251 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z632 15),(R Z4995 u106 106),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1655 u92 92),Z6090,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u49 Z2598 49),Z6836,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3357,Z7452,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,Z7851,(R u1 Z41 1)⟩,⟨(R u79 Z792 79),Z5587,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1958 102),(R Z6248 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6989,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z247,Z3878,Z247,Z247⟩,⟨Z1181,(R Z5761 u106 106),Z1181,Z1181⟩,⟨(R u44 Z2151 44),Z6527,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u44 Z3091 44),Z7168,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z472,(R (R Z4714 u48 48) u112 112),Z472,Z472⟩,⟨Z1490,Z5987,Z1490,Z1490⟩,⟨(R (R Z2397 u106 106) u112 112),Z6711,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3241 63),(R Z7291 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z691,Z5020,Z691,Z691⟩,⟨(R u102 Z1751 102),Z6126,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2653,Z6880,Z2653,Z2653⟩,⟨Z3452,Z7630,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3730,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z941 u20 20),Z5630,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1999 u40 40),Z6306,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2921 49),Z7031,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4108 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1268 90),(R Z5821 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2238 u108 108),Z6563,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),(R Z7191 u82 82),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z518 15),Z4836,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u22 Z1515 22),Z6022,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2525 113),Z6738,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3261 127),Z7368,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z711,Z5092,Z711,Z711⟩,⟨Z1812,Z6158,Z1812,Z1812⟩,⟨(R u84 Z2692 84),(R Z6901 u82 82),(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3500,(R Z7658 u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z159,Z3774,Z159,Z159⟩,⟨Z1064,(R Z5665 u106 106),Z1064,Z1064⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6436,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R Z2987 u26 26),Z7058,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4486 u106 106),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1355,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1355,Z1355⟩,⟨(R u44 Z2266 44),Z6596,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3196,(R (R Z7229 u82 82) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u44 Z581 44),(R (R Z4900 u48 48) u112 112),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6058,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2545 49),Z6782,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3317,(R Z7428 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z732 15),(R Z5150 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1845 104),(R (R Z6188 u82 82) u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2744 113),Z6921,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,Z7710,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,Z7792,(R u65 Z25 65)⟩,⟨Z758,(R (R Z5460 u48 48) u112 112),Z758,Z758⟩,⟨(R u102 Z1901 102),(R Z6223 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u127 Z2840 127),(R Z6971 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z212 1),Z3848,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1129,(R Z5733 u106 106),Z1129,Z1129⟩,⟨(R u44 Z2139 44),(R Z6492 u92 92),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R u127 Z3056 127),Z7126,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4652 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5958,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2348,Z6672,Z2348,Z2348⟩,⟨Z3223,(R Z7256 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z647 79),Z5002,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6095,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2621 113),Z6840,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3380,Z7477,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z5597,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6256,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u88 Z2889 88),Z6995,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u22 Z264 22),Z3882,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5771 u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2155,Z6539,Z2155,Z2155⟩,⟨(R Z3118 u108 108),Z7172,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z483 u26 26),Z4733,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1495,Z5994,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6719 u92 92),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3249 127),Z7297,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z695,(R (R (R Z5038 u48 48) u106 106) u112 112),Z695,Z695⟩,⟨Z1771,Z6132,Z1771,Z1771⟩,⟨(R Z2669 u20 20),(R Z6884 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3460,(R Z7634 u92 92),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u84 Z951 84),(R Z5637 u106 106),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2007 104),Z6319,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2943 113),Z7035,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z320 15),Z4146,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1321 90),(R (R Z5832 u48 48) u112 112),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 Z2245 44),Z6568,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 Z3154 127),(R Z7196 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z544 79),Z4857,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1529,Z6031,Z1529,Z1529⟩,⟨(R u113 Z2529 113),(R (R Z6752 u82 82) u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3266 63),Z7394,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,(R (R Z5123 u48 48) u112 112),Z715,Z715⟩,⟨Z1817,Z6163,Z1817,Z1817⟩,⟨(R u49 Z2706 49),(R Z6906 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3519,(R Z7676 u92 92),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3797,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1072 u86 86),(R (R (R Z5689 u48 48) u106 106) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2089,(R Z6455 u92 92),Z2089,Z2089⟩,⟨(R Z2991 u26 26),Z7071,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4510,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1381,(R (R Z5853 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2302,Z6616,Z2302,Z2302⟩,⟨Z3200,(R (R Z7235 u82 82) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z602,(R (R Z4917 u48 48) u112 112),Z602,Z602⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6066,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2549 49),Z6791,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3324,(R Z7433 u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z741 15),(R Z5165 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1851 104),(R Z6194 u82 82),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u22 Z2768 22),Z6929,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3582,Z7732,Z3582,Z3582⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3591,Z7747,(R u1 Z6 1)⟩,⟨(R u79 Z746 79),(R Z5177 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u104 Z1863 104),(R Z6200 u82 82),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2790,Z6936,Z2790,Z2790⟩⟩,⟨⟨(R u84 Z177 84),Z3817,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u22 Z1083 22),(R (R Z5702 u48 48) u112 112),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2107,(R Z6464 u92 92),Z2107,Z2107⟩,⟨(R u90 Z3004 90),Z7106,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u104 Z392 104),Z4542,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R Z1390 u92 92),(R (R Z5864 u48 48) u112 112),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2321,Z6624,Z2321,Z2321⟩,⟨Z3209,(R Z7240 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),Z4981,(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨(R Z1628 u24 24),Z6078,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2570 113),(R Z6819 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3335,Z7440,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,Z7838,(R u65 Z34 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z6228 u82 82),Z1912,Z1912⟩,⟨(R u127 Z2852 127),(R Z6978 u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),Z5741,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2144,Z6503,Z2144,Z2144⟩,⟨Z3068,Z7135,Z3068,Z3068⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4678 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R Z5964 u82 82),Z1470,Z1470⟩,⟨(R (R Z2369 u38 38) u48 48),Z6699,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3228,(R Z7279 u82 82),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z659 79),Z5009,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1712,(R Z6104 u82 82),Z1712,Z1712⟩,⟨(R u113 Z2633 113),Z6847,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,Z7579,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5605,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1967 102),Z6278,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u88 Z2900 88),Z7006,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z284,Z4002,Z284,Z284⟩,⟨(R Z1256 u26 26),(R (R Z5779 u48 48) u112 112),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2203,Z6554,Z2203,Z2203⟩,⟨(R (R Z3123 u92 92) u108 108),(R Z7179 u82 82),(R (R Z3123 u92 92) u108 108),(R (R Z3123 u92 92) u108 108)⟩⟩,⟨⟨(R u90 Z491 90),Z4749,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1502 22),Z6006,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2510 49),Z6728,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3254 127),Z7343,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z704,Z5046,Z704,Z704⟩,⟨Z1791,Z6140,Z1791,Z1791⟩,⟨Z2681,Z6890,Z2681,Z2681⟩,⟨Z3488,(R Z7643 u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3756,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1006 84),(R (R Z5649 u48 48) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6344,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u113 Z2955 113),(R Z7043 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4354 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),(R Z5841 u106 106),(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u44 Z2256 44),Z6586,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u127 Z3166 127),(R (R Z7215 u82 82) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1538 90),Z6039,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2536 113),(R Z6761 u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),Z7413,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z720,Z5136,Z720,Z720⟩,⟨(R u44 Z1826 44),(R Z6172 u82 82),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u113 Z2727 113),(R Z6913 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,(R Z7685 u92 92),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,Z7758,(R u1 Z12 1)⟩,⟨(R u79 Z750 79),(R (R Z5188 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1892 u38 38),(R Z6210 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2806,Z6944,Z2806,Z2806⟩⟩,⟨⟨(R u84 Z186 84),Z3828,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u22 Z1093 22),(R (R Z5713 u48 48) u112 112),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2130 u106 106),(R Z6482 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,(R Z7114 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4573 u48 48) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1401,(R (R Z5871 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2339,Z6659,Z2339,Z2339⟩,⟨Z3215,(R Z7247 u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z620 15),Z4988,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1646 88),Z6087,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2593 u82 82),Z6829,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3352,Z7449,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,Z7842,(R u1 Z38 1)⟩,⟨(R u79 Z787 79),(R (R Z5504 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6234,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2880 u40 40),Z6982,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z238 65),Z3874,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R (R Z5749 u48 48) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u44 Z2148 44),Z6520,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨Z3086,Z7159,Z3086,Z3086⟩⟩,⟨⟨Z455,(R (R Z4709 u48 48) u112 112),Z455,Z455⟩,⟨Z1480,(R Z5982 u92 92),Z1480,Z1480⟩,⟨(R u102 Z2383 102),Z6704,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3235 63),(R Z7288 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z688,(R (R Z5017 u48 48) u112 112),Z688,Z688⟩,⟨Z1736,Z6120,Z1736,Z1736⟩,⟨Z2645,Z6872,Z2645,Z2645⟩,⟨Z3418,Z7595,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3725,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z938 u20 20),Z5615,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1975 102),Z6286,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z7024,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z300,(R (R Z4034 u48 48) u112 112),Z300,Z300⟩,⟨(R u90 Z1264 90),(R Z5817 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2235,Z6559,Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z7186 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z502 90),Z4827,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u22 Z1509 22),Z6018,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2515 49),Z6733,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3258 127),Z7353,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R (R Z5053 u48 48) u112 112),Z708,Z708⟩,⟨Z1808,Z6154,Z1808,Z1808⟩,⟨(R u84 Z2688 84),Z6898,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3495,(R Z7650 u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3769,Z141,Z141⟩,⟨(R u22 Z1025 22),(R (R Z5659 u48 48) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2063 104),Z6412,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2965,(R Z7051 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z353,Z4466,Z353,Z353⟩,⟨Z1343,(R Z5846 u106 106),Z1343,Z1343⟩,⟨(R (R u44 Z2263 44) u48 48),Z6591,(R (R u44 Z2263 44) u48 48),(R (R u44 Z2263 44) u48 48)⟩,⟨Z3191,(R Z7226 u82 82),Z3191,Z3191⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4894 u48 48) u112 112),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R Z1550 u86 86),Z6050,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2542 49),Z6769,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3297 127),(R Z7424 u92 92),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z726 15),Z5145,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u44 Z1833 44),(R Z6184 u82 82),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2738 113),Z6917,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3542,Z7695,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,Z7766,(R u65 Z21 65)⟩,⟨(R u79 Z754 79),(R (R Z5439 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1897,(R Z6219 u82 82),Z1897,Z1897⟩,⟨(R u63 Z2821 63),Z6961,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R u22 Z1098 22) u24 24),(R (R Z5728 u48 48) u112 112),(R (R u22 Z1098 22) u24 24),(R (R u22 Z1098 22) u24 24)⟩,⟨Z2135,(R Z6487 u92 92),Z2135,Z2135⟩,⟨(R u127 Z3049 127),Z7118,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4578,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5942,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2344,Z6666,Z2344,Z2344⟩,⟨Z3220,(R Z7253 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),Z4996,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2607 49),Z6837,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3359,Z7458,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,Z7852,(R u1 Z42 1)⟩,⟨(R Z810 u112 112),(R Z5591 u106 106),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u102 Z1959 102),Z6250,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6990,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u22 Z250 22),Z3879,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5764 u48 48) u112 112),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 Z2152 44),Z6531,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z3093,Z7169,Z3093,Z3093⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4716 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1491,Z5990,Z1491,Z1491⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨(R u63 Z3244 63),(R Z7292 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z692,(R (R Z5032 u48 48) u112 112),Z692,Z692⟩,⟨(R Z1762 u106 106),Z6127,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2658,Z6881,Z2658,Z2658⟩,⟨Z3455,Z7631,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3732,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u84 Z948 84),(R Z5632 u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2001 u40 40),Z6310,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2930 49),Z7032,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z309 15),Z4118,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R Z5822 u106 106),Z1273,Z1273⟩,⟨(R Z2240 u108 108),Z6564,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3151 127),(R Z7192 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4845 u48 48) u112 112),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,Z6023,Z1516,Z1516⟩,⟨(R u113 Z2526 113),Z6746,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3263 127),Z7374,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,(R (R Z5098 u48 48) u112 112),Z712,Z712⟩,⟨Z1813,Z6159,Z1813,Z1813⟩,⟨(R u84 Z2693 84),(R Z6902 u82 82),(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3503,(R Z7664 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1065,(R (R Z5668 u48 48) u112 112),Z1065,Z1065⟩,⟨(R (R u104 Z2081 104) u112 112),Z6440,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R Z2988 u26 26),Z7066,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4498 u48 48) u112 112),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1356,(R Z5850 u106 106),Z1356,Z1356⟩,⟨(R (R u44 Z2267 44) u48 48),Z6600,(R (R u44 Z2267 44) u48 48),(R (R u44 Z2267 44) u48 48)⟩,⟨Z3197,(R (R Z7230 u82 82) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u44 Z584 44),Z4908,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6062,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6783,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7430 u92 92),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z734 15),Z5152,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1847,(R Z6190 u82 82),Z1847,Z1847⟩,⟨(R u113 Z2745 113),Z6922,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,Z7727,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7794,(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z5465,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1905 102),(R Z6224 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2846 127),(R Z6972 u92 92),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1142,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1142,Z1142⟩,⟨(R u44 Z2140 44),Z6494,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3057 127),Z7129,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4657 u48 48) u106 106) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,Z5959,Z1447,Z1447⟩,⟨Z2354,Z6692,Z2354,Z2354⟩,⟨Z3224,(R Z7262 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),Z5004,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6098,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2622 113),Z6842,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3392,Z7484,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5598,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6260,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u88 Z2892 88),Z6997,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z269 u38 38),Z3886,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5772 u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2156,Z6540,Z2156,Z2156⟩,⟨(R Z3119 u92 92),(R Z7173 u82 82),(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z484 u26 26),Z4738,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1496,Z5995,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6720,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),Z7305,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z696,(R Z5040 u106 106),Z696,Z696⟩,⟨Z1786,Z6134,Z1786,Z1786⟩,⟨(R Z2670 u20 20),Z6885,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3462,(R Z7639 u92 92),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z952 84),(R (R Z5639 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2009 104),Z6328,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u113 Z2946 113),Z7036,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4158,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1324 90),(R (R Z5833 u48 48) u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2246 44),Z6571,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3162 127),(R Z7198 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4861 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1530,Z6032,Z1530,Z1530⟩,⟨(R u113 Z2530 113),(R Z6753 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z7395,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z716,Z5125,Z716,Z716⟩,⟨Z1818,Z6164,Z1818,Z1818⟩,⟨(R u49 Z2707 49),(R Z6907 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3521,(R Z7677 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3799,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1074 u86 86),(R Z5691 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2096,(R Z6456 u92 92),Z2096,Z2096⟩,⟨Z2992,Z7072,Z2992,Z2992⟩⟩,⟨⟨(R u88 Z382 88),Z4514,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1382,(R (R Z5857 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2303,Z6619,Z2303,Z2303⟩,⟨Z3201,(R (R Z7236 u82 82) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z612 u92 92),Z4919,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6067,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2550 49),Z6807,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,Z7434,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5168 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1854,(R Z6195 u82 82),Z1854,Z1854⟩,⟨(R u22 Z2771 22),Z6930,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3585,Z7737,Z3585,Z3585⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33485 ok33485)
