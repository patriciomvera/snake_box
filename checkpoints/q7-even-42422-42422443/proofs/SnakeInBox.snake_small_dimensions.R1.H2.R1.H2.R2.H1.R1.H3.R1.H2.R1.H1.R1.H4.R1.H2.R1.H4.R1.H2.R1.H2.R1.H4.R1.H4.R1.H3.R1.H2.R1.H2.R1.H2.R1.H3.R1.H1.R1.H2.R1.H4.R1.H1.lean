import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s34019 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539273) (lf 91264834207782) (lf 90117)) (node (lf 26940786663433) (lf 8043744265628499492880) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806791) (lf 9150593972437638709312) (lf 61028331806791) (lf 61028331806791)) (node (lf 7449731119) (lf 1098986069003329604) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 3506553) (lf 1098976173398310960) (lf 10537246859)) (node (lf 7583834161) (lf 1008919572671741976) (lf 7583834161) (lf 7583834161)) (node (lf 1098999269854576788) (lf 14965932040) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2040053) (lf 1099008066416705644) (lf 2040053) (lf 2040053))) (node (node (lf 1677910035) (lf 1080971124227833896) (lf 882808885621522488) (lf 1677910035)) (node (lf 9224227824150620029082) (lf 6715398561528040243240) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101304989) (lf 1004421474092253204) (lf 15101304989) (lf 15101304989)) (node (lf 68726792364093) (lf 990895278289027080) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 837748699420622864) (lf 7969885260326791331908) (lf 188431)) (node (lf 118211393151111) (lf 8855401021365870575662) (lf 118211393151111) (lf 118211393151111)) (node (lf 7047274567) (lf 122610042732592) (lf 7047274567) (lf 7047274567)) (node (lf 3178773) (lf 7305757406889440149516) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 8707908129171172032550) (lf 4630585349)) (node (lf 129204361715851) (lf 819740897712504856) (lf 129204361715851) (lf 129204361715851)) (node (lf 5436465169) (lf 9150666037728258162766) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 1004421477716131914) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 13892706439) (lf 107212852977692) (lf 945859281344233520) (lf 13892706439)) (node (lf 16308920467) (lf 1117024657037197336) (lf 16308920467) (lf 16308920467)) (node (lf 8191327264458147414166) (lf 860278797688422412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 1062926485121237000) (lf 16577781943) (lf 16577781943))) (node (node (lf 84628054144109948558278664) (lf 981891933365026870) (lf 990900775847247928) (lf 84628054144109948558278664)) (node (lf 139101174472891) (lf 9297996775047603634216) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827023) (lf 1004410480183771174) (lf 1827023) (lf 1827023)) (node (lf 1056891) (lf 115454224498696) (lf 1056891) (lf 1056891))) (node (node (lf 1826967) (lf 9150287701274697891856) (lf 1098987168514834502) (lf 1826967)) (node (lf 7047012361) (lf 7600923349557583544374) (lf 7047012361) (lf 7047012361)) (node (lf 66528037642343) (lf 105015977410616) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 1062926485121794060) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 882798990016839722) (lf 11208351879)) (node (lf 11068532865974057385996) (lf 1008898681950502936) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 14698602707) (lf 9298276025712291807322) (lf 14698602707) (lf 14698602707)) (node (lf 8255332435) (lf 972892981051457618) (lf 8255332435) (lf 8255332435))) (node (node (lf 87970662170764) (lf 1116999919636250640) (lf 990900775847247920) (lf 87970662170764)) (node (lf 31339772796967) (lf 7084369465202851627036) (lf 31339772796967) (lf 31339772796967)) (node (lf 16711885015) (lf 972882532268441612) (lf 16711885015) (lf 16711885015)) (node (lf 136905775554793) (lf 882798990016725000) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111123) (lf 963875879145463872) (lf 1062970465587003448) (lf 14698111123)) (node (lf 1564855) (lf 8855446054063609479208) (lf 1564855) (lf 1564855)) (node (lf 942183) (lf 891817740988891178) (lf 942183) (lf 942183)) (node (lf 2023615) (lf 6936723446222775697420) (lf 2023615) (lf 2023615))) (node (node (lf 12953329821) (lf 8043564121643404345360) (lf 1099008059235991632) (lf 12953329821)) (node (lf 58829979639883) (lf 9298167919530025418806) (lf 58829979639883) (lf 58829979639883)) (node (lf 1117020816129425576) (lf 134153237332024) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3244337) (lf 909808493555744788) (lf 3244337) (lf 3244337)))) (node (node (node (lf 5033385995) (lf 3285391) (lf 8560181056392919564330) (lf 5033385995)) (node (lf 1071961176664260750) (lf 1008906378532012056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443400389) (lf 12818186248) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250681444) (lf 1062972122102333528) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 7748434236364146507923) (lf 878301993364799516) (lf 990907372917112880) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 9150449837458353291292) (lf 35737953443865) (lf 35737953443865)) (node (lf 53332555816989) (lf 122605479002132) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599003) (lf 127550328537096) (lf 16980599003) (lf 16980599003))) (node (node (lf 121506840682637) (lf 1080981571400237142) (lf 8707773033276978577468) (lf 121506840682637)) (node (lf 614467) (lf 8855274920576303972398) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 14965735472) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 945832893065068556) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 8855274904083629555728) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713357) (lf 7896134310629814681664) (lf 13624713357) (lf 13624713357)) (node (lf 9224444023324234301610) (lf 891820484734795844) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3522875) (lf 8117414150532183326740) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3359055) (lf 1062940778772693030) (lf 1106053)) (node (lf 57727112241161) (lf 9298122862643030704144) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 9298276011418640646208) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175194287) (lf 1004421477447696454) (lf 16175194287) (lf 16175194287))) (node (node (lf 702640716170477700) (lf 3375485) (lf 111055640920112) (lf 702640716170477700)) (node (lf 62125695639569) (lf 981902372551442456) (lf 62125695639569) (lf 62125695639569)) (node (lf 65426915254343) (lf 122610042732552) (lf 65426915254343) (lf 65426915254343)) (node (lf 2007269) (lf 76969035268104) (lf 2007269) (lf 2007269))) (node (node (lf 5838921751) (lf 878307492130979886) (lf 1044938474622779448) (lf 5838921751)) (node (lf 4362575931) (lf 8264925063722461151272) (lf 4362575931) (lf 4362575931)) (node (lf 2072797) (lf 1062930883168428052) (lf 2072797) (lf 2072797)) (node (lf 114852675792889672121417788) (lf 891820483057057800) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 86441664369572614215221262) (lf 1080943082922508304) (lf 972885277557784644) (lf 86441664369572614215221262)) (node (lf 1035941177349128326) (lf 9150566940944269787182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 6912794663) (lf 129755190755376) (lf 6912794663) (lf 6912794663)) (node (lf 3293461) (lf 8560136003903971360780) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 846770192460939306) (lf 10000375941)) (node (lf 128655344099466) (lf 963856087935844376) (lf 128655344099466) (lf 128655344099466)) (node (lf 7584096337) (lf 8855419057754612645974) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991730552880) (lf 1062960569982378058) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 44531361882121) (lf 878294295977984016) (lf 1062952873400696880) (lf 44531361882121)) (node (lf 133603213598867) (lf 6862945485923151052828) (lf 133603213598867) (lf 133603213598867)) (node (lf 1777753) (lf 1004400582834143244) (lf 1777753) (lf 1777753)) (node (lf 66528440393833) (lf 81369229328392) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1946378259) (lf 1135014320695902262) (lf 111056043720760) (lf 1946378259)) (node (lf 12953559197) (lf 9150449844055423057960) (lf 12953559197) (lf 12953559197)) (node (lf 106390194929471084095537232) (lf 1044957720237375526) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056831) (lf 129749620490248) (lf 1056831) (lf 1056831))) (node (node (lf 1318945) (lf 6862945479326081286160) (lf 8707908146763358076998) (lf 1318945)) (node (lf 7047159877) (lf 8855301946572114755638) (lf 7047159877) (lf 7047159877)) (node (lf 8121032745) (lf 122608834625592) (lf 8121032745) (lf 8121032745)) (node (lf 3162407) (lf 8707908114877520871436) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 1062942977796014122) (lf 13356032135)) (node (lf 26941189349415) (lf 837765192095219736) (lf 26941189349415) (lf 26941189349415)) (node (lf 14698569875) (lf 9298276037806919712880) (lf 14698569875) (lf 14698569875)) (node (lf 16846332147) (lf 1044950569250971730) (lf 16846332147) (lf 16846332147))) (node (node (lf 1812111379) (lf 107214061027352) (lf 111056043720752) (lf 1812111379)) (node (lf 135801968320663) (lf 9297978754052024352796) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1044912086343999500) (lf 1794139) (lf 1794139)) (node (lf 136905708437736) (lf 1044928579017981960) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1286173) (lf 1080969471201902627) (lf 7305793462074738245692) (lf 1286173)) (node (lf 35737953509409) (lf 9298239969427482083368) (lf 35737953509409) (lf 35737953509409)) (node (lf 1925349) (lf 1004418177033715754) (lf 1925349) (lf 1925349)) (node (lf 8658067577) (lf 7231889365801174908940) (lf 8658067577) (lf 8658067577))) (node (node (lf 15101075617) (lf 9297942718657935556624) (lf 9003074085033454960744) (lf 15101075617)) (node (lf 12175328519691862294538) (lf 8265006138411358617658) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742795) (lf 1004411581171810364) (lf 7315742795) (lf 7315742795)) (node (lf 3309875) (lf 990873288056373268) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11476770955) (lf 3457393) (lf 1062942977796210730) (lf 11476770955)) (node (lf 4362477615) (lf 864793387331960856) (lf 4362477615) (lf 4362477615)) (node (lf 14832836757) (lf 12818251784) (lf 14832836757) (lf 14832836757)) (node (lf 1675407239156768868) (lf 1044956066809110620) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 10182728842672787832836) (lf 963877533110681628) (lf 990910671452045360) (lf 10182728842672787832836)) (node (lf 11511056563710617518104) (lf 8855364982673246896156) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1567305453124927516) (lf 860290892853379092) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 16846250203) (lf 103358120001544) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730829) (lf 1117012567442522202) (lf 1062952873400860732) (lf 121508719730829)) (node (lf 1663171) (lf 7896071250339426730030) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 107758515421232) (lf 15906709733) (lf 15906709733)) (node (lf 3326211) (lf 1062926485121531916) (lf 3326211) (lf 3326211))) (node (node (lf 127005338443943) (lf 7896071233846752313360) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 9150512907644345892928) (lf 15906611397) (lf 15906611397)) (node (lf 13429788193594314408036) (lf 1004418178778546244) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3440961) (lf 972858889278717972) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 91264834273318) (lf 1138823)) (node (lf 57728185999369) (lf 9298140877041540218896) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 9150548944137946316878) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911023) (lf 1044957722384859206) (lf 16040911023) (lf 16040911023))) (node (node (lf 5301985295) (lf 3539325) (lf 120952453529648) (lf 5301985295)) (node (lf 11289668611578869858322) (lf 1135024762163740696) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 103367511432038939215052822) (lf 127550328922120) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986667575) (lf 882782497342062600) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642887) (lf 1008913530592428078) (lf 107757508788280) (lf 14429642887)) (node (lf 8389107771) (lf 7084369471799921393704) (lf 8389107771) (lf 8389107771)) (node (lf 1826911) (lf 860280998456541222) (lf 1826911) (lf 1826911)) (node (lf 139104664527069) (lf 1062957271447273480) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1564833) (lf 6420169578360718196752) (lf 8707836088069808390212) (lf 1564833)) (node (lf 5973270597) (lf 9150666020136072118318) (lf 5973270597) (lf 5973270597)) (node (lf 15638257831) (lf 1004406082942500914) (lf 15638257831) (lf 15638257831)) (node (lf 3473689) (lf 8560172032700990390284) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221666949) (lf 3195229) (lf 990885382684278826) (lf 13221666949)) (node (lf 7315267627) (lf 1116978477548142616) (lf 7315267627) (lf 7315267627)) (node (lf 12396716473473078771728) (lf 9150593984532266614870) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507124990184) (lf 122609640030288) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 82209907356971112272592904) (lf 837748700024881168) (lf 945863679390810160) (lf 82209907356971112272592904)) (node (lf 1466517) (lf 9297915703657241051164) (lf 1466517) (lf 1466517)) (node (lf 8120901719) (lf 882810539720867852) (lf 8120901719) (lf 8120901719)) (node (lf 66528305946681) (lf 91263223513096) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3959644171) (lf 981891933633462330) (lf 127550328799288) (lf 3959644171)) (node (lf 1135012671898730652) (lf 9150512894450206359592) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 106390194929471083827036192) (lf 105014769352746) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974943) (lf 1062968266563715080) (lf 974943) (lf 974943))) (node (node (lf 6509830173) (lf 8855193839290336739344) (lf 990902974870585418) (lf 6509830173)) (node (lf 5973352457) (lf 8855364996966898057270) (lf 5973352457) (lf 5973352457)) (node (lf 136904835915945) (lf 122609640030264) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309863) (lf 765693304271880212) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1677860873) (lf 3309923) (lf 846770193803214890) (lf 1677860873)) (node (lf 61026049777679) (lf 1008901980485435416) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 122604941836296) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315731) (lf 1098993765584724050) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 113262784528408) (lf 1098989367538040880) (lf 5570453523)) (node (lf 1107989974220062870) (lf 8855274910680699322396) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 104576584825608357357895706) (lf 1098983321835044876) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056315) (lf 103358119936008) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569869) (lf 1135014321366990912) (lf 8707746011679214305340) (lf 51131384569869)) (node (lf 96718788228421268288176160) (lf 8043600166933097791534) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990887) (lf 1004423674591936554) (lf 1990887) (lf 1990887)) (node (lf 8658034801) (lf 8707628891700623392780) (lf 8658034801) (lf 8658034801))) (node (node (lf 417827) (lf 8043600150440423374864) (lf 417827) (lf 417827)) (node (lf 13893197963) (lf 7896134307331279798330) (lf 13893197963) (lf 13893197963)) (node (lf 16846266603) (lf 1004421476776607804) (lf 16846266603) (lf 16846266603)) (node (lf 3506487) (lf 8117369114535909539860) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624500363) (lf 3178869) (lf 97860293378096) (lf 13624500363)) (node (lf 62125695688745) (lf 963875879145439256) (lf 62125695688745) (lf 62125695688745)) (node (lf 16443482309) (lf 107764957872136) (lf 16443482309) (lf 16443482309)) (node (lf 16980549875) (lf 1098999263142862940) (lf 16980549875) (lf 16980549875))) (node (node (lf 1243008891927830532) (lf 1116999920441557020) (lf 1044956066809086000) (lf 1243008891927830532)) (node (lf 94905178124558541550665754) (lf 8855419025868775440412) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 1004411578487455764) (lf 123709890977949) (lf 123709890977949)) (node (lf 2072701) (lf 120952453529608) (lf 2072701) (lf 2072701))) (node (node (lf 8117414157133615939724) (lf 1135030264486920288) (lf 8707836083671761879100) (lf 8117414157133615939724)) (node (lf 1876165) (lf 9150449847353957941294) (lf 1876165) (lf 1876165)) (node (lf 16443613413) (lf 111063492804656) (lf 16443613413) (lf 16443613413)) (node (lf 3293449) (lf 891789696731381772) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 9150449830861283524624) (lf 127005875364007) (lf 127005875364007)) (node (lf 129757137682628) (lf 8855401031261475225664) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175177957) (lf 1004423676336767044) (lf 16175177957) (lf 16175177957)) (node (lf 3547567) (lf 8707836061681529323540) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597579) (lf 3277139) (lf 7305757421183091310630) (lf 1597579)) (node (lf 3959808043) (lf 9150666003643397701648) (lf 3959808043) (lf 3959808043)) (node (lf 1071978770998018190) (lf 9298140911126400680014) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 62129722695761) (lf 122609103142986) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892722831) (lf 3441023) (lf 882808885621522480) (lf 13892722831)) (node (lf 12282388627) (lf 1135026961187029016) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 134148203995144) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 945832893064773640) (lf 16712130743) (lf 16712130743))) (node (node (lf 31337759285257) (lf 878304194132918326) (lf 1062957271447273528) (lf 31337759285257)) (node (lf 68723839311901) (lf 9150404808059149271080) (lf 68723839311901) (lf 68723839311901)) (node (lf 778319) (lf 1004400584578973734) (lf 778319) (lf 778319)) (node (lf 1139548161054703804) (lf 1044943972181000200) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1564827) (lf 7600761199080276983824) (lf 972886377069412422) (lf 1564827)) (node (lf 7047094343) (lf 8264979114614571089974) (lf 7047094343) (lf 7047094343)) (node (lf 16577781927) (lf 972882534818578482) (lf 16577781927) (lf 16577781927)) (node (lf 3473693) (lf 8707754992490189996044) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 7231925411090868355114) (lf 2617319431)) (node (lf 4094042125) (lf 864783491727163416) (lf 4094042125) (lf 4094042125)) (node (lf 12470512453668972421186) (lf 8855446081551400173658) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 1990771) (lf 127558314950736) (lf 1990771) (lf 1990771))) (node (node (lf 82209907429036952849055752) (lf 963877532305375248) (lf 1098986069003108400) (lf 82209907429036952849055752)) (node (lf 16443220117) (lf 8264925057125391384604) (lf 16443220117) (lf 16443220117)) (node (lf 6510288921) (lf 122604942393356) (lf 6510288921) (lf 6510288921)) (node (lf 113643749955258445950812216) (lf 93461709930504) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 1044953867785797688) (lf 10537361547)) (node (lf 516151) (lf 9150548923247225389096) (lf 516151) (lf 516151)) (node (lf 1013431976714764448) (lf 860290894329774122) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056415) (lf 666609714423037964) (lf 2056415) (lf 2056415))) (node (node (lf 4362346513) (lf 6862972500923845558288) (lf 1098997064119550032) (lf 4362346513)) (node (lf 12101532535097922191368) (lf 8855419040162426601526) (lf 12101532535097922191368) (lf 12101532535097922191368)) (node (lf 136905372803241) (lf 122610311200824) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359023) (lf 81367618945044) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1138699) (lf 3178861) (lf 8707709972986590625834) (lf 1138699)) (node (lf 131403384971431) (lf 837769590141796376) (lf 131403384971431) (lf 131403384971431)) (node (lf 14564352149) (lf 122606686879752) (lf 14564352149) (lf 14564352149)) (node (lf 2007157) (lf 1044953867785855064) (lf 2007157) (lf 2007157))) (node (node (lf 14161191059) (lf 131954482479128) (lf 127550328799280) (lf 14161191059)) (node (lf 66524816023607) (lf 7896071240443822080028) (lf 66524816023607) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 1004393986301149204) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615675) (lf 5369102344) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736280076) (lf 1080977173353726030) (lf 8707755018878469062716) (lf 85837127663781805736280076)) (node (lf 12953567392) (lf 9297978763947629002798) (lf 12953567392) (lf 12953567392)) (node (lf 1990851) (lf 1098983323848310826) (lf 1990851) (lf 1990851)) (node (lf 8657969217) (lf 882782497342357516) (lf 8657969217) (lf 8657969217))) (node (node (lf 1368103) (lf 9297978747454954586128) (lf 1368103) (lf 1368103)) (node (lf 129206509461643) (lf 8855446063959214129210) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040943787) (lf 1062972120223285308) (lf 16040943787) (lf 16040943787)) (node (lf 3391803) (lf 7453331363877431509012) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1140957189) (lf 3252619) (lf 972875381952888880) (lf 1140957189)) (node (lf 4362477609) (lf 1116998268757737496) (lf 4362477609) (lf 4362477609)) (node (lf 990910679371776148) (lf 122608834625544) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980582645) (lf 1062977070374420584) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537312389) (lf 878307491728326696) (lf 1099005860212703280) (lf 10537312389)) (node (lf 138001394393259) (lf 9298167905236374257692) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353243) (lf 945837291984273428) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558125) (lf 891816085010481160) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270351) (lf 702640708586242064) (lf 9003056046445689634876) (lf 270351)) (node (lf 5302181895) (lf 9150512897748741242926) (lf 5302181895) (lf 5302181895)) (node (lf 2007269) (lf 115461539381296) (lf 2007269) (lf 2007269)) (node (lf 3440913) (lf 1044912086343680012) (lf 3440913) (lf 3440913))) (node (node (lf 1035927981128999046) (lf 8265069165716397735952) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062970471896088716) (lf 8855419045659984740416) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1957999) (lf 1062957277017636932) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 7305676356389798494246) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 972868784883105830) (lf 155653)) (node (lf 57727649128487) (lf 8265105194513416765456) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 9298167925027583557696) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194347) (lf 1099000917779185732) (lf 16175194347) (lf 16175194347))) (node (node (lf 9731940485) (lf 3539321) (lf 103358120001584) (lf 9731940485)) (node (lf 7583703057) (lf 1080977167783411736) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 122609640030216) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 666609712007053320) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910023) (lf 1135014319756378152) (lf 103359462211640) (lf 1677910023)) (node (lf 9224227824150619963546) (lf 6862972514117985091624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980386013) (lf 1004423673115541524) (lf 16980386013) (lf 16980386013)) (node (lf 114852675792889672658419804) (lf 1044938474622779400) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 778263) (lf 864770297587499024) (lf 8117459212916736180292) (lf 778263)) (node (lf 127008023044231) (lf 9150548926545760272430) (lf 127008023044231) (lf 127008023044231)) (node (lf 7047274535) (lf 120959097602096) (lf 7047274535) (lf 7047274535)) (node (lf 3195157) (lf 846753701128798220) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3473751) (lf 9003074048749571244070) (lf 1409392645)) (node (lf 102266259726474) (lf 837755296490422296) (lf 102266259726474) (lf 102266259726474)) (node (lf 62128917192783) (lf 9298239990318203011150) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991999184944) (lf 990902975072010314) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 13892968591) (lf 107214597963811) (lf 972880879511109680) (lf 13892968591)) (node (lf 102816619585683) (lf 1135039055815114776) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571222) (lf 860280996711710732) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 1098955282677071880) (lf 16577650871) (lf 16577650871))) (node (node (lf 84628054252200188107210772) (lf 1008913531129298998) (lf 1044943972181000248) (lf 84628054252200188107210772)) (node (lf 12685107357) (lf 7600923341861002149928) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 1004418176765280294) (lf 1843297) (lf 1843297)) (node (lf 1056887) (lf 118753162035208) (lf 1056887) (lf 1056887))) (node (node (lf 1564815) (lf 9297861653864642740240) (lf 8560235114981610897478) (lf 1564815)) (node (lf 5973352517) (lf 7896071254737473241142) (lf 5973352517) (lf 5973352517)) (node (lf 8121032805) (lf 122608163455032) (lf 8121032805) (lf 8121032805)) (node (lf 3473695) (lf 1098955282677628940) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 93463857528874) (lf 13355835527)) (node (lf 1351139265865924620) (lf 1080956277062172696) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 16309215443) (lf 9150666047623862812768) (lf 16309215443) (lf 16309215443)) (node (lf 8255332403) (lf 972892974609006674) (lf 8255332403) (lf 8255332403))) (node (node (lf 10738606222) (lf 1135014318145765392) (lf 1044943972181000240) (lf 10738606222)) (node (lf 93696104730989123407855638) (lf 8264961085922410414108) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136904298930391) (lf 972854491702034444) (lf 136904298930391) (lf 136904298930391)) (node (lf 136905775456473) (lf 891806189405683720) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12550627467) (lf 963877535526600768) (lf 1098999263142838328) (lf 12550627467)) (node (lf 1564847) (lf 9150593959243499175976) (lf 1564847) (lf 1564847)) (node (lf 942187) (lf 909832139498405930) (lf 942187) (lf 942187)) (node (lf 1958111) (lf 765688905688498188) (lf 1958111) (lf 1958111))) (node (node (lf 15100813469) (lf 8264925050528321617936) (lf 8707908156658962727000) (lf 15100813469)) (node (lf 12175328519692063694914) (lf 9150666024534118629430) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1117024664621465768) (lf 134155384815672) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3162419) (lf 81369229557780) (lf 3162419) (lf 3162419)))) (node (node (node (lf 5033517067) (lf 3375473) (lf 8707755008982864412714) (lf 5033517067)) (node (lf 1071961176664227982) (lf 1080963973643681816) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14161584277) (lf 6375735304) (lf 14161584277) (lf 14161584277)) (node (lf 1675407239156768882) (lf 1098997069152944216) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 1220629) (lf 878304192388087836) (lf 1044950569250865200) (lf 1220629)) (node (lf 66524816023593) (lf 9298023790048298139676) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 1004400583371014164) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 129749620228104) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719763613) (lf 1135024766928781398) (lf 945859281344397372) (lf 121508719763613)) (node (lf 680003) (lf 9150422825756193669166) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 105015977410608) (lf 7852630117) (lf 7852630117)) (node (lf 3260675) (lf 972854491231944716) (lf 3260675) (lf 3260675))) (node (node (lf 88859811120682653817520134) (lf 9150422809263519252496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611403) (lf 8043708263219759530048) (lf 15906611403) (lf 15906611403)) (node (lf 1941613) (lf 1004411581708681284) (lf 1941613) (lf 1941613)) (node (lf 3350935) (lf 8707709960891962720276) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3440975) (lf 1098969576328527910) (lf 1138821)) (node (lf 31339370061833) (lf 8265123208911926280208) (lf 31339370061833) (lf 31339370061833)) (node (lf 100949364644900102929432590) (lf 8043744299713359953998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943823) (lf 1004423676470984774) (lf 16040943823) (lf 16040943823))) (node (node (lf 1171471) (lf 3391869) (lf 5369167920) (lf 1171471)) (node (lf 62126769446929) (lf 1008923970718318616) (lf 62126769446929) (lf 62126769446929)) (node (lf 65426781003847) (lf 120952655151112) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 801717702841434120) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 927848737299611694) (lf 1062952873400696888) (lf 12282159251)) (node (lf 35738222026781) (lf 8855220874082240544808) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810589) (lf 1062972117538930708) (lf 1810589) (lf 1810589)) (node (lf 114852675792886373586534460) (lf 107757508788232) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319067) (lf 1116971880478343184) (lf 1044942872669454404) (lf 1319067)) (node (lf 1035945575395639430) (lf 8855446057362144362542) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040927463) (lf 134153237332016) (lf 16040927463) (lf 16040927463)) (node (lf 3326229) (lf 8707709956493916209164) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1155205) (lf 3391835) (lf 882798990016774186) (lf 1155205)) (node (lf 1053944579064422538) (lf 981870486713761816) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6510223377) (lf 9150566962934502342742) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279994892218925104) (lf 1062972121162809418) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 44533509398541) (lf 878297594512916496) (lf 1098981670956531760) (lf 44533509398541)) (node (lf 1089973376620322962) (lf 7084306414808068325404) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 6510288983) (lf 122604942196748) (lf 6510288983) (lf 6510288983)) (node (lf 66528440393785) (lf 1062930883167813640) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3959660571) (lf 878307492936286266) (lf 115454224498744) (lf 3959660571)) (node (lf 16980123837) (lf 9298023796645367906344) (lf 16980123837) (lf 16980123837)) (node (lf 106389051217826615441096736) (lf 1062954526560845862) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1007735) (lf 134148203872264) (lf 1007735) (lf 1007735))) (node (node (lf 2214830105) (lf 7084306408210998558736) (lf 9003056051943247773766) (lf 2214830105)) (node (lf 5973254153) (lf 9150449851752004452406) (lf 5973254153) (lf 5973254153)) (node (lf 108807751488355205487820840) (lf 122609103093816) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3211559) (lf 6272640663966070390804) (lf 3211559) (lf 3211559)))) (node (node (node (lf 891803995751956615) (lf 3195235) (lf 1098971775351849002) (lf 891803995751956615)) (node (lf 26941189316623) (lf 864786790262095896) (lf 26941189316623) (lf 26941189316623)) (node (lf 16309182611) (lf 118760074371160) (lf 16309182611) (lf 16309182611)) (node (lf 16443662547) (lf 1044957723190165586) (lf 16443662547) (lf 16443662547))) (node (node (lf 3422724115) (lf 107214597963800) (lf 972888576092618800) (lf 3422724115)) (node (lf 855784546461073558) (lf 7084387479601361141788) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 51133398278219) (lf 1044957718492545036) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905708437720) (lf 1062942977795899400) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 33537050976269) (lf 1080969471201927232) (lf 882808886426894396) (lf 33537050976269)) (node (lf 70922862534705) (lf 9298275998224501112872) (lf 70922862534705) (lf 70922862534705)) (node (lf 1990885) (lf 972882534281707562) (lf 1990885) (lf 1990885)) (node (lf 8658067569) (lf 7305676342096147333132) (lf 8658067569) (lf 8658067569))) (node (node (lf 1008911880453062800) (lf 6863008529720864587792) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 99740291233317385788735498) (lf 8855301948771138011194) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742763) (lf 122608163618876) (lf 7315742763) (lf 7315742763)) (node (lf 3326259) (lf 1044916484390125588) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13624254603) (lf 3482023) (lf 8560280135584721895466) (lf 13624254603)) (node (lf 3288719377) (lf 1116994970222805016) (lf 3288719377) (lf 3288719377)) (node (lf 16443449541) (lf 14965735432) (lf 16443449541) (lf 16443449541)) (node (lf 139104933028083) (lf 1044957723861254236) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1243008891927830546) (lf 981891931620196380) (lf 1044953867785797680) (lf 1243008891927830546)) (node (lf 1531963) (lf 9298086840443081441308) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 1004406080929234964) (lf 15101305051) (lf 15101305051)) (node (lf 16846250171) (lf 107756703383560) (lf 16846250171) (lf 16846250171))) (node (node (lf 6936696433977169445004) (lf 1135026965952036954) (lf 8117513251714218213436) (lf 6936696433977169445004)) (node (lf 1728707) (lf 8043645202929371578414) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 122608700391472) (lf 16443580645) (lf 16443580645)) (node (lf 3178761) (lf 1098955282677366796) (lf 3178761) (lf 3178761))) (node (node (lf 100616656707719) (lf 8043645186436697161744) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832672909) (lf 9298086860234290741312) (lf 14832672909) (lf 14832672909)) (node (lf 139104396091627) (lf 972885278027612228) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473729) (lf 1044916484390387732) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204359) (lf 3211601) (lf 1044926379994841126) (lf 1204359)) (node (lf 15637749927) (lf 8855446040869469945872) (lf 15637749927) (lf 15637749927)) (node (lf 1071978770998051014) (lf 9298122896727891165262) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040714415) (lf 1062958376529264710) (lf 16040714415) (lf 16040714415))) (node (node (lf 9731956875) (lf 3359103) (lf 127550328602672) (lf 9731956875)) (node (lf 11289920813158002606098) (lf 1008926169741606936) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 119311441748167) (lf 127558314950664) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130803) (lf 891789696731021320) (lf 16712130803) (lf 16712130803))) (node (node (lf 14429905047) (lf 1080971124630487086) (lf 972885277557686328) (lf 14429905047)) (node (lf 68723570860061) (lf 7600878305864728363048) (lf 68723570860061) (lf 68723570860061)) (node (lf 794719) (lf 105014500917286) (lf 794719) (lf 794719)) (node (lf 139104664527037) (lf 108857020432392) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1826977) (lf 6715317483540607893520) (lf 8707854102468317904964) (lf 1826977)) (node (lf 7047012421) (lf 9298239972726016966702) (lf 7047012421) (lf 7047012421)) (node (lf 16040911047) (lf 882810542271004722) (lf 16040911047) (lf 16040911047)) (node (lf 3490073) (lf 8707745985290935238668) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1613957) (lf 3244381) (lf 1044928579018031146) (lf 1613957)) (node (lf 4093992973) (lf 1134992876326060056) (lf 4093992973) (lf 4093992973)) (node (lf 1728595) (lf 9298167937122211463254) (lf 1728595) (lf 1728595)) (node (lf 16175186156) (lf 122610042732624) (lf 16175186156) (lf 16175186156))) (node (node (lf 82209907429028706310520840) (lf 878304191582781456) (lf 972885277557686320) (lf 82209907429028706310520840)) (node (lf 2007219) (lf 6715398554930970476572) (lf 2007219) (lf 2007219)) (node (lf 5973401625) (lf 1004410478438940684) (lf 5973401625) (lf 5973401625)) (node (lf 70926621024313) (lf 846767993437601800) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 6107127819) (lf 1008913531397734458) (lf 129749620490296) (lf 6107127819)) (node (lf 1564735) (lf 9298086847040151207976) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 122606955397162) (lf 123709890961569) (lf 123709890961569)) (node (lf 115457138689183988937637950) (lf 1062977062656868360) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 2214797329) (lf 9150341744470226436112) (lf 1044950569250865232) (lf 2214797329)) (node (lf 7047094281) (lf 9150512902146787754038) (lf 7047094281) (lf 7047094281)) (node (lf 136905372803301) (lf 118760074313784) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375405) (lf 6936741465019331723284) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2751602697) (lf 3342691) (lf 7969840210036866383914) (lf 2751602697)) (node (lf 91277957943850287122169894) (lf 1080959575597105176) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836819) (lf 122605478772744) (lf 14832836819) (lf 14832836819)) (node (lf 16846315699) (lf 1099000918718709842) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 117660831105048) (lf 115454224498736) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9150422815860589019164) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 1098955282677751820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615731) (lf 107756703318024) (lf 8389615731) (lf 8389615731))) (node (node (lf 85835946946058649289785356) (lf 963883583041880142) (lf 891816085681651772) (lf 85835946946058649289785356)) (node (lf 96718788228421268019740704) (lf 8264961095818015064110) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1892547) (lf 1044940128319766570) (lf 1892547) (lf 1892547)) (node (lf 8658034785) (lf 801717702841729036) (lf 8658034785) (lf 8658034785))) (node (node (lf 1384581) (lf 8264961079325340647440) (lf 1384581) (lf 1384581)) (node (lf 15772377291) (lf 8265105217603160948794) (lf 15772377291) (lf 15772377291)) (node (lf 15906726091) (lf 990896933999181884) (lf 15906726091) (lf 15906726091)) (node (lf 3522871) (lf 81369229623316) (lf 3522871) (lf 3522871)))) (node (node (node (lf 7453250302387237781643) (lf 3228021) (lf 882803388063301680) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 981890277923356696) (lf 35737416622097) (lf 35737416622097)) (node (lf 14832672917) (lf 107758515421192) (lf 14832672917) (lf 14832672917)) (node (lf 16980549875) (lf 1099000919389798492) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 1135014318951071772) (lf 1062970465587003440) (lf 10537312403)) (node (lf 94905178124558541550600218) (lf 9150566931048665137180) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810651) (lf 909808494965243924) (lf 1810651) (lf 1810651)) (node (lf 68727732084845) (lf 127550328602632) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 8117414155484147122316) (lf 1117024662070427760) (lf 9002983988851651575868) (lf 8117414155484147122316)) (node (lf 1613957) (lf 9298023799943902789678) (lf 1613957) (lf 1613957)) (node (lf 15906676933) (lf 12818448432) (lf 15906676933) (lf 15906676933)) (node (lf 3244301) (lf 76971183112204) (lf 3244301) (lf 3244301))) (node (node (lf 819750800968704134) (lf 9298023783451228373008) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120959836651660) (lf 9150548936441364922432) (lf 120959836651660) (lf 120959836651660)) (node (lf 16980517101) (lf 1044942878508122180) (lf 16980517101) (lf 16980517101)) (node (lf 3178821) (lf 8707908119275567382548) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597587) (lf 3293523) (lf 7969840207837843128358) (lf 1597587)) (node (lf 3154468875) (lf 9298239956233342550032) (lf 3154468875) (lf 3154468875)) (node (lf 8781650092016033906830) (lf 8855446074954330406990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695729) (lf 945866978798223434) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 11745222795) (lf 3473791) (lf 891816085010481200) (lf 11745222795)) (node (lf 16308953267) (lf 1080987063388209176) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 134155384815624) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 972854491231649800) (lf 16577880279) (lf 16577880279))) (node (node (lf 48929945329673) (lf 878307492667850806) (lf 909835981346619448) (lf 48929945329673)) (node (lf 8389107741) (lf 7084387486198430908456) (lf 8389107741) (lf 8389107741)) (node (lf 1843423) (lf 105014500982822) (lf 1843423) (lf 1843423)) (node (lf 1139548161054572732) (lf 1062958370958917640) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1826971) (lf 8043483056850111528976) (lf 990900775847329862) (lf 1826971)) (node (lf 5436399625) (lf 8855274924974350483510) (lf 5436399625) (lf 5436399625)) (node (lf 15503777959) (lf 1004421476105519154) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 972854491232206860) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3375457) (lf 7305712387385840779306) (lf 4764803079)) (node (lf 7315365937) (lf 927833887449874456) (lf 7315365937) (lf 7315365937)) (node (lf 12470404365078690807826) (lf 9150593986731289870426) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7852679251) (lf 129755190755408) (lf 7852679251) (lf 7852679251))) (node (node (lf 87970662170764) (lf 981891930814890000) (lf 108857020432432) (lf 87970662170764)) (node (lf 2007189) (lf 8855220867485170778140) (lf 2007189) (lf 2007189)) (node (lf 66526963769369) (lf 945860934504169484) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643491687329514818043960) (lf 801734195516096520) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 12550643867) (lf 927847081589604387) (lf 1062968266563715128) (lf 12550643867)) (node (lf 516143) (lf 8265123222106065813544) (lf 516143) (lf 516143)) (node (lf 123709958095008) (lf 1004406082405629994) (lf 123709958095008) (lf 123709958095008)) (node (lf 2056383) (lf 6936642381429482881036) (lf 2056383) (lf 2056383))) (node (node (lf 6509830161) (lf 7084333429808762830864) (lf 1062970465587003472) (lf 6509830161)) (node (lf 12101532535098593296392) (lf 9298140897932261146678) (lf 12101532535098593296392) (lf 12101532535098593296392)) (node (lf 1117024664621465828) (lf 127558314950712) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408175) (lf 846758097833033748) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2885787659) (lf 3244397) (lf 7305793452179133595690) (lf 2885787659)) (node (lf 131403384971407) (lf 864791188308672536) (lf 131403384971407) (lf 131403384971407)) (node (lf 14832787653) (lf 105014769303560) (lf 14832787653) (lf 14832787653)) (node (lf 68727597867123) (lf 1044957723592818776) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 14161207443) (lf 136352529055768) (lf 129749620490288) (lf 14161207443)) (node (lf 31339772715033) (lf 8043645193033766928412) (lf 31339772715033) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 860280997248581652) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 115454224236552) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186381) (lf 1135020368882270286) (lf 909830484191166524) (lf 103914386186381)) (node (lf 1597507) (lf 7084387489496965791790) (lf 1597507) (lf 1597507)) (node (lf 1089999768121016514) (lf 1099000916034355242) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 8657838145) (lf 891789696731316236) (lf 8657838145) (lf 8657838145))) (node (node (lf 30239724216359) (lf 7084387473004291375120) (lf 30239724216359) (lf 30239724216359)) (node (lf 8634058124478159274122) (lf 9150593969139103825978) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 1098983325056270396) (lf 16846250187) (lf 16846250187)) (node (lf 3440955) (lf 846758099175309332) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1946296333) (lf 3375481) (lf 990889780730806320) (lf 1946296333)) (node (lf 3288670225) (lf 1135012667535654936) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269854691476) (lf 111063492804616) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16980582645) (lf 1099005867393450088) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286293) (lf 927848736896958504) (lf 1099008059235991600) (lf 1286293)) (node (lf 138001260109995) (lf 9150666010240467468316) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 1004418175557320724) (lf 14832853149) (lf 14832853149)) (node (lf 68727329366109) (lf 103359462211592) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 778273) (lf 756683904919994384) (lf 9003074060844199149628) (lf 778273)) (node (lf 5839052807) (lf 9298086850338686091310) (lf 5839052807) (lf 5839052807)) (node (lf 1876165) (lf 122609640030256) (lf 1876165) (lf 1876165)) (node (lf 3457297) (lf 1062926485121597452) (lf 3457297) (lf 3457297))) (node (node (lf 1035927981531652230) (lf 8855364976076177129488) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129757137633420) (lf 9150566950839874437184) (lf 129757137633420) (lf 129757137633420)) (node (lf 7584211023) (lf 1062957271447494724) (lf 7584211023) (lf 7584211023)) (node (lf 3375433) (lf 91263223595046) (lf 3375433) (lf 3375433)))))) (node (node (node (node (node (lf 155659) (lf 3244363) (lf 990883183661023270) (lf 155659)) (node (lf 31338833174537) (lf 8855401004873196158992) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 9150666030031676768320) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 108864469598278) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537279629) (lf 3187075) (lf 107756703383600) (lf 10537279629)) (node (lf 35737416572945) (lf 1117005965339246616) (lf 35737416572945) (lf 35737416572945)) (node (lf 48934106587207) (lf 118760074313736) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980549861) (lf 747674506507681800) (lf 16980549861) (lf 16980549861))) (node (node (lf 3691192343) (lf 878301994572759086) (lf 972880879511109688) (lf 3691192343)) (node (lf 9224227823600260169882) (lf 7084333443002902364200) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101304989) (lf 1044916484390510612) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658419772) (lf 1062952873400696840) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 516111) (lf 963849490866044944) (lf 8560181070686570725444) (lf 516111)) (node (lf 1035945575865442498) (lf 8265123225404600696878) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 7449927719) (lf 122610311200816) (lf 7449927719) (lf 7449927719)) (node (lf 3227925) (lf 7969840193544191967244) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3490135) (lf 801734195516145706) (lf 4630618117)) (node (lf 128655344124075) (lf 864776894657298456) (lf 128655344124075) (lf 128655344124075)) (node (lf 53331750412305) (lf 9298276019115222040654) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225344864161882050265136) (lf 1044946177043005514) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1187857) (lf 107212047581200) (lf 990895278289027120) (lf 1187857)) (node (lf 133603213631667) (lf 1135043453861691416) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061472918) (lf 765688908842614796) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 81367081844744) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84628054252200188107210760) (lf 1080971125167358006) (lf 1062958370958917688) (lf 84628054252200188107210760)) (node (lf 16980091067) (lf 8265006128515753967656) (lf 16980091067) (lf 16980091067)) (node (lf 53332555800657) (lf 1004421475300212774) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056879) (lf 120952453726216) (lf 1056879) (lf 1056879))) (node (node (lf 1826959) (lf 6420223621556246741008) (lf 8560262136579375169606) (lf 1826959)) (node (lf 7047094341) (lf 8043645207327418089526) (lf 7047094341) (lf 7047094341)) (node (lf 8121098345) (lf 107764957872184) (lf 8121098345) (lf 8121098345)) (node (lf 3490079) (lf 8560262104693537964044) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 972870983906426922) (lf 11208417415)) (node (lf 1351139265865973772) (lf 1116985074618007576) (lf 1351139265865973772) (lf 1351139265865973772)) (node (lf 14430134419) (lf 9298240000213807661152) (lf 14430134419) (lf 14430134419)) (node (lf 7718199347) (lf 1004421478253002834) (lf 7718199347) (lf 7718199347))) (node (node (lf 10738606220) (lf 107212852920344) (lf 1062958370958917680) (lf 10738606220)) (node (lf 93696104730989123407757334) (lf 8855256896282189807644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711950553) (lf 1004423672578670604) (lf 16711950553) (lf 16711950553)) (node (lf 136905641238745) (lf 972870983906312200) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14698111115) (lf 981891934036115520) (lf 1062977062656868408) (lf 14698111115)) (node (lf 1581121) (lf 9298167911833444024360) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 105014769614890) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1958079) (lf 765688906225369100) (lf 1958079) (lf 1958079))) (node (node (lf 12953329809) (lf 8855220860888101011472) (lf 9003074076237361938520) (lf 12953329809)) (node (lf 12175256455500754599946) (lf 9298239977124063477814) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1117024664621449384) (lf 882810542942093372) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3227955) (lf 945837291111579668) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9597722763) (lf 3408241) (lf 990885382684540970) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1116992771199516696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836805) (lf 14965669896) (lf 14832836805) (lf 14832836805)) (node (lf 1675405039932162148) (lf 1098997064119607384) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 15944596496403) (lf 878307490923020316) (lf 1062964968028782640) (lf 15944596496403)) (node (lf 66524816023577) (lf 8043708243428550230044) (lf 66524816023577) (lf 66524816023577)) (node (lf 68725987057693) (lf 122605479067668) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846315739) (lf 134148203610120) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386137229) (lf 1008926176385433690) (lf 990895278289190972) (lf 103914386137229)) (node (lf 1614019) (lf 9297996778346138517550) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 122608163455024) (lf 7315693637) (lf 7315693637)) (node (lf 3285391) (lf 990868890009862156) (lf 3285391) (lf 3285391))) (node (node (lf 100617059377319) (lf 9297996761853464100880) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722061) (lf 8265069192104676802624) (lf 14832722061) (lf 14832722061)) (node (lf 7584194667) (lf 1004413780731969604) (lf 7584194667) (lf 7584194667)) (node (lf 3375425) (lf 7748515297854340235284) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3457359) (lf 846767993437749286) (lf 1204357)) (node (lf 57728186064937) (lf 8855419019271705673744) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405532717255) (lf 8265105228598277226574) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943791) (lf 1044943978019749958) (lf 16040943791) (lf 16040943791))) (node (node (lf 3154255887) (lf 3416479) (lf 115454224302128) (lf 3154255887)) (node (lf 91882494649641645491159056) (lf 1080981565829988376) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 47834326425623) (lf 122610311200776) (lf 47834326425623) (lf 47834326425623)) (node (lf 8121147479) (lf 76969572139016) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 963877534318641198) (lf 1098981670956531768) (lf 14429642899)) (node (lf 68723839311931) (lf 9150368779262130241576) (lf 68723839311931) (lf 68723839311931)) (node (lf 16980353181) (lf 1098959680724262932) (lf 16980353181) (lf 16980353181)) (node (lf 139105067245805) (lf 972885277557686280) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1319063) (lf 1134986279256260624) (lf 1062957271447371844) (lf 1319063)) (node (lf 8486466157489704943750) (lf 9150593962542034059310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577798375) (lf 134155384815664) (lf 16577798375) (lf 16577798375)) (node (lf 3375385) (lf 9002857861673805905932) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13221601413) (lf 3490139) (lf 891806189405732906) (lf 13221601413)) (node (lf 4094042155) (lf 1008892084880637976) (lf 4094042155) (lf 4094042155)) (node (lf 7583965201) (lf 9298140915524447191126) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107241) (lf 1098989367538212938) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44533509398537) (lf 878301992559493136) (lf 891820483057057840) (lf 44533509398537)) (node (lf 1548467) (lf 8855193845887406506012) (lf 1548467) (lf 1548467)) (node (lf 66526963769431) (lf 860290892316508172) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077785) (lf 765703198936973320) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 6107144219) (lf 927848738104918074) (lf 118753162035256) (lf 6107144219)) (node (lf 139101174472861) (lf 8265069178910537269288) (lf 139101174472861) (lf 139101174472861)) (node (lf 106390194929471084095537184) (lf 1098983323579875366) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007727) (lf 1044950569250865160) (lf 1007727) (lf 1007727))) (node (node (lf 2214830097) (lf 7600815242275805528080) (lf 9003074066341757288518) (lf 2214830097)) (node (lf 7046995977) (lf 9298023804341949300790) (lf 7046995977) (lf 7046995977)) (node (lf 136905372803303) (lf 12818448440) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227943) (lf 765693303735009300) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1677795335) (lf 3228003) (lf 7231970447087142141994) (lf 1677795335)) (node (lf 61026184060967) (lf 927837185984806936) (lf 61026184060967) (lf 61026184060967)) (node (lf 133605361377491) (lf 127558314950719) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 1062964968028889170) (lf 16577880275) (lf 16577880275))) (node (node (lf 5570207763) (lf 107214866432024) (lf 990902974870536240) (lf 5570207763)) (node (lf 1107989974220161190) (lf 7600896313666168111132) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 67626072694859) (lf 1062954524816015372) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905708339416) (lf 97859890708488) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 51129237020685) (lf 1080971125838446656) (lf 8117450201319434911804) (lf 51129237020685)) (node (lf 96716463925156082222497824) (lf 6863008546213539004462) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876163) (lf 1004421475568648234) (lf 1876163) (lf 1876163)) (node (lf 8658067553) (lf 765688907835981836) (lf 8658067553) (lf 8658067553))) (node (node (lf 319523) (lf 7084369458605781860368) (lf 319523) (lf 319523)) (node (lf 14698537163) (lf 9150449853951027707962) (lf 14698537163) (lf 14698537163)) (node (lf 7181262891) (lf 945860937725395004) (lf 7181262891) (lf 7181262891)) (node (lf 3359031) (lf 1062930883168043028) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11476787339) (lf 3506545) (lf 9003001993354556440618) (lf 11476787339)) (node (lf 7583703087) (lf 1135009369000722456) (lf 7583703087) (lf 7583703087)) (node (lf 14564237461) (lf 105015977410568) (lf 14564237461) (lf 14564237461)) (node (lf 16712114419) (lf 1062970465587028060) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243006692703223812) (lf 1008913529384468508) (lf 1062968266563715120) (lf 1243006692703223812)) (node (lf 33539064487979) (lf 9150548916650155622428) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 882810540257738772) (lf 15101305051) (lf 15101305051)) (node (lf 16846119099) (lf 108856349229064) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117288054694580748428) (lf 1080987068958376032) (lf 8707809062073997606972) (lf 8117288054694580748428)) (node (lf 1613893) (lf 8265006131814288850990) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 108864469516336) (lf 15638241477) (lf 15638241477)) (node (lf 3211529) (lf 846753699786588172) (lf 3211529) (lf 3211529))) (node (node (lf 127005875314855) (lf 8265006115321614434320) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906414733) (lf 8043744292016778559552) (lf 15906414733) (lf 15906414733)) (node (lf 16175177963) (lf 1004421477313478724) (lf 16175177963) (lf 16175177963)) (node (lf 3506497) (lf 1062930883168305172) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597575) (lf 3162451) (lf 1062940778772758566) (lf 1597575)) (node (lf 15570641062) (lf 9150593946049359642640) (lf 15570641062) (lf 15570641062)) (node (lf 999912930287337614) (lf 8265123242996786741326) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8855513644349823500462) (lf 1062972120894373958) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956871) (lf 3383707) (lf 129749620293680) (lf 9731956871)) (node (lf 11289920815357025861650) (lf 1080983764853276696) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804250415303) (lf 129755190755336) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 909804095508938760) (lf 16712130791) (lf 16712130791))) (node (node (lf 963870385950048390) (lf 1116999921649516590) (lf 990899676335603768) (lf 963870385950048390)) (node (lf 4362575901) (lf 8264961092519480180776) (lf 4362575901) (lf 4362575901)) (node (lf 778331) (lf 122606686961702) (lf 778331) (lf 778331)) (node (lf 139104127525053) (lf 945864778902454280) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1269911) (lf 6862891436130552741904) (lf 8707908145663846449220) (lf 1269911)) (node (lf 4765294601) (lf 9298276001523035996206) (lf 4765294601) (lf 4765294601)) (node (lf 16040911015) (lf 1004410480989077554) (lf 16040911015) (lf 16040911015)) (node (lf 3522841) (lf 891789697402585100) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1105927) (lf 3277149) (lf 1062942977795948586) (lf 1105927)) (node (lf 7315365931) (lf 783718697226534936) (lf 7315365931) (lf 7315365931)) (node (lf 63228026216531) (lf 9150666042126304673878) (lf 63228026216531) (lf 63228026216531)) (node (lf 16175186152) (lf 122610311200848) (lf 16175186152) (lf 16175186152))) (node (node (lf 82209907429036952849072140) (lf 878307490117713936) (lf 1044942872669356080) (lf 82209907429036952849072140)) (node (lf 1548437) (lf 7084333436405832597532) (lf 1548437) (lf 1548437)) (node (lf 66526426882073) (lf 891817738975625228) (lf 66526426882073) (lf 66526426882073)) (node (lf 66527500640313) (lf 882796790993436680) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 6107389979) (lf 1080971125435793466) (lf 134148203872312) (lf 6107389979)) (node (lf 532543) (lf 8265105207707556298792) (lf 532543) (lf 532543)) (node (lf 123709958095064) (lf 105014769418282) (lf 123709958095064) (lf 123709958095064)) (node (lf 2056439) (lf 1099005860212703240) (lf 2056439) (lf 2056439))) (node (node (lf 4362346521) (lf 9297915697060171284496) (lf 1044953867785797712) (lf 4362346521)) (node (lf 7047159817) (lf 8855401025763917086774) (lf 7047159817) (lf 7047159817)) (node (lf 132506789388457) (lf 122610042732600) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391789) (lf 7969759133148945661972) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2751668233) (lf 3211625) (lf 8117414162626811232298) (lf 2751668233)) (node (lf 91277957943850287122169870) (lf 1116988373152940056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14564352197) (lf 105014500835336) (lf 14564352197) (lf 14564352197)) (node (lf 16309182643) (lf 990910671653404760) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 119859854393368) (lf 118753162035248) (lf 10403094675)) (node (lf 35737953558569) (lf 9297996768450533867548) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 1099000914021089292) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615723) (lf 108856349163528) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127537679366701088780) (lf 981897981551394894) (lf 8117459208518689669180) (lf 85837127537679366701088780)) (node (lf 12953567420) (lf 8855256906177794457646) (lf 12953567420) (lf 12953567420)) (node (lf 1990891) (lf 1044928579018416170) (lf 1990891) (lf 1990891)) (node (lf 8658034753) (lf 76969572433932) (lf 8658034753) (lf 8658034753))) (node (node (lf 1876137) (lf 8855256889685120040976) (lf 1876137) (lf 1876137)) (node (lf 14698504331) (lf 8855419042361449857082) (lf 14698504331) (lf 14698504331)) (node (lf 15906726059) (lf 1004423675799896124) (lf 15906726059) (lf 15906726059)) (node (lf 3211577) (lf 1062930883168108564) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1155085) (lf 3277173) (lf 891810587452260400) (lf 1155085)) (node (lf 62126769446959) (lf 1008911876090232856) (lf 62126769446959) (lf 62126769446959)) (node (lf 16443285653) (lf 122608700391432) (lf 16443285653) (lf 16443285653)) (node (lf 2007283) (lf 1062977068226936936) (lf 2007283) (lf 2007283))) (node (node (lf 1220755) (lf 878297596123529256) (lf 1098999263142838320) (lf 1220755)) (node (lf 103916399648939) (lf 8855446047466539712540) (lf 103916399648939) (lf 103916399648939)) (node (lf 16980353243) (lf 1004413777510744084) (lf 16980353243) (lf 16980353243)) (node (lf 68727732084829) (lf 129749620293640) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 8117414157133615890572) (lf 1135039060579942512) (lf 8707854098070271393852) (lf 8117414157133615890572)) (node (lf 1630279) (lf 8265069182209072152622) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 6375997488) (lf 1941733) (lf 1941733)) (node (lf 3375377) (lf 972854491232010252) (lf 3375377) (lf 3375377))) (node (node (lf 1035927981531660455) (lf 7896134284241535614992) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129755929673868) (lf 9298122889031309770816) (lf 129755929673868) (lf 129755929673868)) (node (lf 16980484325) (lf 1044942872669577284) (lf 16980484325) (lf 16980484325)) (node (lf 3260741) (lf 765703199876530214) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 873778601320824964) (lf 3342675) (lf 8560136018197622521894) (lf 873778601320824964)) (node (lf 102816082649227) (lf 9298275985030361579536) (lf 102816082649227) (lf 102816082649227)) (node (lf 6510223439) (lf 9150593980134220103758) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 972888583004946506) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 13892706443) (lf 3506559) (lf 909830483788398640) (lf 13892706443)) (node (lf 12550824083) (lf 1117015860944044056) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 860268902083624972) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 990868890009567240) (lf 16577880247) (lf 16577880247))) (node (node (lf 48932092846101) (lf 927848737836482614) (lf 108857020432440) (lf 48932092846101)) (node (lf 12953559227) (lf 8855274917277769089064) (lf 12953559227) (lf 12953559227)) (node (lf 1827035) (lf 122606687027238) (lf 1827035) (lf 1827035)) (node (lf 1139548160517701820) (lf 1098987168514752520) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1237135) (lf 8264843985735028801552) (lf 1044943972181082182) (lf 1237135)) (node (lf 7047159879) (lf 9150422830154240180278) (lf 7047159879) (lf 7047159879)) (node (lf 9076870068535266164902) (lf 1044957721042681906) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 990868890010124300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617368583) (lf 3408225) (lf 801734197529428010) (lf 2617368583)) (node (lf 7315267597) (lf 963862685005709336) (lf 7315267597) (lf 7315267597)) (node (lf 12470512451469747699730) (lf 9298167939321234718810) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 7852679219) (lf 129757338239056) (lf 7852679219) (lf 7852679219))) (node (node (lf 87970662170764) (lf 1008913528579162128) (lf 945864778902454320) (lf 87970662170764)) (node (lf 134153036513428) (lf 9150368772665060474908) (lf 134153036513428) (lf 134153036513428)) (node (lf 8120901657) (lf 945832893937762316) (lf 8120901657) (lf 8120901657)) (node (lf 113643749955258445145505848) (lf 93462246801416) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14698127515) (lf 927847081589628992) (lf 1098997064119550008) (lf 14698127515)) (node (lf 1581247) (lf 8855419032465845207080) (lf 1581247) (lf 1581247)) (node (lf 123709958062240) (lf 882810541734133802) (lf 123709958062240) (lf 123709958062240)) (node (lf 2023663) (lf 666609716033650700) (lf 2023663) (lf 2023663))) (node (node (lf 6510092321) (lf 7600842263873569800208) (lf 1062977062656868432) (lf 6510092321)) (node (lf 12101532535098593280008) (lf 8855446061760190873654) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 9150666052579048063144) (lf 129749620613176) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3457327) (lf 882786895388868628) (lf 3457327) (lf 3457327)))) (node (node (node (lf 5033271307) (lf 3260781) (lf 8560172049193664806954) (lf 5033271307)) (node (lf 855780147877691534) (lf 927841584031383576) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16443482323) (lf 93464864047112) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867109) (lf 1062968272133914712) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161240211) (lf 138551552344088) (lf 134148203872304) (lf 14161240211)) (node (lf 66524279136297) (lf 8265006121918684200988) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 1004396185324437524) (lf 1810525) (lf 1810525)) (node (lf 16980599027) (lf 118753161773064) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 981902379597906006) (lf 7969903270327254335548) (lf 121506572230797)) (node (lf 565315) (lf 7600896323561772761134) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 105015306240048) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 909804095509233676) (lf 3162371) (lf 3162371))) (node (node (lf 56628540203047) (lf 7600896307069098344464) (lf 56628540203047) (lf 56628540203047)) (node (lf 14832722117) (lf 9298167921729048674362) (lf 14832722117) (lf 14832722117)) (node (lf 16846250155) (lf 1099000917242314812) (lf 16846250155) (lf 16846250155)) (node (lf 3473723) (lf 7748479269057321205780) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9887580933094851559428) (lf 3424633) (lf 1044932977064558640) (lf 9887580933094851559428)) (node (lf 7583703081) (lf 963883575726948376) (lf 7583703081) (lf 7583703081)) (node (lf 1098997070428668052) (lf 122609103093768) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 16712114405) (lf 1099008064269221996) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220741) (lf 963877533915988008) (lf 846774591849726002) (lf 1220741)) (node (lf 7010609527555859234970) (lf 9298239962830412316700) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843421) (lf 972882532805312532) (lf 1843421) (lf 1843421)) (node (lf 68727329366077) (lf 945859281344233480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 221199) (lf 783705503086870544) (lf 891820483728162884) (lf 221199)) (node (lf 47834057990151) (lf 8043744282121173909550) (lf 47834057990151) (lf 47834057990151)) (node (lf 1892455) (lf 118760074313776) (lf 1892455) (lf 1892455)) (node (lf 3490065) (lf 1098955282677432332) (lf 3490065) (lf 3490065))) (node (node (lf 1384489) (lf 9150512881256066826256) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 9298140903429819285568) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1062972120760156228) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 882796790993518630) (lf 3424585) (lf 3424585)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 1044926379994775590) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 9150548910053085855760) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929465414) (lf 9298239982621621616704) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194319) (lf 1004418178912763974) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3219847) (lf 108856349229104) (lf 10537246853)) (node (lf 62126769446953) (lf 1135020364117164056) (lf 62126769446953) (lf 62126769446953)) (node (lf 65426915254355) (lf 118753631862792) (lf 65426915254355) (lf 65426915254355)) (node (lf 2072821) (lf 765688905285599240) (lf 2072821) (lf 2072821))) (node (node (lf 5838675991) (lf 878304193596047406) (lf 990895278289027128) (lf 5838675991)) (node (lf 1548349) (lf 7600842277067709333544) (lf 1548349) (lf 1548349)) (node (lf 139103322218653) (lf 1044957719029415956) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658288700) (lf 1098981670956531720) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778255) (lf 1008885487810838544) (lf 8707755023276515573828) (lf 778255)) (node (lf 963883583311200390) (lf 8855419035764380090414) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7986798631) (lf 127556167467056) (lf 7986798631) (lf 7986798631)) (node (lf 3277077) (lf 8117414146134136815628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630683653) (lf 3539287) (lf 93462246850602) (lf 4630683653)) (node (lf 128654538793098) (lf 927827290380009496) (lf 128654538793098) (lf 128654538793098)) (node (lf 62127843434513) (lf 8265123247394833252438) (lf 62127843434513) (lf 62127843434513)) (node (lf 111225898279995991998988336) (lf 1044957722653294666) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 26939175837705) (lf 878287698908119056) (lf 1044938474622779440) (lf 26939175837705)) (node (lf 133602945163411) (lf 6420223628153316507676) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798001593970114710) (lf 1004396184787566604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 846758097832804360) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1116999922186387510) (lf 1098987168514752568) (lf 1269787)) (node (lf 139100906021021) (lf 8855301938875533361192) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555735073) (lf 1004423674323501094) (lf 53332555735073) (lf 53332555735073)) (node (lf 1056863) (lf 127550328799240) (lf 1056863) (lf 1056863))) (node (node (lf 8191210140627507527822) (lf 6715371526736136437776) (lf 8707854103567829532742) (lf 8191210140627507527822)) (node (lf 5436383241) (lf 8265006136212335362102) (lf 5436383241) (lf 5436383241)) (node (lf 7584161833) (lf 122608700391480) (lf 7584161833) (lf 7584161833)) (node (lf 3522847) (lf 9002983962463372509196) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 990885382684344362) (lf 13355901063)) (node (lf 1433647) (lf 819750793317302296) (lf 1433647) (lf 1433647)) (node (lf 16309248211) (lf 9298276029010826690656) (lf 16309248211) (lf 16309248211)) (node (lf 16577896691) (lf 990907373118521426) (lf 16577896691) (lf 16577896691))) (node (node (lf 1204243) (lf 107213658325016) (lf 1098987168514752560) (lf 1204243)) (node (lf 135801968418983) (lf 9150404801462079504412) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354476007638) (lf 1044940126306500620) (lf 136354476007638) (lf 136354476007638)) (node (lf 1121531563521933528) (lf 990885382684229640) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14698373275) (lf 1008913531800387648) (lf 1099008059235991608) (lf 14698373275)) (node (lf 35738222010417) (lf 9150666016837537234984) (lf 35738222010417) (lf 35738222010417)) (node (lf 1892581) (lf 945860936517435434) (lf 1892581) (lf 1892581)) (node (lf 1126035162746568894) (lf 6936741460621285212172) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 15100813457) (lf 9150368766067990708240) (lf 9003074078436385194076) (lf 15100813457)) (node (lf 12175328513094792527882) (lf 7600923351756606799930) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1925227) (lf 1004410481660166204) (lf 1925227) (lf 1925227)) (node (lf 3277107) (lf 972858889278455828) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10403029131) (lf 3441009) (lf 1044928579018293290) (lf 10403029131)) (node (lf 3288719401) (lf 1135007169977434136) (lf 3288719401) (lf 3288719401)) (node (lf 16443482329) (lf 122607492284424) (lf 16443482329) (lf 16443482329)) (node (lf 1675407238955417700) (lf 1099000919121363032) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 15944596496389) (lf 927848736091652124) (lf 1098993765584617520) (lf 15944596496389)) (node (lf 66524279021593) (lf 8265069172313467502620) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567320846489067610) (lf 846758098034458644) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 16846315707) (lf 846774590507466760) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572181645) (lf 1080983770423492698) (lf 1044938474622943292) (lf 121506572181645)) (node (lf 1630403) (lf 7600923345159537033262) (lf 1630403) (lf 1630403)) (node (lf 7852564549) (lf 107764957872176) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1044912086343614476) (lf 3293443) (lf 3293443))) (node (node (lf 96218610196615) (lf 7600923328666862616592) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906463885) (lf 8855365002464456196160) (lf 15906463885) (lf 15906463885)) (node (lf 8389533805) (lf 122608700489796) (lf 8389533805) (lf 8389533805)) (node (lf 3408193) (lf 7748524305053594992660) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 882796790993584166) (lf 1597573)) (node (lf 57727649128457) (lf 9150566924451595370512) (lf 57727649128457) (lf 57727649128457)) (node (lf 113813078204559) (lf 8855401038958056620110) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040911055) (lf 1044943972181205062) (lf 16040911055) (lf 16040911055))) (node (node (lf 5301739535) (lf 3506557) (lf 118753161838640) (lf 5301739535)) (node (lf 1466419) (lf 1117010363385823256) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 127556167467016) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 846753699786227720) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 981891932828155950) (lf 891820483057057848) (lf 12282159239)) (node (lf 4094124061) (lf 9297942731852075089960) (lf 4094124061) (lf 4094124061)) (node (lf 16980353181) (lf 1099000914557960212) (lf 16980353181) (lf 16980353181)) (node (lf 139105067180221) (lf 1044942872669356040) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1319055) (lf 6198808649475800924176) (lf 8117513256112264724548) (lf 1319055)) (node (lf 5436399685) (lf 9298167915131978907694) (lf 5436399685) (lf 5436399685)) (node (lf 15638257863) (lf 105015306289202) (lf 15638257863) (lf 15638257863)) (node (lf 3424537) (lf 7305793435686459179020) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1220741) (lf 3178845) (lf 93463857463338) (lf 1220741)) (node (lf 3288686605) (lf 1080949679992307736) (lf 3288686605) (lf 3288686605)) (node (lf 62128917192721) (lf 8855446079352376918102) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124990184) (lf 1099000918181838922) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 82208726765350394861289480) (lf 837748699420712976) (lf 107757508788272) (lf 82208726765350394861289480)) (node (lf 16443220147) (lf 9150341751067296202780) (lf 16443220147) (lf 16443220147)) (node (lf 53332287348761) (lf 1004406080392364044) (lf 53332287348761) (lf 53332287348761)) (node (lf 66528306077753) (lf 91262686642184) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 6107127827) (lf 963877535123947578) (lf 120952453726264) (lf 6107127827)) (node (lf 16980091037) (lf 8855364989270316662824) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095471648) (lf 1099000915765919782) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 974959) (lf 1044953867785797640) (lf 974959) (lf 974959))) (node (node (lf 4362346525) (lf 8264898028930557345808) (lf 945866977925791818) (lf 4362346525)) (node (lf 7047159889) (lf 8265069186607118663734) (lf 7047159889) (lf 7047159889)) (node (lf 132506789404841) (lf 14965932088) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260711) (lf 6567806583544469602324) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1677795333) (lf 3260771) (lf 7305757423382114566186) (lf 1677795333)) (node (lf 25841409253391) (lf 963865983540641816) (lf 25841409253391) (lf 25841409253391)) (node (lf 133605092909203) (lf 105012755791880) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577880243) (lf 1062972121699680338) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 107215269134360) (lf 1062960569982206000) (lf 3422773267)) (node (lf 1107989974220161174) (lf 8264979100320919928860) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 104576584825608357357961242) (lf 1062926485121916940) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905574121688) (lf 3758489608) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 51131384569877) (lf 1116999922857476160) (lf 8560172059089269456956) (lf 51131384569877)) (node (lf 96718788228421268288241696) (lf 7084369475098456277038) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925351) (lf 990896932791222314) (lf 1925351) (lf 1925351)) (node (lf 8658067521) (lf 8560054939110678544396) (lf 8658067521) (lf 8658067521))) (node (node (lf 352291) (lf 7600878292670588829712) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 9298023806540972556346) (lf 15772278987) (lf 15772278987)) (node (lf 16040960235) (lf 972882535489667132) (lf 16040960235) (lf 16040960235)) (node (lf 3424567) (lf 1098959680723877908) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476885643) (lf 3539313) (lf 8707908131370195288106) (lf 11476885643)) (node (lf 35737416622121) (lf 927847081589604376) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443449493) (lf 122608163454984) (lf 16443449493) (lf 16443449493)) (node (lf 16712114419) (lf 1062972122370768988) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243008891726479364) (lf 1080971123422527516) (lf 1098997064119550000) (lf 1243008891726479364)) (node (lf 94902964506261946789871642) (lf 8265123215508996046876) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 139103322218715) (lf 1004410478975811604) (lf 139103322218715) (lf 139103322218715)) (node (lf 9298289549712696230074) (lf 5369167880) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8117414157133615939732) (lf 1117015865977405536) (lf 8560262131081817030716) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 8855301942174068244526) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1908965) (lf 122608834625584) (lf 1908965) (lf 1908965)) (node (lf 3260681) (lf 882782497342423052) (lf 3260681) (lf 3260681))) (node (node (lf 100617059360903) (lf 8855301925681393827856) (lf 100617059360903) (lf 100617059360903)) (node (lf 15906611341) (lf 8265105220901695832128) (lf 15906611341) (lf 15906611341)) (node (lf 16980484331) (lf 990899676335603775) (lf 16980484331) (lf 16980484331)) (node (lf 3522881) (lf 8117513229723985657876) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204363) (lf 3227987) (lf 7231970444888118886438) (lf 1204363)) (node (lf 1400875) (lf 9298167898639304491024) (lf 1400875) (lf 1400875)) (node (lf 1071978770998050958) (lf 9150566958536455831630) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1974385) (lf 1099000917913403462) (lf 1974385) (lf 1974385))) (node (node (lf 11745239183) (lf 3408255) (lf 134148203675696) (lf 11745239183)) (node (lf 12550856883) (lf 1117012562409111576) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 129757338238984) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 76971182751752) (lf 16712130775) (lf 16712130775))) (node (node (lf 48929945346069) (lf 1135014320159031342) (lf 1044942872669356088) (lf 48929945346069)) (node (lf 8389140541) (lf 8855256902879259574312) (lf 8389140541) (lf 8389140541)) (node (lf 778327) (lf 860285396503117862) (lf 778327) (lf 778327)) (node (lf 1139548161054703836) (lf 972886377069330440) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1269903) (lf 7084252365015470014480) (lf 945864778902536262) (lf 1269903)) (node (lf 5973352519) (lf 7084387493895012302902) (lf 5973352519) (lf 5973352519)) (node (lf 16577781959) (lf 1004411580500721714) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 8560181039900245147660) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3293533) (lf 1098971775351783466) (lf 1006706695)) (node (lf 7315218445) (lf 819747494782369816) (lf 7315218445) (lf 7315218445)) (node (lf 50033618214931) (lf 9298239994716249522262) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175169768) (lf 127556167467088) (lf 16175169768) (lf 16175169768))) (node (node (lf 82209907429036952849072136) (lf 927848735286345744) (lf 1062957271447273520) (lf 82209907429036952849072136)) (node (lf 2007229) (lf 7600842270470639566876) (lf 2007229) (lf 2007229)) (node (lf 8120967257) (lf 909804096918732812) (lf 8120967257) (lf 8120967257)) (node (lf 113643749955258445950943320) (lf 1044926379994693640) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 10537361555) (lf 1116999922454822970) (lf 990910671452045368) (lf 10537361555)) (node (lf 516155) (lf 8855401018067335692328) (lf 516155) (lf 516155)) (node (lf 1013431976714764448) (lf 122606955462698) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2056431) (lf 666609713886167052) (lf 2056431) (lf 2056431))) (node (node (lf 6509830169) (lf 6715398548333900709904) (lf 1062968266563715152) (lf 6509830169)) (node (lf 12101532535098593296452) (lf 8265123229802647207990) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 136904835899561) (lf 120952655151160) (lf 136904835899561) (lf 136904835899561)) (node (lf 3457325) (lf 8117333085738890510356) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79790579942186610048679940) (lf 3260777) (lf 8560136020396645777450) (lf 79790579942186610048679940)) (node (lf 96218744414351) (lf 1135002771930857496) (lf 96218744414351) (lf 96218744414351)) (node (lf 16443449555) (lf 91265840758792) (lf 16443449555) (lf 16443449555)) (node (lf 9224480056519836713138) (lf 1004423677678944344) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013707411) (lf 123158389325848) (lf 120952453726256) (lf 12013707411)) (node (lf 35737953558553) (lf 7600923335263932383260) (lf 35737953558553) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 860278798225293332) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615707) (lf 111055640854536) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663781805736280084) (lf 1008919579315667022) (lf 8560181066288524214332) (lf 85837127663781805736280084)) (node (lf 106115624304800) (lf 9150404811357684154414) (lf 106115624304800) (lf 106115624304800)) (node (lf 1925315) (lf 1062954526829281322) (lf 1925315) (lf 1925315)) (node (lf 8657969249) (lf 846753699786522636) (lf 8657969249) (lf 8657969249))) (node (node (lf 15302197380) (lf 9150404794865009737744) (lf 15302197380) (lf 15302197380)) (node (lf 129207314800843) (lf 9150566947541339553850) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 1062954528037240892) (lf 16040943819) (lf 16040943819)) (node (lf 3359035) (lf 7305757411287486660628) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1140957195) (lf 3309941) (lf 97861903990832) (lf 1140957195)) (node (lf 62125695688721) (lf 1080969471201902616) (lf 62125695688721) (lf 62125695688721)) (node (lf 1098999269854691524) (lf 108864469516296) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 139104933028069) (lf 1062977062656868447) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537312389) (lf 878301994170105896) (lf 1062977062656868400) (lf 10537312389)) (node (lf 103916399583387) (lf 9150593952646429409308) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 122605479264276) (lf 14832853149) (lf 14832853149)) (node (lf 68727732019293) (lf 882808885621522440) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270363) (lf 1135043458626453624) (lf 8707908141265799938108) (lf 270363)) (node (lf 5839118407) (lf 8855364992568851546158) (lf 5839118407) (lf 5839118407)) (node (lf 16443547845) (lf 14965932080) (lf 16443547845) (lf 16443547845)) (node (lf 3408145) (lf 990868890009927692) (lf 3408145) (lf 3408145))) (node (node (lf 1035923583082487942) (lf 8043708236831480463376) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 129757137682572) (lf 8265123235300205346880) (lf 129757137682572) (lf 129757137682572)) (node (lf 1135039063399416036) (lf 1044957722250641476) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293509) (lf 7231889380094826070054) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1409359877) (lf 3359063) (lf 8707709970787567370278) (lf 1409359877)) (node (lf 129205167055019) (lf 783712100156669976) (lf 129205167055019) (lf 129205167055019)) (node (lf 7583965263) (lf 9298167932724164952142) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 972888576562495562) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11745222791) (lf 3539327) (lf 103359462211632) (lf 11745222791)) (node (lf 16308986035) (lf 1135030259721961496) (lf 16308986035) (lf 16308986035)) (node (lf 9076798002144061571270) (lf 1004384090159480844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1044912086343319560) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846089) (lf 963877534855512118) (lf 945864778902454328) (lf 48932092846089)) (node (lf 106115557187741) (lf 9150422822457658785832) (lf 106115557187741) (lf 106115557187741)) (node (lf 1827031) (lf 860290894061338662) (lf 1827031) (lf 1827031)) (node (lf 1139544861982818492) (lf 111056043720712) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1564823) (lf 8855139796094808195088) (lf 1062958370958999622) (lf 1564823)) (node (lf 5973270537) (lf 9297996782744185028662) (lf 5973270537) (lf 5973270537)) (node (lf 1908841) (lf 1099000916571226162) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1044912086343876620) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 846770192461004842) (lf 4765048839)) (node (lf 7315365901) (lf 981877083783626776) (lf 7315365901) (lf 7315365901)) (node (lf 12470512453668770955282) (lf 9298239996915272777818) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7986896979) (lf 134155384815696) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731948684) (lf 1080971122617221136) (lf 972886377069330480) (lf 9731948684)) (node (lf 1499191) (lf 9297942725255005323292) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1004418175020449804) (lf 15101272279) (lf 15101272279)) (node (lf 113643749955257345633878072) (lf 846770192460890120) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 1044956066809086008) (lf 12550627475)) (node (lf 1564859) (lf 9150566937645734903848) (lf 1564859) (lf 1564859)) (node (lf 942181) (lf 1004410480452206634) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 7969660049559096819724) (lf 2023647) (lf 2023647))) (node (node (lf 10805813393) (lf 7895990169053459496976) (lf 1099005860212703312) (lf 10805813393)) (node (lf 1663051) (lf 9150593966940080570422) (lf 1663051) (lf 1663051)) (node (lf 1080992019110461608) (lf 129757338239032) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3522863) (lf 891794094777827348) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2885804043) (lf 3309933) (lf 8707746001783609655338) (lf 2885804043)) (node (lf 1071961176664260774) (lf 981884780365135896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832787605) (lf 122606955347976) (lf 14832787605) (lf 14832787605)) (node (lf 13724936103172250681444) (lf 1062968266563772504) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 14161436819) (lf 878297595318222876) (lf 972892974139195440) (lf 14161436819)) (node (lf 66524279136281) (lf 8855301932278463594524) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057755) (lf 105013292957716) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980599019) (lf 120952453464072) (lf 16980599019) (lf 16980599019))) (node (node (lf 103914654638221) (lf 1008923977362178134) (lf 8117477222917199183932) (lf 103914654638221)) (node (lf 581699) (lf 8264979110216524578862) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 12818251824) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 76971183046668) (lf 3195139) (lf 3195139))) (node (node (lf 56628540137479) (lf 8264979093723850162192) (lf 56628540137479) (lf 56628540137479)) (node (lf 15906463941) (lf 9298276008120105762874) (lf 15906463941) (lf 15906463941)) (node (lf 15772246187) (lf 891820491177246788) (lf 15772246187) (lf 15772246187)) (node (lf 3506491) (lf 7969840197942238478356) (lf 3506491) (lf 3506491)))) (node (node (node (lf 9731940491) (lf 3449251) (lf 1062947375842476080) (lf 9731940491)) (node (lf 4362477585) (lf 981897974504865816) (lf 4362477585) (lf 4362477585)) (node (lf 1098999269451923604) (lf 12818448392) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16712114405) (lf 1099008059235991647) (lf 16712114405) (lf 16712114405))) (node (node (lf 1237015) (lf 1008913530189774888) (lf 8707908135768241799218) (lf 1237015)) (node (lf 9224227824150620029098) (lf 9298275991627431346204) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 972858889748545556) (lf 16980386013) (lf 16980386013)) (node (lf 68727329235005) (lf 972880879511109640) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 778267) (lf 819734300642705424) (lf 7748524331441874059332) (lf 778267)) (node (lf 127008023109831) (lf 8265105211006091182126) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449944167) (lf 118753631862832) (lf 7449944167) (lf 7449944167)) (node (lf 3522833) (lf 7231970430594467725324) (lf 3522833) (lf 3522833))) (node (node (lf 31339370061863) (lf 9298086833846011674640) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535523139655) (lf 8855446067257749012544) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960495) (lf 1098986074036666436) (lf 7449960495) (lf 7449960495)) (node (lf 3457353) (lf 891803990382477350) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p34019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9e42985448f4b21442a241898f4a06223d1c7a303111e863d381888f3f1e840c447698f3e0622003c769000d1d9e3b380068ec71d8c003475f8ebe001a3aec75d000d0bbe19b82ee85e30cdc17842f3866e0bca267c515099d123e28b848e8923145c24844078a32101a205c51908150f161b083c487930d841e443c386c20f0a21fc363087d14b6289852c8a53144c294452b8a2614aa958c1bd25614a9e10992a6a53b0cfc94e51fd8a3a47f2944c33f251149f6042927ca4b706ec92d52378eb648da928c65524a148761ae921c8a73070c29c523d8a3a48f2901c3432405097e1a1825e84cb0d0c132441b8a42106a269c51d09a50f6e1b483da882b148420a44138a42104a20cc52108310b361a082cc85a30d0416842d386820b4a182c33f06090bfe19f82fe85fb0cfc17e445186d611421c5c3670715129e28f84a6894b147c25244a38a3e128a165c34105950b3e1a082cea3bb0cfc8ee438d86ce0e321c4c36707110e161b38384870f0d9c1c3449f8a3e127a250c51f09410d5619e8354a597181c8ef44db8a3a136a26bc51d09ad135628e84d489b3147426c45378a3614da29ac51b0a6914ee28d853aa5770d9c95d52c98aea4922930c1c124c1485e28f9216a43f0d0490f52c781960a4c92b80eea58b21c433252c3907e1e3e43f878e904b211441247cf90fe1f3a960c6650fee21da95fc78910ed4af62cc85910d914aee024859b07194ae637186dd05554ade04f809b00394ad6007854d03ad4ace2a9801503ed4ac6289875b0a594abe7e490a502963d92956c27b04fa27ba955c27d04ce09ec6028b7113e24aa61a1809724054a9e2c8924f001207e2952c1af06164a8e0958156a54315a42e0479d8fe21e72949c1bd25254a7e13f828113614a7637182fe8a63144c298529b8b221702588c6050c06156a51bc83f10fb21fc43e42dd85ba2c4451c82d9146d2c4617282df16210b7617382dd05c6296a94cc5910b7949a62bd9268a51f1cd438b4b1996324a3a94bc36b06ca11f2945d28b15c20c24569529594f20c2453552938a261d6c296923b23ad4a461b485df0ab50c0619f830096334a4417082d716314a4659482db17554a3e5328a4505aa29e2946c5990b2a1d1a149c1d105254a2e187831517994a2637183008ee320e43b8528791f62344170893ea50b490c92a855b0b9e1c62941c3670b1e0e22940c59103e949f60df83270a1e49f2181c33f060549fe19f86e3060549f609d8170a3b7177c038822884c70d0c1314f47867a476a7a1cf431ea23d1c1188f8a9ea347341168f509e873d0c7ab82351ed1475611c91d4a4f7097c93cc6110c1a156a93bca3100f6262a93ad275023e046c79c52759eea046479f4a0f941e26842718a1ca4e749cc76780a91ea949ce05580ad1d1949c67dc8ecf0236423a937cebd1f62046c822526d8e6a1b32935c02506df15941b747f790721fda3c4c8390f1148b61ae814d243a48b43fc878b8fc61e2a934c03303ad499e2a785510ddd47862cd91e0a4cb07241ab52638bfa0cec13b808d04a94986196835686a31d3419a81bd062e0d4292fc5fd0bce189a92ec74f069d496e2898757085e14ba92cc1c506ad495e0628780a4ab490c3a347c3838e4902062c8850f8502fe062818f017d14f628d81c90a79494e04c80bca4a3037c22842c386720b0a927c56f03ad48de19a9236a49b0d9c02180a3071940f60e781d120790a9e00e91e7054e0b3a925c56f249300ac0eb52478a3e47a400e8137034d1ee644a87b8a48b20f43cbc88d0f2d215642a8808a4871b7c36e855aa483025c0614359867a0d6291fc12d09a1105e29080a3082d48f6372844709ad48ee3f68843908a210a91cc1c5018548de0de8352a46b0cfc37592338c061d1a29cc51b0a0214e2918c6790e3548be0e4835882eb025c0e280ba82e705cc0c58174a45b032c077476d910e1db289cc6090c65444e889856f227148ae2f485430ccd48a640f88950f19489e37d8666a44b0d741b751138af6444a911c2f7034d216e43c885aa4431bf43335113a2260e9489647658eca21d4333521f8d46044c167521d8ace009c1b7521b8c5a1d1a90cc0cd01dd485e3518113094548560d881890a5a1e7c44a883aa4270d8c31d80cd087d1e1e4308786a4231b043a3520f824a483635e920b8f26211444052098c0e18ca903c18f031a098c39e82d0a40b17542ad80190451480e3048262a4030ce4082868f058a1af48ffc7cd112a21ea8fec6e109ad47ee0348088a3f3146c29e40d58d861d1a069c0d501a6069a8fbc7c3110a21c220bc613082d09861a18260a3eb1484309841aa3e7148420b4855912a218a401c885100520663b288188ec31d8442a47c78eca1f1a8f8c80510f2205a42cc803110a21628f7c2b11f851eae44387aa84bb0d0c12e47a9910a1ea28f6c0b923d721043bdc86b0ef547a608681110039479e087810b00390d5e19e8356a3cb023413980b6a3c718cc2b48634a3c301240fc51df8a3a0f3420b51dd863e476e0e08356830b06140be86d905e61c248ecc7d7112a22228ebc33506a1475611e822f20b1474e30f861d228947468e8894d116a09dc48451d1a3a2244c13988bea1ff474c83f861f21fd474e30e861920f9474613a828b1155473e0208045034d473611f823b046a3d0a8e5c1bd069d) (ReplayFast.packedGroup 6 0x4f3e04280bea79b310c9e5c41d18414f269e48c431432109461053c9a79210bc2138c1ca793285421189fca78f184c0518418a73f04249cf53c585e64f148eb530584320c2436d8135260a0bcc9e2c7d90fcd4f0e03493c18baa089a9b7c32726dd1ece0de93048e4b086418482410f661edc3dc87eb04aa1c948eb53bf885610744fe52cf8a1e1c722e2c12b0db6138417992cf02b1170e2e185470b894ef69ae93bba3d602d23d1c7a301694ee622084a283c700e40f153a18c264e829dbc19d05a54ed60288124a767177411453b18dae1c229d7c1250f261f429d6c4092757203442053a990ea1eea9d3c52d259a1c1a0c2c21903094c8e3a69322a74b4adc13143d587aa110439a84d6a7470dac1b484d4a743028c131539f8d220b0a1eac44109aa128c1ea91e8a73b105c8ed92dca6e317ec3ba877d101221b49b8539b8e9606b42f3807b24bd4e669a5880aa72f1e8440852e1a5c202da9cac4d92727065c8f94bd78db21b5c5eb479d8f3a0562967c79b0fbd47962f38283085e1d3492d92cf10821cb48f25391805202229c7c12d099d4e360cb84d8a717079412f825d0e7a067416853898b3601241c5538788820e2a96ec0a325b94e160ec859f04294e0e1f18632a703070c29d536b867e4daa057c77b015d4dfe966852ca6fb065c061537b8bbe47ca9bcc59707154c563709314a5f306f497c5377a3ae05643cd87ec8207023c05a41018206040414987c70ec54d5e0959356827304dc09c801ca6eb076410a535786264d5a9b9c10502494dc6205839d0c511e8e3bd87a2a6df04ec93f53678bfa023441d88410f721dec434926326ce02d29b6c69b0e8d4dae37383010c9f193c3a353698c0209529b3c2370c4d4d963f69363908614c29b0c3190e9e475a9afc8430a554d76272874d0a5d4d6e39b8302a6b304ac9abc6d905e54d562ea8224a6a7475c38488750fcd4d463f184cea69f1ffc420534d83ca0b440ce9202a6972084248462b811605f43155349827a4c52976d2ed0c4d4b0e29892c3024903e604380f902d94b3e3ab92cf24b54d0603d9340a6531d6499453478a064bba9a2c25d04c61834114534380a212e405c91eb0a614d06141808d043202d4931933f8f721dd299ec34f25d6049299dd1e705a14ce6048840aa66f1bb426d533589564cce1bb869126630424248532f811e102c1d08628a65b09cc046930ba3ae4c2c05a42a98dce0aa2995c09501850aa609f82a906094ca6987886f0c4d1e763ce8890a5af056496b80b4a64f0a8c1655325844e0c12991d2cf0a5d4c860e185070a754c7e281853aa55b070c956531d8b1e104a98dc13d09b14c660cb80bc89a304b427186d709a14c5e3f1888ea62b0f3426c52e7879a105a44ac6d9112a17f410c88630f721f5c9738254830b1b64384818511121ee412a5313879a4c460a386ed09b118ae179821704c1189631587250c494c3e0d7930d8eb2475a985c77d0fd94c2604b8260a60f475c12287b70fd54c163ad91d6a60717d43418716a60349140ac52ff8be6482297ec12d02b14bee04b92dea5f31d6c8eb923b0a5d4bde2b585c0a5eb21a431452f382560562978c5fb06ee102a437c7ef10dd4bbe0e3853aa5db4b8c29852eb8f261fb2974c37707754b9e0be82f2a5cb14bc971c84310d9497692e80b6a5c320243ba52df8c12098296ec61304c14b6e2b6858f0b814b6605b925d0c514b5e3bd8798a5ab20643fa52c5902a4b12969c6d7099d4b4629692cf8e124b3643a883ca45f0cf491752ad8a0a14ea955c84f10751e960e083588ecf1d9c3d245bd8ad216f28f6c42f23da496a93dc18910a5497e05a862724bb1dfc437523f8c0e1062919c8610a8948b604780b6a44f139429652159d123b8c11b8eb8a40f041c44f5201a3f6022404d825ca3cb21a431351cb8c12097a7a8c2f30fc31f844234b1990ea1c2a153c341054d227e2899214913b0d0c93d489b84f24aaa44cc2391ea122563a5925e911b0b7c900488b8ac6489a443c2792559221636f923290ff0b7458c4879866a49721b7c35d06dd21ae013922c908b145491f48398322481a148c1d105210d4e19a835284ab0cec12a43cb86c20f2a416c1b923c914be289852e858b0ce416241e3839a078a0f0c1cd03c10f1e1b083c684a70cec129429583a20a523f8c33523950d3e19a834e869b0cd41a6443d86c610f221cc363087110ee1b1843a89a3145426844098a3210223d0c7f10f411fbe3f887ee8fc31fc43f047d38fe21f4a3dfc7f10f7d1e563f887948eff1fc43bf4189908a06223cdc8450f35203e422880e8fc72114416477d908a1df23c9c8450f25001e3f180068f971f8c3e5476790721d9a41bc839106d206e41c881a90d321ac434480d90d620323ffc86b0ffd1ef643587bc8f6f21ac3db482190fe20823fec87f0ff921d6446888a9057223441547d9911a1f623dac88d0f69213e44a884e8ed322543b44829912a20a240fc895103d202644a88088faf22543eb47cd912a1f32430c86110e920d64308834906721e4419480590f220123e0c8790f811dce43c87729027221c40947d5910e1f52424c88510911d76442875c902b221440a473391361cca44bc89f0e65224e44b873290a72274399485191321cca427c8930e6515164278544909b21342a2484b90961512424c8490a89)) (q (ReplayFast.packedGroup 6 0x52c90c4dd78dc2134a3d5c05d0b920f1a3afc7ab0ebd3736a3385449b0f20746acc78b01d9355e34287188f831a8c9fd47ad8f821eb26a9c4bd15ed351e3d386b89a8b0cfc19e944e9a834d843b487e499d306bc9bb4cdb81a2191421f4cd1a8b2214a666cd171a791e9e3f7888280bf0a543e587a6807b073402f803d000d32ee265843e993b032c01380ed24ae0a4a2a0c5410525316e3ae87808fef33341568c5b0562351468987f71962371468b8ddf1a791fde3fb8c9d19d2345c66d822d19bd1fde65d8cd10fee32b2668cd1719a234e411d8d3099a31fdc1188d628fef35043fb8876997732ec6e68d171af208b46a34ccd855a0acc6688ddb1a2e354a62dc2b31ab2361c62d8ccd055a375c68b8d57045a362262dcd4518b537fe3648c6d8d5e4a2a62dd44d1a260ac41568c6d19b6351c69a8027019a37fc076811918b537fe3c38df38fea4872636cc6d1b4208b46af4c6d9be633a46e680270c7603346b18ce9189e0d041a1824918da04646959449148d37ce1ae822d19be35e4013863b019a337c62781cd06820d0c6308039023203b4695878128921d7410d8a469bbf08b46b34d459a8a159c2b18d879bf20ab4a268d671b8a35b61168d3c9a8b35142b282b31ab339f4156944d1bb6354e6c5822d1ab135161598dfe8fef1fdc90e4d438072046402b4d418c764882663c2d905ca291a651c6af0cc9325631c866498f7017426583c898ef115c3664c5584d24c12627d47118aa51bc6278c7718f632546ef8df2992b51c43a281a303220fb43178e3b018639d464a861f015a328a63dcd6707da362263bd47118aa515463b8c7b1b0d31de627946f034606440618cc728e237cc63b83e11c49331e3a294710bc618c430d8ca306860cf465ac26b04fe2dba651c343067a323e4f78269138931de3a28c5528aa068c1df841b28e2178c3188e0d191e38dc30e83ff015a27ea627d47118ee313c6c38e75047a331a627cc4f18aa515470983a11929313e62a9455189e08dc11e94511a6131ee6b683a118c131dea378c7728e23154a2a874503460644a268d31017634f46a98c5b1a82328c05383df0832351431a94571a8531dea37947118ee361c1178cc698ef31540d18191017651c4a2a874518f60f7c31a8c4f18ee0e841d98e04989f313c1d08cb498f7377c62a4c7783461d1420c8c7718c231fc63d861f01560ffc4fd546fa8de3152a39c2770516292aa38cc5506820d0c1099280a8df5154a378c5528aa0e541d38e04a8df31dc1c78c7ea8db1b142dd4ddfa8aa377c1d08c70a8a30cfc1a0834310470894a2882228f3f1f3c3cf480d901a208aa35c10727de51a69058122a8cf2184332546588de1b32a31c5df00e208aaa30c82510a5517e2e683c6a6c74d8c3e8545d896a12ec501545b940e262c2578a14a8b31464048818892ff25fc16c8982a8af0ffc30f89faa8ab0d041a194538b3601240fd54518a9e00440fd544f8e2a05a41984d2d8e260cc268fcb4f05be292a68dc3ed02d9344e19f83411a23037c32a82aa99af2eb416f8a7a9943301416f8ba898ab328468b8d111a2631546968cd7056a08b468f4c5598aa344c68d81a303220d0c1a38d1f056a335c08c826904fe030c4be4d2b867e0d0c19e8d2a9a5b328468b8d111a360cfc1a1833d18aa0464695ca690432292a68bc33f06865112650cd17289e0ad466b8ca11a36068c0c8833d18aa02ec6898119014e260a68bcca1289e0ad466b8023056e34b41568d171a36512c2b18d2b289a34441178d12a89f328468f823f046634ac688944d867e0d0c9aa544b8c7a032ca2482930f9203143c4887101da0b94332544985b20b5ca23c0ed257e1992a22c0690445510e2c7838aa8831914068843ca83312d4a0c543f866e1b64427543d8f9a1f92227c5510712113c253543b8b7218c2327c6530c9d50e636c87088d0719c43419278a86f063c8f954358eba1e0407654338e7a18c29d6c1bb011e4eb42985431810a06fc0b8542f828e1bb426b542d8cf21b2a9d3c74d274d50ae0498095003950a609586d905e1509e0e4853aa84b1a8416954238e9a137c2975421838614daa0fc75b2839040e0dd8425020550760dd842b0a614d6618d821926b1506e2728158a833041c346848e8e6718844348732a82f1f8429647d38fa6211aa0ad1e7003a0a641675413863a4d12a08c29d0601503e22b84a6a79710a49e5540d88521074574540b885230faa04c1b1025a1384980d3010a59501e2f391bc8b8b06c42e253e785be4f9a7a8c6d902563d42a02c2df020a1a3c16251c9a80a451435891c8a80b1ab435a9146a80730c454e84b1151530c625984bd18614e3e36b938ea80312e425b8a30a7ff476c26d806f028208a42ab801ca7e712e49f953fd8bce1c2a9fdc113094d4b0e0db92c2a7f3137c51953f78dae4c8a9fac1b702494fce25b93f189562a3a9f7c68d0d714f9e08293e6a7db04dc0b540dd81ba036c0d353eb963a2d249ac8aaca7d3110424f53e78ea606dc25d92c297ab1b6436b8bd4a7cb0cac92c53e3838a0d629f0cee3072a43129efc32b06a94f762da8636a7b704ec18153d9a7b210842168c20a7b3286420f89fca7af04f41e984d8a3c71b9c37591e30ab54dce0289372a7ab2a9426f8a96a7a71d5c2f386d709be1c229bdc2270c164dea9e8c41f1839) (ReplayFast.packedGroup 6 0x349232fc4691a990dbe29284350aba1ccc1b782371aa234fc1ae8e611a9a11646a4926b0fea21846ad863b0cbd356e3998d5a9cc30ea469f4d5b8576356a32fc6fb0cbd0dbe292836f0e6610d473086ad046e3532730ce610576399a730c43505760ea47014525886a1cfc23a847308da1b1c7308e67199639cc21a87430a3618bc71f86190a4a310a730c47508da01d421a8ccb0e7e11d423686c70e7211cc38b84350e8618c40d2851b0326148406093c91c6a35dc37d861b1891385621a8e1501b1396e31d86649c2b342c6268e15073a0e4c730846d1bf9376661f8d6589c23112699cded075e379a06cc0d9086e10d472d8d3308d239841d484731bf934ee15a8dd89a6739ac32c80d9086e117c39c819b0e7e00bc15a857503ae0ac418086571cf634ec11c82331a6534ee6b2822f1a7539ee3a181a50baa089490281e904c539e606882949cd7036421b8e5b1cf239aa6eec2b51bb939e673c83e90576380a73ccdf7086939ae15d8e809cb710dc11e823f056a359271cc5d5045137de1d683a51901336e0de875b06a648ec95840d981b210da64accef075a314a60bc51f0a42160c2c08cd9257633c221bc43519ee0ecc62940d999b637dc06c84371c7211b423184350e7e1b1c60b8463192a132c1da8c82982f146c28e85211c8a132c61d8c17083a38ca71cc0d908da513a6e6c3991c65332e72d8e670d6a370a21bc435086e11b47104437876a31f21bec43706fa1d7206cccdb28e203621b7c51b0a3e0dba3b1cd212576378a1e0c361199603443b140d99bee336c21a873f0d8e03646f28e031bda1ab471c8d21078237b464ac51b0a3e14746158c3b095e2a5a1e0c583039a1ab42af8361099637a464a83c10c72373271ccded0a3e148495d839d1bc5036666d84351c72036472dc6af0d5a36d2692c51f0a42349495d8e089c7338e421a4d2f8a3e148469792bb1c2d036606c8e398752399a1e0c51b0a3e14841e08c1d182212bc9854c958a3e14749fc40d9804a158491287f510c211dc2b0851f0a3a036464a84509bef38e46fb4e578a36392e28f84c69c7310d42368e57076a3232713c5d50bed37de03a83f299b70aec15b8ceb04723382665c4cb19b510d666584351cb6341e28d851f0d02131a35bc6b710fa2142649c14f01dd10d6a378ccb086a11ac23a8e5b1a0e046c6494a278c76289c90c4ccb9cf61d0c39c851b0a3a51746fb8ccb28ea396c1f58e6b08aa392c71c83e107da389c73c87170c5e132c37d940ba81630f2a3acccb28ba37dc73d87390a36147ca3b83ed07d651d2a3bc4b3086951d67358e391cf21c5c29286fb18652b9628e852107fe132c5724ccba8ba37dca3a873f1cb61b1c6498ccb086a069428d851f032638e405e80a91c4951d664994751cd6332c0d2851b0326066c290846d1a0e05b40a68e39017a02a44cc841d13391d8e40c8762a8eb10d423284731cb6046c683545da8ba396ca38c51b0a3e1cfca2a52c1946e1af2708d2c124490dbe35384c68003172440b8819100a1fd41e4800106dd367601c875c9ab31d943fa4d29819603b2545c2b50e391cce28e8521091b01c42ef83da886b1ccc21a8e5b08d2119422984671a0e37dc7258e7b019a122e0138d592439100e246848b080a100c93d4a678022022221ac4a90e662a2c28f852128de0d94239847108b60fac1f483dd1a0e39ec5338e4b199639e4713843506c610dc242802300ba17242b18e1125760e141c38d290afa00d40e68766886b147c28e84350c7a392c9288d9ca8df37dca2ec3ab19254c2e28d8521150212b45424a678a3614745498a8b0e7e396c3638a669b77147c28e9376989b147c28e8521070a0e1c2a7801107b5299e2568a9694bf03b4513d2bf0ccd1cce73587390e7e14746dd8a670d924c2c38b871b065e0caca378733152e138451847339cd636ec39f8a670d924c2c39c87170e360cbc195946f064a39ec62681a10a3a1d4c355873311aa29cc16c82e314be517451f47338bc6144429084e1144e288c36d85f30e6628baa37c7390342146c39f88d7153a29d416c82e314c22904a2ed3030bde516e16782d10536515e0f6855a8e6717ec2118732a61739ac28d873f14ce1b2473d8dbb0a3e516c985945715394c2e28d851d1cea064c0cd852109be4f54543875301f605b40b78075010a0c1c194898d14f610940dd808f04fe4c2aa2dc51b0a3a1cfc53386c91cf636ec28f8a9728af1ac4a2b4a679cd6146c28e8a670d0e39d673a945b1526139454c545b89c2138c54f4a679b7639ac0c9819b14ce03ec0b74a6783421cfc28e832f055e0ca41678a6714be29cc16c8681152d299e28d851d14ce29d453082d90d022a72533c4df14f6299c16c868127a9515e2638e5aa8ab1b242634d599ab21fe29b4c09126d14bd697a87ea95171d0c31a85210a3e29f428d8a8b151a108c71c544f8a36147ca2784b1096e12f4545544f9cb6512664483b31c654fe606c845090af218442b537786d649429a9c3ad18a11c2e3a6870aa6331a34083875505ca0d4c3f4878f104221f4092849107421af2982c319062629a292bc74f0dae4d4a910c6430db20a5273ec325251139d651593f9145938ee065863d01da495c14a4e3783164c62712d45d28b5384e01f81e09c1b150c21f46418c8219141784e0599b6377e40d87c89bb7))) (q (q (ReplayFast.packedGroup 6 0x35963518d649a470c54691523f862650a2902c4fb27ad47b60d79360a34706c49ae519d89f24c528c5c4fb269146161ae926aa303071429d47f18eb61fc206cc0e301b13e6e04c923e9e5b4d141114f1987a2027420a4f158b1616343a34e7b89ee39ea787c68f05853c362b782149d0301a403282609cf71104739c13d09ad27de4fb842b084230524fbca0b083a27da737c73d0e6e195c5884e6b8aa615342dd4e619cc20ecc1cc8f149cc3468c1cd8f2c9bff1b946ff4e2b808e0e1a70ace15074e0e6c8c04e159e2e0e3c7864e0d832a06340b64dff827a113427d84d6889f004c086844e9be337c46ff8421085a306a6ffcdf113f2107c5094df78b9e15a42ad4df1885610a420e89fa9bbb164c1c44dd98086069a6eac1eb05a1372e6e58dd5015202b47b14dd59d3602ac76e4dcba1aa3c8c0538f9a9b7306fc04a81a69b0b37546c28dcb074236e26c2cdd51b0a3c2c1cc8f0e9bab37646e58dd51b7137666c28f089bab372c1d9917c9b7336e48c54dcb874e372a6e6c58303c1372e1d68395233936e61d9839b230936166c28f2707263c4a6c2c3a5071e3c626b7c5210132069a6b2d3fb0226115c2524d6189c214b2469c8d30ab533162568cc49ab720cc40b4d51837a06d454e4d4d8bf6023c3f687eb0efa203c434932f016d3526305855a9a7713b41e68d2f8a76062c0c784d90e6e47ca693c277011a10bc9dd925a9a4b179c3a586269a470a049874d1d811e109c2fd840a9a3301a41144d158e6e1c5a681c1c7018133ae18081950595339634086ce99c704b466c4ce18362055a66cc1b102b1335616c82d7153933163a993ee9977211c3f79236995f18f414947878ec20e743c38dcd0ec132a60668cba987f205421e48578c96114203ec14d00f91e1e42b846b187d1dbe3b7878701d932563a9940898f7132c7068c7a987f1d841cc8de690af0e4c3b04763859e0d5c43f47618ec2157c6978561195e1d8a3b0c84b0b3e16ac42b81190ec1215e6548365198a34bc64a859f0b56215c425801f01da1e2443b8c3e998b32a4657c84b0b3e16ac071851f0a4211ac2388d250236331495d8e0b0a36064c0cd851d195d3316425859f0b5632a42358d250236038c0c984710a36066c28e8d27195f0adc343816f1ce932a642583ad0ec52a2e28f85211ade4aec68a47638a3e14843b14857819a032c6548a8b0caa215a654c51f0a3a031c06684511515329e0b29390992b147c28e863b0c7a2a2c9288856987f328c3b04c179682107459748578a3e148442b4afd829e1bfc51345818b3e16042d548579b2e4aec68c458190ae16042c18d250ec2047439f859f0d9a1ad428d8a9d0a3e4fc2545c51f0a42348c95d8e0690af146c28f873f0b3e341ca2a484b8a3e148463c92bb18b11d8628f85211b524aec68e465f80d2089a2d5c0d9086d073e33288570b55036606c81cf07de10d40e780d91bee1d0c31783eb086a146c39f85211bfa369c6f3861905761b2470186af2799172e0d28193018503660e780d9193e10d4239935319650dbe0dd91ec839f1ce40e7836f15160dbc0e785cb0576197c7408e730e02377232fc65f0df61bfc69d465f9cde1bf415a8dd48b970dbc0e787430c6210d428d873f0a3a0aec36487610b9636346b086af188e310427080fb15fd172e0c983590b96186c7408dbf0d5e0a0460445cb8ec2064c1ac8743034a146c28e8c3f1892301c32f8ccb04d211642368b930b961ccc13047619cde36147398db90c361abc624465f9aca2bf22e5c19307f214940b280850c360d5c50d827f180d149671584cb1c9d0dbe68181cf1a160dbc68786fb0e721c5c06c8c9f0a4a172c270865f010a342c21a874303263384318861b143609fc1ac8c068cbf342c21a874319c218c430d8afc8b97342c21a87430a3a3384318861b187d149668584350e86146c67086310c3631121e3cdd915f90dbe0e78d0b056e33ac11d8ce0839f073c67b82bb1c6a0ad421a87390326066c39f871b0562372c71f8daf06020d5c36486ff0d5e2f7c1848c08839f03641b78c9f07ce4b2467a81fd0a4a33742e583c700c6073a1e3cd0f086a1ce40c9819b0e7e0ab40b78ceb060633941ab8dfe839f10d4687855f19ba17340e78361182e068428d851f0e7e1484671863d109a212c4028761078e0ffc67892bb19b20b4c67286c90d5e0b042d58429177d172e06c8c9f07ce33d42928cdd0b9a073c1b08435182e1ce40c9819b05660adc671830502de33ac672835705da197c67d83ed0b961584677465f88ae1a0468086b52515172e068864500bd149601585750b96175403482290e860c9429245cb80d24f040c9819b02de49048fd436f8aea1d0c39c82b506de175415d871b0a4b18d42fb436f8b96149432f82b503361ce418184350e7e0aec15886c90e360fb46538caf19aa32a41b78caa8cbf0fb466245cb874a10d2292c2b503361ce418184350e7e34fc6f88dc705760ac470186c90e3636546d3836f8dfe0bb43578bde81b310d406c873306de0f7c64a85251bee34fa292c3df086a37dc15a82331b8d0dbe70a836f01b21ccc11b8cdc86df385406c87330a4a197c21a8e1501b214941b783a908be172c6a484691c89352631d82bb08d2399a2e5c7330b96197e11b8d3e8b971ccc32f835d0aba073c2e5846924d61fcc42485830b02) (ReplayFast.packedGroup 6 0x9b414094dd29c62db216ec57505b953cea7994f584da0a0452554f394ee09a452954f1a916069aa77c41d291d53b625b945881a7034c08a54eb8742418aa74cc0128ee2e9aa73c41f17c9539604191e6a9c706dc2fc842909725162a70c41f1741537e34782df0d795376140826d0b4a2dc2a2cc75728b214c2a48c75b29212c6658c87e6a2871c0437e9142a9b71104263520b824a482c35c54d9815a04929d7c4bd275d407675080ab2039535e08982d09e973a1c7a583a11e9d3e661ca8f98a9ab1d4444654d3874e3ccaa68c42b0ea6532aa67c4b9283946a67999195072a46a28c6cdf1231a3ca28decdf1233f3ca48de83a1233d53368378ecb075a417a8c6d18d072a467aa65c1bb096e14c4a64d1eb0161384e2c48e12a98f06348fc54c5851e0d3c1838300a98706bc18c8878905720ac3f354c186ee16948d4479d825a1e749d854bf89fa4bbaa5ec6d710a114e625f8538a65f13948d192cd265d52ee21294b98db2139499154b784fa0a0c4c754b58712027c12e541ba9520124a0d54b3895e30d2a58c4c708a6129aa55c281050627c2a38c231208d1eb63aa933c85bb0b743d681d528e1526e5c8826b143151c62b7949b28e152864d98283168d526e2bd85790e7a4f8c1ac818d0d92526ca3e831d289d526ea4d94a104f6290c5a382df290e2c5aa50c9b114320b9c4c4549b850609f44d9897b05be269ca43c2ad059d51f6a3e8f7b045e41227becf7d047a451aa3ec23d04623d12a38c0bf03aa3fb23d6c2dd0f5a0754a384c9d858218f464e54718e7a151c1ac93e303824dc40c6802b0112521c1568011059e07e23d6c1d50f59323e6478281050609b44dd51d3a3a644cc30d9130a79b2ffc809cadf192a2fe2758c2e714ed080e8098ef304063ac2809c20f0402404a3d6c56f0f59444e5218b2705ae2c5a3d6c2dd0af615e415a82ad0f59226ea38827904fa30123d6c73d0d923fb4a3c80970c260c1c2a3947d018636140d4818d07120e141678011009221fc9a283250f5a451444d9113295609e4a4d8bfe913712a4249847f09ba52849e68055113616a47795145850209f42f38b2a8f5b451477a83b322650a366e687ad05194cf60da933c98634fcc6188a9aa95f2e4c1358a1aa93f286413f8c04a6e3527c141826d04fa26927f6cfed110e0a049b854ad888a0072a3cd479050209b413e8b04a9572d0425c8a42a8f351e45938269161552a602481f6a79b305c9e654a797ce10745ff520d8d1e483498a548981365222a1ec755036a50f2a52c1b50f4f0d3c3d386bca94709fc2108be6a94329dca3d8a9a976b041c0828bb4a917065ca45825ca93f527c4d882671389527e135827b161552764c4826b14a5125e02384970715526e25b8c04996b2ffc1348b8a991f32d4647547984f2099c5b753cd968251e45934feda79a221c4d84feb9fda3faaa41c4bb19293fce39b94829fdb187c30e8ff29fd73fb430d8feaa9331a3c082927aa92f06d425c841d28f152563a981b7097614c2a49c15b14cf0024533549189724b0aa47c1bd28f14ba61bb92e909221fee40f87faa87b5014a1e834e8cff1cf433f85b70d914d3e9a78530a8fb071c2a485470f8651f2a3bc75128ed52360e391f8a9170bdc0379344a90306d4a40548980d20972a43c18f02be47ec12e548586ee1242a41c5030e2d520625d9478a8ff067405d547d8186026430a518787420eb48c3547ba56248ec3f854798eb64d943f851c58d5e4712810c6db255540767d080a71e51405600b808899d7142438b42dd85ba4054118823b047a0d542a487370e7a15e42b786c922123e2482b8d1900d2089c12c901d03fe4084a3c81d528e20b6458b829719d551e60ea8b26a04308ec81052c1896e4b0429853fb8d1e1af29e6c27f04f62c9a94fc13b0601408630e9166a02b0b7480a85790ade07548a2834706aa1cdc38c8239045a3ea483793cd204207fc94f93faa8ef1a3c31086bd10fa219aa3ac09704b95166420942990d2188280ac56f22ed0b762bc82dd0af607542cf873d0d92186c1aa9015041a4ff65938b4705ca290a80ac23b22020e9488142dd8af20754a3a822d0e6e1c641aa82dd2852083480a93cd20910b762bd859f0e7a1b2439b871906aa0a0413e945927fa2ca409d8301052e0b7488c83ad1de951d62cf873d0d920d548bd910b0d5e08340ea9471968e0a04594546f84b2185280ac203041a4052a35c1bf0185316e62d80eea8bb06fc0b5545985024ff47a38b2b06222c6aa27d1db07e950a65a48317164d506e3098ddca79b15242a393cca7fb0a0414193fb06ae07144da831b131d4fee595831b15554fe61d68f92a7ef06fc05d53f1819632ba9ebcf83047a45a29e6c25903ee4eee0088226a75b01bc1134d578e6e355a9b9d373047608b48345373a2d208c4828529f810a4a7c7a38b2726e30a0c4d54d4d885a35321e0c1d107814d9e25a946a8e4b09a439251e38e6e478a9b0c41f26e14d761419366a68706cc9a142a78ab20a9a651c55f1945350e1028d42a63312c498c535389be4fda9a4c42527594cbe3a593fca65b06c4a0d531583664dca44ac31111294c2e0dc932c9bef162c6fb4d6183623582693c1bb1a4d338e2708ce29bb7008c6ed5303804a4892978c33b28b103e628580f8a4d714249815251883e4bc26eac10f1ba9)) (q (ReplayFast.packedGroup 6 0x704183831d065644b416f89ceabe30a0c13e85f90b4a538c2f3823b136a0cac8b35049abe208ec1169048abe340fc118910aabdf137491e55ed8ce650a2af5c6730e3147568ea8f42aba30b74ae6557f862a2ab2a14c7370e320fbc38d529f86464a7a997c5e70eae0c6c8d1932f10821abca1454bb865e574294fc29f253d2e9627b957e972f1cdc39e8ba5172e3d46223829f0cad2f16339865697372ec456294bb17362f14aec82311ea152e616f8a36939f273c4c989cb13b2108c2f394b8abd312ec304948f2a9e0c1c50d86732b21579e46782df123551f64a7828112e5230630482dd2bce49e4460947d2bd20a0c49282df11b157a645682df114951f600780190c1257941ac81c101120d5430682dd063a0cac114959b28f923064b982831181579e304956324f25796af2894d04fe22faaf2c281050622d2af1c27d050223e2a95c8a905062402a5bd4b72a555286a509520abc357843e0836724f157861b59278aa5f54bc13e82831369577e26291f8a67310741bb93390a61577615986c8abb7162c2df53ab86d20fc299cd3ab267157660dd84250a61575ea3d84dd2b4957562a885550c2956fe19281288f9b063429d41298c061cdc14f95be80bf1a3c082833b0e9206ac3e68769109e5014787812900bd574e082868f2a755746042850f1c6e50c2286c50d037e02142f9938507f638dc23a816cab97143cae555cf8d0e4e12ae6d249017d572e2f98d14ab9317cc1f855c782265582ae2c2cf059a043c0fb55c3aac256e60c695b8a75b0bfc9d68300ab8304ec19195a8ab7f56a417f95bd8286089aaddc671270b1cdc9c255b9833a030a107c4e5041e20fc29653858be633aa51bc1b72a7228dc9c254bd891e52f2adbc28f29894e1625d8753270956d6ab08b10ab67110c25155b1827a48f2ad7c5f30e3156b618e95a92b57062c1ab55a98c061cdc1808303053e089c00c8b10ab4f03fc25355a58be61c5aad1c4c52b1556862ab8614a59f1cdc967559f8e6e14343388716ab3b111c1e684d28ee31dc43e4559b8b9e17da406c80d24a1566609d8323052e0c02acbc50b02e5565618295938bb2197aac8c7372b1f142438d558d8b1616eaac5c6810d95562639e95889a93183c6a4558986b20634ab05587883a54e2ac2c5bb2af554f625a81b32a7955de25f9576ab070a7c1805581aaf249e2abec1132afa1f02abfc4471ce555be0f2956f05991afe35f94faa7df21f4247865927dd55f632a82d2aaf31cf49cf54c58e6e1cf422186750cad4e7e0f29578911b111c32b487b8d1e041417281b5111a4e7c0ec887b11064d143e687ef298a0b0aabdc1e5042955e614d82ccaaef110cabac4a3093e04441c4557386d60d9c24f557187de02faab7c29b052e49e400c9344aadb0dac32a855aaad701d41fa541386aa0d640c6818f2826129cab4c36b2acf110c2ad55658db204ac93d556386b220e60f28838a8270e2400881e728254e169b1938527f5558614d82cea73f0b649fd47238e7a19bc364448f8d22042439b873d10421f3c24746bf8d1a207c43d86bc891f123c9cf8433051e195a35dc6bf0e461aeaaafc6832abb142468a555b863a0d52aacd54304d62db2aabc41d16cd555627c84d899b33364295555380da089a36ac1090da95546083868d19a12c663a48317036a2c6443c554f862e523a16ec2dd2a9b17c42b7863690f30c5c1728878a6ff4dfca1c548194a209a453a52c3862e252e17294808dab0ddc348894a83bb1d34961405f8daa077402f5509a262542488e554b8d1e4b02aa4c12b2931551e0958105113d551618387e9069d4ba6083837723421abc35592e8aa8727b4aa0c269138554fe4be8269130554f60289514aa7751a435c553989761d4c2984b05960a54e413c8267137554e658289a504d226aa582c27b04fe09ac5825537852e487a0e4c1c9263d355e1958d56aa6b2c3c13589b48e1706ac3a484e509764dfc3855533aa522d02a98c27d050625eaa3bc429096e51daa95d52b155954be5a4827b143552ee4ea8bb1178a2e6ca5d8ac4841f04143c7887d041e0492a96c1b70ea612ec298883f10fa09ec4ea93e7041f083c9fd552b84f6267aa94c27b1425549e14189aea94309f4a505525a48a14b2a91c753168d33669228cd8aa432d1c13d8a18aa3f3e7c3578fa2aa3b284c1358b8aaa37267c1358abaa8ef1694a3b551984da0a0c4e3551784da0a0c4db54e38852538aa88c28304da270a9d7c4292a214e6627685349c27062c26b4949929229da4a5d3990815252613f898886f31cf436440cf897212f4621407985ca0b5c5e1406193de023c28c81b3129625245d493af0672041498a878d0f221f3440487690ef63c3c204840b019e018405883791c2601e43af5515820e53ec914d2290249544e272831928f554460db9458aa1f13f429a550d81c611faa85cd0329eb0fbc97754e9974e0b7ca7454dda9ba53d2a84c393222153ee25e810729f5541e14b8e7caa0b04147875503851e3c3a979c1b1061e4bcaa80c737060e0c5438d8507133d53fe4ea827f175153f63a99362a9ef53dc5d453af93de2ea453b8051020a50140d993aea9f70ddca7cc68d092153de5e18a63177a2b1418a9480a6c706dc9b154ed8eae14c2a71c5a529d906060c0840aa6c7501425d9362a9ab169425e94d4a9bb) (q (ReplayFast.packedGroup 6 0x20f41aa8875063a50e44dc40618c1202ec3108061054a29dc54d827f297e2622152c0610c4202ec304861305ba0a041418a7914ea260cac6934714de107c2d2959b280e29ea030c6f500c24d1c37a85390c4202ec30482dd188625b45ff927904f206d43aa82e5168219c4ac882c32a89018637a85390c4202ec30486110c260b7439e949f1fda579493c88c112e6018413f81b50eaa27ec34195772a0228141a794fb104a1fb2030c609097a1cf47f682dd2bca49e446088870c22184c12385f917ce27bca5180512a7a01845f881e5022655f41698389054a273e008809f268925ce5ff827f14251bd637a94bf0dea0b7430485390c421844309873d293e579493c897304fe06d44fd8a1b10f21fa441094fb2aee28124b9c73d0c12188429c949f1fda0b74af2927911821bd4308861317ce27bcabb953d17e123069cf8ba28deb14e431080bb0c120b746218c4517fe1d2418b827905ca06d45a0834f0fd20b0e3e788210c1225b493c86131836310c30894fb185e56145de868f020a56dc16145398a721bd49a385390502188405d89472abe0b741408621017630043098be504fa2c9430485f90bc6563425e85a5083e55eca7446f585060a0431080bb0c12184430982dd0e7a52ac7f695e513ce27b43a892790dea55dc25e85a50d7e27a244dd4690d791bd616f939f139914e637a8539111b025ca3545398dea0b74304959b05060a0431080bb0c22184ca5589e713da27cc2f385392b1a27a41c294c090a30c4494f89da8deb0a0413e862101760b7437a94bf0c261cdc39e8c0115ba251c5928be518061d4418d92790a32179c33a939f174e0b7c08288510db21b5c5e48f5117ed214634783390e6e17e439e884f10a222243e787091e1e138c147888d17ed1bd616e86092b360a0c14086210176184c39b85f90e7a52ac7f695e513ce27b44f989970ea249e428c85e7063619d49cf89cd06721a3c16f810509fa1bd4198829f0cae531422389e913d612d4a5e46f5a2f645d434783390e6e17e439e84e30dea27ac42884470f9e540c32b4621a7c6188405d8609113648bc54d489b8c4202ec14187afa45e261a310c609017618843d7922f18851ebe9f182830c4202ec9178a148c431e94917862101764f8c9ef86090c2617e4a998af5183631145099563035614643a4808f177a0d5419c868f020a0c74ab28bd88c434f8c16e86092b1a02ec310922f0506182430989d31be20b7c8a2462184fa558c9179526851b13cc91e40bb8c1202ec146862115421d961408a788c430a3405d82dd0c12184c3108a8314ee12dc20e827f04f22624521876514c60b64a47954f062a2a8ca5d8a2e8ecb182446c95808c430a3405d82dd0e6e17e413e8281050610a451c88cf130649e404b906714b61a3c3b286210f5e51ac51246218b4a0a043a985130e6e17e4183889b144a4a7c1978a6914f6179ca1f88630c41226e25b82810bf206c499794e314f6178c11e8673192a345427c8a728f5f06c499794e314f6178caf547658d1e16943a985f928ee4b042f185e7036229ecacf8a24851b4f8c05d8609051a2a8436ac28313150a3630986090a4637c405d82dd0c1a18442fc873d051a2624541827b011e12dc521956314c61b54a098a8c851b184c30485231be202ec16e958d0c1a184439e9531096e16948da9413098d02ee16e86090a46184c14693cb017625cc0678c2124f21d94a4f8c05113655e403c94972a9e0c5462494bb15f51d9614686090176148c30993cb27c6184c3048c21019e0b7430686110bf21cf4a908a192ac6023c5e186d5282630d205dc6090c260a349e581b705ba563414087570eca1ebca3e94ab17d212e493c8531107e20848338bab266a2fcc309873d089e025c10a81d303ce377400e887b031a01fc05d487b8886129a3d7d3e3051a1d94ab187570506182430993cb036e0b7430686110e7a27f44eb84b90a6220fc41093352826281a3b2c60929424f8c44d428d8c12184c16e873711822e6c4e7876503fa1ebc5d1828d083a2f9c5d88105012e12ec3a980c3017e51ac0c5807f281a21ec18a83b326790a363048ba3012e091ca7f828d0c7249e25d1c2df05ca2ea2146c0a50a460a323d7cba30ecb5744460428d851a51aca7b428d836e54e441f887d09761d4c34793e726c64fec35c804d1b9a168c14687af25861d92a7fc94d12960c54a3588ee97470b7483388c0973723040db82dd0c12563430985f90502273c2149539107e20845cd94ff05be419c5d0891b29f649e42d294e3174608ec8b382ad298953fe16e84290c1256348a2c5a52261419e04b873d2add2e6e0db85f92bc6538c93c85e3228a19c4aae49cfa7c6230625d81b705ba1824ac685230c261cf46f89539107e1e3c4e78fed11822e6c9cf94ff05be4c54af489ee973717e414082830b4a538c2f185e7047a08c44f98f9f20ce567c58bc02b23f5273e30986090a4637c425d8753036e0b7430686110e7a273c58b956328260d641aa84c703820c1c18e832b225a0b7c5cd89d4962f273c30482dd2a5a0b9c16f952b162e562493c552d8c1206dc30985231be254e44e7883f0f1e12ecaf0952d13624c5458b55e18c2618242918df109760b74ac4912d2bc2131a4e7c6130c12148c6f884bb036e0b74ac6860d0c221cf414195f12ac6504c1ac8355098e) (ReplayFast.packedGroup 6 0x1ebe16e890913f50a96355806105ba0a945ca8b71062e2454588860716f21cf43d794bf17191ebea4b82d72b862d5a152c6ab297e1aac152806113761ebc9e78abe93771aac03093cf15711ebe15286ab00c212ec3d782e5062e181c9e794ef156d1ebe9e78ab4854b1aac03087af297e06ac5b68b8f0eaa21e43f487ed0fca20843f182dd0fae2444588860716ea14642fc82a516be50fc91f868d051e53145bf42a592222c4433a829f051a0a942718b848f5f181c03084bb0f5e2dec5b982e5062a53ba3d7c4bb0ea606ac0a482dd06361394296883d108e1e5c43a87ef0dea21e45b5890916220a3427983310a722d6c82a92f3046e50e2355c0610d5621449ef89bb0d5609ac0308851131a1e944bc87af0d5626ec135898b0e9209b44c482dd00c221443ef95ad13011f7e2729359137e1f7c11e879b25e526ee03086ab10a226ec9178a5093770b744be828314a621449ef8a5713761e9450f49bb8c0e2934212807b09ca468c41e879725e656b45244851aa7e09ac13f8a4a8d5701844fe86ab245e27f403086ab115e214413589bb0f4a26824ddc9fd00c21aac457885104d6287405d949b04d6285430393bf137526fe18d9359137b4764a1c49bb85ba09ac50a91a310761f5c9ac95ad13c5214603080bb13fa1aac457949b138e48bc03082dd172a2e3442887a5157921463038b79084a01ec27291a3107a56b43cb92f316c51aae16e8c8f1162181c30289bb067609ac13489e7116a024458886ab13da4ab44cb81ab13ce146439e84fd2aee14ec4f4818b29f6041c91e88270f4204b44f546ab85ba09ac1348c8f116a2c444f9833b036e12ec4de89970e6e0b7464788b5162221443a4860713ce14642fc850b174a27ac36b84df274e14b441d883d109e21d4ae086ab276214e4a3849bd897606dc3a4826904d60c6c272852d107620f43eb887526b21bd44ed828d13d526ee64788b105ba1cdc51b88ab1376272458881b5062e21e43f488211382270c6478607137a181439e957729f626fa4e0c2e50976544ca3d899109be2e944e04a37991e181430388b105ba09fc4848b11146e2db45b381b30e7a13f433a95770a6a0e145b484a9084201449749514946f22c42fc8c8f0c0e09fc5b38b730e9212ecaec883b107a1e5c9a483bf05ba242458885190e6e1cf451b8ab52b822d6ca1f868d0d1e2da4ae38b4e946f0c6c03d932d2812049c5b584f309b127f603082dd27be323c30388b113fa29cc13f8b6712122c4451b95590ea612ecaec883d0f2e19ccadf8b5b0be6572c68a8ab509ba01ec9794a37921228da539c9fd00c24f7c4588c8f05ba1cdc45589bb16220b945399543097619ccadf89b90612575a539c8ab146d27f603093df13f928de5888673140f17cc7f94a0580220e224fec2dd04d209ac64788b513f756ec58848b19162271c13f8b70916309ac13489f0915f48bc9ef86428ce3144c8108d608c87083c03086430ce24f8c303826b06760b742fc873d142e22f44fc8749162214643d295ad133a0d644ef818d26b21b64ab087d913a61a3c44946718c8602ec03093e32a39190e107826b04ce02ec03082dd0c8619c49f186070f4a1cf44c788a713322c441ac818d2ac2264c16f841d146d19c63d293e32a35190e10780bb00c24f8c321465d888e39ba321c4bb0ea606dc13582dd13f656b432182df06b2063432e89d913961394a0b93588cbb1cf4ab082cf16220a3c46188b3247e1394a0b464385ba56b430384bb0ea609ac19d85f90ce2190c46189ff13ca27645888091025604141ac8887113e062caf78a108c8712ec3a981b70a260cec272852d107e20ec3e7887d0fae4d6445788b11396277434795050122213c35c86430cba017a4fdc26b14361394296835510760c743eb935913c10a360a3828c910f1384096889e904b13cca1746f589ca1d4c64a823d27610b0e1b5942f12d5083e9ef93e3041d0a965888e6f298a10cc2239419271e2df2107c0bb00c20b7439e820f05be0d640c681c1054a2acca8d88df2b690a961aa830706b206340c581a905ba0a941618b53136e2d643a984bb00f656b4460812b16990b0e30183070e8a1cdc3a1873d059e0b44946956d2ac22c441b488ab09b601ec487948312210a961838b8b172627143a984bb00f60c74460812b16c1083e05d80610ce2083c15282c30f4a2ae2161c6070f4a264455982c3104a2ada107c67105ba17e40d586f50c0e56b410789c3171e2dd45a98b5f0e921b6428c808f06725522107c1ab0a261d4c25d820f06aa0c1c44389c9136e26e427286d906721a3c955852c910f12ec3a981ab00f6221c09588c116b220945bd48c189ca54949964887969a2d74412c425146d083e25d8753035620944d289c9041e26da412c27b161e2c1c5808b0309ca023c19c95468deb06ac5c58b9326e227145aa875309761394082852d107e28dc3c794d88ce31cf41ac8355031a521a161c99104f62a9a152c7a5157502ee03080bb05864d1c152462184623d3a152c061054a0b0c34385091a2a178ca6e42c380c202eca5f82c28a73176411242a580c20a92161c06104da0a041528b730bce5372152d3e30177185c6479519017648bca8840bb8c2e323c9ef84bb036e0a0c13689c90c2e323c141826d01761e944c840bb8bce1d4430b8c8f050609b418d84e50a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x249c46d51b994120ddc4ff51b5932a27ca8d2c4bd2629466e07d8172a33303ecacb51898e9212ec91351458a2e1a3493d512d89fa0fda4cac995132e0c4c4ed49bd937a4d5a70ac7551c2926561868319132941b689886ad226941ae89691b90d5e46d2833c1bd0a61415643a8702a04353242974643852e190c18049d78d1e0b643d3497f93ae25fc17282df1399275e4f8898b05ae275a7f9c38100953fa63168a729ea33d44a39898304ea25f27a8ca77131209cc5294f33883a27fa791c18d05a12dee7918b7b22593cbe14d86569e53118c32b4e798c7a39e2793c36507f5288651282d9144133660958cd89e2f29a416c8a589e1f579c16c88ca9c2b1d246014927929e0b5c4934ca186d20d941fa4c218852107c5404b0789ca4dfa55bc27516a52a360e39252949f4d3c1dd49fb86ce30824e3cadd17920c4c60144af895e27ec4e38adb095a2a324fdc4af13f652cc58344af895e271c56d84ad14e209d452749c7897612d44e344af93f62c1c2578ab6986b30d430f861b1e5130d6793861d1e6530861b489fd1837026420a4bf585b2291a3d3c7550f4d2f9604a804a978b1cdc39e844b17892f0e53182d914ed01e603c8ca097571d54a524ba5808a1aa25cdc44509452df65be8b9b07660e6478b4b9b9e5e0e6c8d24b8f837a2e3a5cbcbff287a2ef25c7c1b1036e28925c1cdd528292e0670a8f2323120e548cc4b7d9e4646d41d09198949b293456e4b7b82323fa25bcc56d2b192d7e2c9838496bb0634a3f4b07954229e413a8a54960301246ee487b8e7a21ea56dca9b15b629d243dc4a710f60dac6a44adb84ea294256cd3f328052afe6ea82a6957329d40d58adc956f2e0c13a8bf2938f271c5bf4a738ad25632526caf504ea2ae251bc7370e7a156432b844b003927f62a995a08d531d1439b87430d5127ee6218c0104ea2e324e3cc2f04ea2fba4e0c06700ca069a4dfc02d011126ee3a2874304b2096ca7849ad8e8a1d0c29c9553244522be4d7841d13591bd6021838883031a341bb818109211aee2ec82268d572d0c2558b388d534a340fd4671855a0c12286c58b0b2a085205dd55716d9018620e893e80bf018402f80bb0d564f8ca7940bb8176017c03086bb29021aac30386f5083a14349e786708a1b018416e850d0be64dcc15b93848ce317e4030805f0c0e181405d86bb0d52520433884b7115d1aa6a4086f5083a19c425b84c7070a1aa48cc8377149d22be3a982dd115e232452b8a1f14962c44a8994c505b20a6c52348af85ba09a44678a7b144a2c443ef94c5053e29a237aca4d04d229ba354c75304d229bc5128a71036212dc99c467194aa09a453c420f8726466a05dd3e30d55017e35593cf00be083c13486ab27c602ec6028adf00c252fc37a8c0717fe1a1c39b85090e2e17bc16e9591064a2f2c09582190a720c1c25d875303560cec2fc958d115e25040c5919d17f21384338906d0d5241aa4a0c099018522be289833b17ce1854048841d0b2a54e441d87d70ed20bbc07f8105051e50945d446f584d22ffc25d875303560c6c27287df0a5a2f2c41f883d104221d437a8bf9104a10cc220941917e1197614b8e7d0c870654167405f80be4f3c355405f80be083c13486ab05ba4f8c4a78b112b76083c13486ab27c6017c60482dd129e2c443038be915c2190ca5f8c008c8709a40d585f90e9a1f7c25c9339179a2fcc14f94c480bf573c02f450d8c060894113832500de56a2094cad7083a2b7202fc20f04d21aac02f88af02524f3c571424b8886131a094c24b05ba1aac107833b04d2017c4578129054b03ec146c085037e38dc0b6424b8d560b74107833b04d2017c457850b02531d243038ad711ca2c44a5f8add036e04a4125883b2b0d092e4728b110cea181c56b85190bf250fc4278acb0dae0a7c32e8ada82531a343478ad915820a6ca62405f8d5652fc16e8061041e09a432181290c0e1aac39e805f17ca251c58882a51806052412585390a1a2f22125c5190e9206ac19d85f9051a0a7c5fb94c5025a1b5caa88bee80bf1aac16e8061041e09a40948607137e017c4a88beb1622024425d875302920cec1258539179e14361988219207d092e146829f17fa5314443810717e9017e25d87530a2606ac13482dd0e6e1f7c272852d107e20ec41e88750dea26ec58887371376143431c887d0f9e17e434793fb2a0a50149f786b90abe0744147824b00be53144a049bf89761d4c0d58607041e09a419d82dd0e7a0b7c4df895117d62eb458880910536558433a80ff1cde221c2238bfc937f09a43a982dd00c204a435587370fbe1394296883d10ea1bd428689bb86d60da44a287af89e6134a286cb112b721cf433a9561172d04a63018605060e0c3c18d8951179e04a42ad42a585be570c5d3420f8d560a9403080bb041e4f3c55d420f854a02ec030850d172606ac5c886ab268e14241078b8b16de1d4c25d82e5062a0d3ca3d87e909c220845c387af23fa24560c5937c8f5f10cc22094191701143628686bba97e1aaa286c0bb00c20a945c8820f17162dbc25d82e52a250a9635593e300c20b74152850d122a27ea286c2a50d56018416e86bb0a1a56ec46f8b108d770a942f986ab0c6e167c9a3806105ba1aec48889fa8d7706ac2f987370ea612ec3d782e5062a0d3ca3d87e909ba21f438b86590d75) (ReplayFast.packedGroup 6 0x154437a48578902215c23c54bb8a8e153c2fb54b3870a52a61c5804323e5529e1cc8ed4a94b06b418d807b0f39528e2e885f6a93f1cdc31854978a121c7aa40c73517714f1639b8632a54b038c95247bb8b6616b4921425584d20c2410c87590bfa1eec12a817902fa4f123ddc7bb0f721f643f282f302ee4c323c3c5af0b6a490a078c787086903ae2dc8634800703c400180eaa8ff163c2df547d86b2063c901547b8b1651b2913c30d15512cae0a681511f75298617082d514c12c6e5558b2b06262c6a4e3d227138d51de3ab874d180d51ce61c8c4509c62bd2539d50914e6445c1c791229a87007c6a1489584da22529f3c5d927cd38563a98e14a8e31a6cad9546f8d3a55829cfc69d273d51a616f9504889f1a6c227529f8dce4a7aa2fc6a329ad515e2cd94a8a40b1ba490244038a32100a1bec35f06f90f569d183d482030414080541b8b2a506a9dfc62d277d50961cc9086a82f1d4c29652eb8e421ac435a90f88c2b162c30a51b3a3b60fca1a6c12525d60d328cbc57503ad398673091b3232e0e84790541385c62a72a03c1b7119d500e2ca81f4a7e72e9c16d8a74a7df2ea416d8a76a5cb1d5c9728626a7cf1654a3753e19d9e424c1048ffaa633162c2b785be977f124c0704acf959e2efa437c86f2619305e60b841f08522cb2636ce9307263a7a59ac1b5263121be4378c6c8ecf018ca2f407d966a02fa01fc03f0ecd016e02d807ca7a30fac38b53cb8c323b8a996c63b0ccd42b699690af215a3b4a996d32d215a0e3c76a532da65a3b62856c39b074e42b29c7d38f07620e8c769538f9db20eac8574ceba17e3b741d090ea966b33ac2f985cf04824f949df938f064a34641f690b528f2184c59a8d84a77f162c2b485bea71f0fb4a14867b00be42d2138d38f277e25341388908a77f0a1c1378912a71f240447a827511f14e163e084c6a16b42d476c90d9075a42ba85ad0b5074a0ecc76950b59dc20e9c85a4b358b26506c59a537fab7224540618d6f0de92cd6a3a86148d571aac25884b716694df68888eef075a44c29b2d365096e12e45225365948212f45a15363a6c63c0c77b83a51df54d8e9b183b3075a452a9b1d14f074e459a9a7c2d914b94d2e86a8edd076643aa9a4c2590d754cf686a8edd074e42ca99ac063078109061208ceaa65f08dc7aa4fff807600e47ff5177a2ee0eb48a84bbf977e2b72675c7370d0e33aa62ac5b918a94cb61ca90baa62b421484383951d9d4c3e9f090b6a47f3b841d590b495b748fc56d90b5071e430a91fd0af21760e4c86c51cda05208dc8544f0f8466473481a4ab9a47e2ae266cc235205d33560d88cd897931d6497a930e977f0c3c5e44b0183a60072563c2df17412b165d18a7694e754241d28399221d1f765398ac68f7b1f743de936895732e3c55c4ab7862a0c245684a7385ca28824fdc2d905ca298a493c5a50c5121ee66a8bbf05ca29823f8cf0f124d143609684e119c11246192958e85df529c21494e68483090404b85f50be602fc1f6807f05de29cc33d9429064a084c9a242ef85de123e1b38d8485df184c93c95ed064a4d145808d84848352ec05f85f313f60fbc1f383ed278601d42fa934727c6173c2f187450e6e17e439e89152b721364a2d850d0c2a156c1fe8099091e10546b7887b0ce657b40d4859f042629cc18382ad0d96195c254849304820bbca79849116da09b45ff4241a68e17e456287f1156e090421494f3202309a454ac2d716a909063d982410fd11fc69a3901128f61fc43f48241085209a454a84e1157509063ad85f925824c541205011a0220a0465a50119d9e0e9c8424ac58bf2404455b875b28b214c4562883f262b502454a4ab7956e4b045da5011a116410c808948f04920a045c5487b8e7a173c2f989fb0bea56e4a2d83e70132105443d8214a50b13041c54f979ece1abc7b54f0f9e1e0b94af34c6d8eb2189a5f7d09f21ba4364636908a95b70e641d290ac956f2b6c5da82d7156d2ed65de82d715351f6e9b292368e43423c87586af21dd188e1ca8f96891f4c546a442ef8b16167c2fa89fb0b9e178c2fc873d14e619ec36584a905de2e3c247862314ee10a4a2c4623895229cc2cf85e30e6e17e428484c124620c1c248d3af0b9e08942c586150e6e2dbc5d48adf17962fc45da8df702560864348959d17f2138436d8ec720ca0bcc1cd934b0fb5123e33d87450e861cf4192931525090bbe2548a730cf6173c2c586150132167c9a389fb0bc617e45ff8a7516da2e9c56e8df7020a4c541128bc90256086418784c117de1a4417786230c4a1c8417987db104212441ba839b071e10541ef8ec085df17e44338863091e1ee43eb825305820bba828d04d1d7e0e9c8285315864a0a7c92952e98eae4bb2961c1bd233b1d6c298923b0f6509060de824115d12b3e18a8309159d315639e8bb98cf61b2254acc2917722a5416b848e84831ecc3f387b515a22aec10c8c5504822bc403a8e3723394b063ac8623174b21bc9864ac5945e0b5c562487b974a21ec9c452ab84323eca94ec07f29c949ee08994d72ac2515a929d29d2b7a4a2243dc5950d521854024887aa47f2e3c0da81af1459489e913830d06322b3a913cbdd06162be2911c445098d2b1e56382d714611f868d187e126ad2efe66a8bbea3b34f2c9e88c42973b29ac16b8b9c924f)) (q (ReplayFast.packedGroup 6 0x27d221dc6e50dd2156a21cc60723e510c628c85170a2620cc1e6889b181a10c42628c10886310c41e1843b1cd220cc1e68517113614642898c0d284e2f8425484391c9229f422a82e51bea0e9c40b443b913620cc1e684310876145c2898519181a4bbc53e89f500a2322a21dc5170a26146441983cd1136303421883c31c0210ec26285170a32144c606942717c212a4398851102f6304442e8a7d18260b9437f87a6913712fc44d8833079a146428984c11839226e41984310786226c73483c3088210e4724489b9c0220cc25f84310786144c1e6851906d20f4c40384a90e4e1104540861d165a49ec5d782df241a21644fc80e308fe0f8405f485da63e1b840c895a529fd2166398817b03061c9c44d4833886220c425f8431078620cc7348831087239242498455106f383c1c78df488730f0c21d8d0d087239dc40c83df07ce1fd46fa8cc90ace4c0a419c5190a2a144c60a8833086220c425483c31c022a4c41b85130a2a30ec30e8b3b06d2146460a83cf100e1c9c93d8bb705be4834505920907ce02fa30ec0550c3920de61c958d0b7610b42c78a0b106b026420c483388621304418c3c30a2a145c2898c27284e2fb49778a01151220c42628c2a906312a41728051102d10c628c85150a2e144c21883e507c620c46058c27106630a42168a8d140120ce28a85170a32482460548318a32145c28984ed079a303230ec2e7102d10c61ee843107c637ec27985150a2620c430e83c31bea380426185bb0b1e37841cd8c72906310c41ee83e309e620c4261938300be35a2418c5190a2a144c9048c14905f56342dd858f0831187630e8c38902f1cc40bd81830e4e483a218c45308d210c2322c6072b1910c621884f3102e38041e2836907c613f426092090c890f1628c85150a260f1240bc3c3087639246828439103237ca409c3a7192119162dd958d100e163c32248078b1a1a6c2ad4645aa3652c2218c3d30a32145428983cf078b12fc60a43c38a860f0c23283c487870f142a1843b07861154723863b087220544388ca31b6d0f0e21d855f0786186437d8cd3106a20dc42e887724550f1621d83c3074a0f144038645086234341d78e42900f0ebc6f54645878a0f0c21d83af1c860f7470f843923e220ba218c3af1ca90f161d783a51bd60f14661843107d63952218c43b07860e946f586190abe1bec42c83e11c3d0f1621d83c3074a37ac30c85190a26116c72a8cd31062204c1e284308a870e946ad44e9805602221e5c3991bc10f0e1d283c31ab50f160558d7e878710ec28a8513075e0f0c1f683e907be0f146618e551c3e19144038819106a13a421c814d1c86118c67f43c588761454289846d08aa0f1440b8439197a391c70d8cf90c8a0534403883509d10f1628c85150a2e144c4028543196e0f141e58059194a4f0471c84172622305425f8c0a8a8720cc40285150a261914711956519e50f0e1d7843b0a2a144c72f83c3199e150c3228e2907ba39b423684551a1239340a6956f0871150e1d78e5f0a8610ea1e1c3af1cbe10ec1e18543900e206421c84551c990f0e1f58e6d07c238a41d78e5f0876146428a83c30a8611b422a8d091c9a36f46544e2d8ba6156a40dc81b10ed0f2e28c851500c617341e54e0186e238026dec81510e2328c6de48598b9220bc42c85e88c8b146428a86448873145428b863b087138062b78e01074e0e946484e018ade37d46adc3b318e5343628a85170c76334c6ad843899a714542898cd28c3b18746b444e7906e139a669c6fb09cd3266032806b23e520be28c85150b920f0a322c05d078910ee21d8e01074e326221dc6451a1a32641d88e650a2a144c21d845508ca39c4669443b905e39fc28c851507c211547168e510b920f0c8f8843a9ce339c4728814d087655be6ad84e8aacb0534274443b8a2a145c066843a905f146428a851307da334c1f483df1ce238b40a6805d09d20f14401882e8c8b32641d383b11c0211b473242938c8a0a4aab0c5c90791557e1a086990e8d483625e920caabb18240755557897a537a24dc49b1add55260249548aaa30cbc38f51cf8b6616b42ad505d8c0e14ec0c78418a0b7473c0fd4ec1a0b641741d08ec0aa9f053451355498b360e22aa3c69f094955161b58445256d550e17c93b2aa7f153c2a485c08ca3004404d81f924051936328864d0e8d54f634d87470ca2129aa9cd2830b1e1bd40249202aa6716440fc46478c92191c3a35531835a0c6c03d8158aa5b1b94ace552b8c7a03446578ddf0879549e07980f7256d54960dc827f0612475a6dac3190a1936ce6da8db3034d54862b485ba8fb71d640de84290fb51a5634a86930ab554762fd84270c4d4b660dc808f0eb217ec21392d8aa37067420c54f98c0e18d225ac107096a53e29dac1b3276954563ab81bb085e14c291bc2e5246d54461168d7caa131a5c25253db86464f6a91fd23f1dba43ac1d690b2a47f48fc1da83a91da554162e983daaa070e145af95018b2e1d1aa7fcf150b7553de84894f1a12a1bec84b418189620602a74d38904c6184c5af54e7965226cc1458b469a9b06e43ac8d4ca9cb06e46a6cd4d23ad249e3a88926830317ec3a885a50c52219c4368821101e0602a71c36906ca155c2a685f707e15376a548412a9b320843bc54d78b1e16eaa64c27f14315306a558c04a97b) (q (ReplayFast.packedGroup 6 0x150e017924e8a2338d42888435094a382c1cd8c8c8a2338d41d98c8c807f073401f44a58a3e14841ea440f8c7610fa1e9c4e503624e9a1e2c18d06b1060e33e866d0ab505fe1a186110e8d05ee5888634815f06c498040438a2e145428c80af02fe010c1e28c0a80870f4c276942702fe12a41e980af00861964398851902f6060c3938517097e11ac2628c1117c229f4172920b0f32150c1eac58f070905fe02186e908e214d41e94145828a05fa1e9c40f1c02145c2898519015e303402183d30dd2124c23384c11502150c28c85150a263054a17954912ae163c21d85bb09ae134c48a953913f22dd4a31805118ba315c1248c6287a7144c05785191c02255c28b8c0d0a2a3054021846b08e211041b983d307aa1a7c0ca93b8881f380428c8513015e255c28b8c0d0a2a305402184a50dd21184238840f27d112962548513015e146428b8c0d00861964398817b03061c9c5408511183a11ac6b28799094a2eba288c513015e146428b84c11819117615b82b306010f2e22084d487072bd4216899c830f217420c40af808619d405784f3079502be1e588130f5e010c28a85110a26259422e847108ce061c1bf80af070635242ad85770e6a1d0434b888529fd15de251819d033e47cc2ed87468797010c40983cb06fe15dc3d785130a2a1b9433a8965079e1a242ad43cb808619d43d788130dca145428983cb0aee25940218d49083206741e7855b0d3e503caa343cb8796010a2bbc7af0a26145437289651026010c2bb862f1136104c3258d488c5f010c33a87af0dca15dc289851512ca35243174577808615dc42c462f8a261b943d7851510260dfc4b2804323e60264505842d187218bc2ad88858bda4822372c813079a110437248598ae20fc241bc3cd2729204e40987af0a26145c4af8515184e010c42c952d079a1b9423083f10ae235249c9883690b314542898517184e0f3428a85130a2e309c02186e5102e115c230858f015d20de21d855b07ae1362418c18f06b1204e3d785170a2614542798c268f5f13f429a84bf0a6a12a4a1392ef00861964398851502f6060c39385171a7628045f68a89098a014461582e5241518be2b8856b0c5d1e661d3839b1bc1150e2a188131be90f2e2bb83ca8d372ed45ff44a585be482a1e5c56b106e0e941e5444d86d215c47164383808615dc2b580af815e37ac1d78df4815f0e941d18e5880870e0c0579399008505fe0a0801c808702bc1c18e010a32145c2898043181a255c0bf84f30882103e34f83d38876103c2ad83d309a505fe1c185130a32010c0bf8517181a4fa4057440f889a0f0a0bfc5130a32010c28b8c0d070605fc20784a507871a6caba417f87060f0c2c7817e894b144c28c804312ae145c60680af1c0210ec2ad840f07a61eba207c441015d010e20780af08820e0c37480af079a1e641c183c31c02129472c858f00851e6628b85131061129605783cd081e0ec4252845b102d129605783cd078638043cc80438716010c25247998b1e3242207c0af079a103a374c6e91bd60e9c64346e987620e8c63944a58dd247ca207c0af09e61b920c3c4a1093e067439e8418815f0e0c057840f0a2a144c1e18517184e485c5db8799187612941c180af08fa11ec1ee8186894b145428980e315260b7c2524187881e14542898799187602bc1c18517184e485c5db8519182a0f0c393818709461cf48f9809914162a4c322c2df2419061e3cc8513081e145428c8c151c0206748f98645030d1e6628a85130a2e103c61383830d2e1b2a252c4bd10b112662818534815f02bc207c3832a1d061e1c183c302ff39641d88c90815f0dac70085190a2a14440bf817b030e145c2898c27182a12941c0837f093227d40cb818f0346026404e840f0146282c5c2842d18722cec5bf8a030ab617b444280f907ea0fc461e8aef00ea1374135953115261e6402880ae96ff144c28a8517184e0daca564b3b8a26145428b8c2706d60dcca5649f58a3214542898c1513ea47cc28b8c27094a0dfc1b58e01079e559a501c5150a26145c2218c2693eb14542898517184e146460a836b1c0227d2252c5130a2a146460a8517184e0dac70084a5083227d62218d48894b144c28a8519182a145c61383831c020674aa384a50e7a1a6c20983cf0ab5226e20984150e7a21760ce84a69063104c60d8607140610b461748178826105439b938c8dcb134c26a8737272518760a39336886313d46eb43838dca10c425483c31c02146428a851310620e0c60a84c1152630ec30e8b3b102e1054249885c902f144c28a8519182a063c04c8a0b00a2205c172835917ed217628985150a3230544b284a90e4e10548f984950e6e182c6a4927b0cae2edc14794df23fe51a21c1ce0108621b9441884a907861464289885d12ae13042208a81183a187459684f309aa134c0ca814502821cd421d84a707062c0242ec431106221748f98413032e124c27984d490bb10c4418873708821eba419c7090bc60fd2418c5170a261b942188519181a105c5bf8515184e0f0c70086e923e6104c04e80a10716153c2c784f326222f4c11582191aa91ba628b85130a32303428a8c2712be1cdc6a484470f5d1b9626284fd097e20c42188d2f08624c44a1384bf09520f0c398851902f6145c6088bd117c229f417287a7102e0c340288c13268e) (ReplayFast.packedGroup 6 0x3074a3c4c278976041416f93f48ecb1d941ab4c1d9fda017c36a4c11862a268a606cb29163e0c345a54c0ba4f2156c2ea826097ef30c413e86aa9737173c2ea9308954309e41408b4094d71a4408392292661286634b8b9a87b302741ec46778cd619dc2ad4899831e0982432d1c523850a26a73886505120a1c4f8486594320a146024825a98252aca64480f844e088c2ee83008f6b0adc36747ab8d2e128a3cfc26324061dfe16e959a8de717543794765831e098a37cc63d05291bde39e86348de738e4112806d04c50f661ec91f28dab025c1314683813210e22e2c5f30c65161e0d884e10a5d16162ea8d188acb0c1c7a188991e1d141e87d8f6b046e40da27fc6eb0609122627f8536879315e40eb437d8aa2152c2dd435d83f24a04020826086671e24001424383ca098a0efc1050f3e51a20acc12b06260562097c60707021062003c0070cfa04bc6608d171a96090c1f68e5c825f077c6a5944d1cba08f46be4007800e3974a268d4b025e077e1178d7c825f001c72e944d1a9604bca888dce825f0db40038e5d19820adc15a8d450901001e0978d4b000e398c11a82b71b9d04be0978dcf1a2e08fc660412f800e0adc73140078aca0d7419f83430486352ca318e1d0b92345c6608025230a01743f987f90fea200c3c5886107921eac0038cfd102a172462781cd18960ccc0978d991a26390431d80cd087a4cb4266837d10921994076868d096a1be42c29460825f03140e6863d019621243ae81df195d001e62781cd18960ccc1588d990c7a21242c38585190a00e400380d1025e199433387490de61bec9a88852848708c46be417182e22a8436a817115424f8c3b241798a3e4db20b8c1710be644e20b8c48914f205c413f898a82e305c44468a3082e305e40b88aa082f312243b24171a4820634552848914f20c640bc8a9d09ca05c404b8261042e098c6a8874d11b61a0c0f480bf00ea090c2838a970f3a1714a0485e314d612a49ee821f0ab651c456c424394f20c6405f807502e2025c1308217234620f43da824302e2025c13185e3042618da341c48914f209e45224507883a4b2c542448989124f8c4c5448982f22a7424487a5146112262158aa50292468c9228aa514621394052927725e6556c535440988822092203c64f055505e60bc898b245e09fc53c417982e20cb40bc8aa0865b025c68192ef07de18ca0bcd22f0ec905c602f817902e22a7420393470659101e3048aa10c26107c542432d954a05e404b8171153a1824550950b0bce436a0bcc32d14f205e4194805f131628c40d68613150a023c3048aa1084e17e42038409154a1d2c93b925e88130cb453c832b02f1101e1968a7902f20cac3048aa10bce2a92196c179060e18245508613150a1d642048171153a0cb49a38aa4865b05c454e86091542184c2038a8482f3184c5428609154205c454e817914f20cb42038aa48813262c14594e4880f17e402f8407255a28c2203c5e7062e1d6469193290fce109c43a898b25de13b426e93b1152d0cb60b88a9d0e6e236c19685070d050cb63048613150a05c454e817914f228c455087590e6e017c69187eb10d2140c38e85e32a3a4d1c4c5417982e2499454e41718c122a843098a850e6e17e429187570846017c1968aa502f22fdc26e84e527aa28c409e931b28620efc4c5808f08122044404877f10c6040c31380750e0205c437b81c114f105e61968aa500be18245508613150a108c3ab85230a321cdc2fc83070dee29e469285e710da218c4328843101e21d48d193d314622a5c18f8a6b287250fc26e931b1ce60efc2208409080e2a3c0bc848925d92fde1968aa500be18245508613150a108c2fc8c0b088f179c972432d80be18245508613150a108c2fc832d17ee111c2f192e5181706ec0de898b24b229e2223c44714620cb49674bf7865a1cdc46d84dd0d071a0c38d432d888e28c402f8523060e0cb437b8a78888f017c3048aa10c262a1421187570e6e17e446d81b117ee13742708a9724d61a0c93c8717088e178c26992ed07be12a423b4bf78362017c3048aa10c262a1421187570bf24b9429788470fde348c53c832b0bc61cdc46d87190ce6355c93c46f7953a184c54286091542108c39b85f90eb6144c6a883350f664be443787ed0fca1374421880f29da2fdc55293d509ca1bdc518884f263639ec1df8a8f0912101a5fbc5e309ba236c3418d1497db08f438444498c760334a2341418282112426a40b980f22a82059c0b302f202e25e9c339020a1e825e8c19506012e163a7812d09c633a25bfc1b90516023c9708d1c967709ac04680b4965704b4a984aef8dce560a549c6e30e392a26a5d85bc9503178c38c4a7d838a0c841ab4a478bce1b6410c87052752498a501c4b90a6128060d6934093eb09a456d429381a20a4a44dc5b10b6e156a069c0d3034d22161f9950507f52176537841f14ed0b8e1718eb090b32a841708c049027153c2a485ba8f5f0d0c30487468f331a64167475f85320b2a398c4c50d9d1c9e3af81e08dd3073401c8119286919f633e8df91ace08f41188ccd196119f66b3867d289a35b233ecc711ace3714a26867d1a7a313c1a08343045e1fdc6c982b519da369408c82c1148d1b963a281a323e519f662782491a79192e36292f68c5f06d40dc89868aef2cac79b814f1ead)))) (q (q (ReplayFast.packedGroup 6 0x341469e8947112e23e444987d926b123e628a8519128a34ec49f489799fe33241b58369125618744a2812d0ef2253c3a48c87024a242419d8d050a2a225c47c87a11236333c4a1491b86ce0dac467c7c1123604144674cc986d20dac36c8cc89a7b34143bc894f0e92321c092890906760da41b5851303621394681852d1076210c429943f19913416092890906ce0da42fc8601082624fa3bcc8f9099a251c3a68779128a340c6aa8943024a242419d8887199f041c46748f9824a24241b38369011a024445a879d983624fa3bccd55128613344a384e50e9a0494484833b06ca0d9c1b4836b0c3a13cc49584d3274604ac39b8197083624fc048868108ee233c2549206899b131427e8d3c841f0d9c1b48c8c824b083c09288f927c625443ce8ccf099a2534660893f0a9a155c1b38369066217dc2f387788f3b333c107812511f24f8c4a884cd129a1d2c472854d0aae0d941b4836b0c3a251427185f70bce0fd403a879d19ff06ac4674ccf824a23e410793e312a20c6c47244cd841e049447c93e312a2239418d88f9024a083c9f188e5065a251c0d892fb042e25441b2836906d613348d187e1107a24ac3cb861d128a4d4c67185e32ad5133609293e3065a251c6608060865b18241964405999a3414479420f824a4f94667850911f2239467f894719e6330449f812d09c206c42f1851906ca0d9c1b5841d1a0614ac41d88471aca17cc4a685fb0eae5164107918f1bde460c266840506ee213c3d089430d16569a107c41d09c20d9c1074d6589c20da48d84cffa68e0492277c4ef19d933ce1b28369120714241f848f9911a049245dc07d26111de68ac916107fe45a2092c8f919e604946b293df117613743d288f311de48bc4768355060e47920acc7a511c1049647c8cf31ada052400c800f011222ec0d684dd19820d9c1b4807b245e04943bc897111fe255c18d827b011e3d5c7ae8f5b07fe02d418e877712661e5c0ac477980f6052400c800f011206b426e8779011e1094481805300a2231a481ce89204209ec3a689028ef333fc47d41259afa48bc45d807b029200640078089035a13746609563024a35fc4ad88d106361d342158051097223040be9020824b255c49188d71ad2023c1b283670842014474880b11d260e441c987791d3e1e3c2dc812505be25ba6bfc1ad1afe0c6c047807b09ba0da41b584250e9a468c810883d0f2e0564671805111aa18744664d7faac648bc304892912e22374212863501d6167c4bb875305be552a6bec1490032003c044854d0aae17dc6504d6da7be23e26b4c36706d6041408389231acf1f044af48bb917648bc45e48bb917622fc6b2c0190aae556c114883125bd22ee3d288a70362330445b84dd0eae108c297883d10ea359445988bb060e0d5245dc36b06d2187445d93d31acd35963ab84dd061e35946b3c509118535962f394389ab722b43e088b8891f0d942474d57914e322c45d4cf391f21e946794d558982330a6a8c36506d603ec23c4d059a0a25c26a5c96d09c2259a6a2c5bf1b0934f61b2836b0d0211da684c8e10f8223a2682c4e112d533f600c85570e6e1b8c114826099db0da41b58dd699d317ec9744ccd999a138c2728964999b23b426f88ea91f322d447c8609199a2532661c6972ae5321e1b3836b0d1e1a3448d87c1128523e66768cfd128e0da41b288f9116a330449f84251a120fe400c800f0112321c4a88075198224fc047836506d633a4a68894f0cf21c7c0b2847e990f322c4a28d0300ea330449f84250376023c1b2836b0e9a330c26f86d7204221043bd8d3d1a0a321c9d381650cb211fa69ec36506ce469c1ca91929a1306ec1b2836b0bc617cc4a8874d198620f443a8d0911ca322c4a284df0dae1c0c697c65901f611fa684c4e51a11330e8d194231985344e645894491f3330449f88b519da33f44a3842509ba23e42f185f312a23424686c50b11c934260dd874d0a5e20f43cb836906d60c6ca9894a51856049c4a286d109b523e628588f89a0b08fc11d810291f3137447c4d038972233a47cc8e5198224fc45a8ced19fa251c21281bb011e00641b2800f06ce0da41b5808900f623e4a1d894f0ea6532c297883d10821e5c3bd92f3020624ac30e894519c608ec7cc8f9291f322d447c8cff80a609ec7444cfd89fa33e69568cf380320d94007836901120fca676c94d116a33361418ccc89e313c46454ccd916a3334674c051119d33364a688b519d21d5c666894699d322d44a68cc1127e109c0478ccd128e06ec05b877b10824d84a8a4ccd998224fc2fd8427011e333405b87750efa20244369251124e250c4a78cd38d2e130cab94ccf88622512666c1b3119d10c61b4836b086113ee27d8c8a9983184c6604cc992561b5c30e89449987251464588e499830d9c1b480a3083532f60ca818d02dd32de042817299630d9c1b48607083532be2dc86c8994b17cc1b293aa99231d6ca0f923b2a4932363038412991704f49d14c8786ca0d9c8a69155072a3c02642c8b504d62422639c27f04d222aa638c7370835318e0de830d26a53176081933f26d1315e34c83c5059d122625f8488826f04dc079816e98970704194816e8fa706dc8c487d328d130f69d08ddd04c5302e2b88c0a98730a5c3cc4c2f8c6618d42c792a0985713940d893229853173c2e88746983b) (ReplayFast.packedGroup 6 0x237432c88f308061d4c0db851308f20d9c1b580d1024a018448b833b0e0a22041a782df12521f044b181070a5220ec3f48887011a4f8c46147e9867625ac9d193e3024e230c04687688a53525429494e28e0b1d4c0db847906ce0da41b588431ac225ac9d184d3102e049c0ca873512b64bc4253810712c50d3e3a9847906ce0dac1a740d18ea606dc23c836706d60b94068834f8d723314347879c81a311e4440888310861fbc6b0834f05860c2c49c400181a21c1420180008e170d9c1b588fd0f8223da383c36706d61a343478d088da70c1c1ab40018cb200642ab86d30e0e049403082b70566089c00089512b560bf2369c74d0a46144c23c836706d20dac2728ccd118a23c430e93a309a606dc4718127032a065c39a86d10e6e0cdc20d84a711ce23a4083868d07a6237c092887905ca351a1e9c60119a100061b2836906d60f4c36886d90dae1b4c269893112d223ac46a831d0e1603948a6915f22d6000421f470788f20da41b581bd062e4ac49d3883d108e1b4436b88750fde134c48488d48e0b034432c850b01c61d3423c836506d2322c38384df12d223540db8a47062e21e417287e90fce21f443a83f10d72178c3958704948f322c26f874d024a01844878329189605cc0cb813b00ea0214498852f06220864523826b18ba259c65889548e0f038c3a684790e0e4ac42968061037606dc1948cb711491c1e645874d107a211c43a87ef0e0e06dc4848bd18f4a0182484c31710f224244b447079916235436b870706220c5c46680610276312a068c40301a203ec5e88c8b0e9a196400c8557190a137c4b488d5036e321c172812500c2243c1948c4b027624c410c82271f65321e23c836706d64d9cae9895d0f822482642c2b71fc12f46645874d0cb211e400c855706220c5c0928061044e312c09d8931119a1b5c26f81b71f6e14b411a90551079100e23c8467112d034632c852306d6236c2378403060e0abc5e884051fde3f4406883d30dae381491043d388f20f4c9d381b711892f463a6847906ce0da41b593a309a6065439a86d1094e0b3c1e988e911c2231447881070d1a0b7c0db953a88071d34291836706d20dac5e88fd91fae339c7ee8fe109ca333446293a309a606dc0938195032e1cd43688737094e106c474840311cd2f463a686590a4611e45e884050636231447581b70dae14b441e88750e0608ec7e44bd186d20dac30e93a3031632141868bd0990b238c18c8bd186ae01824a8c31b0622238a46dc89708f3236c254836506d611dc15d847892871d6c3a78970927f244413a896c91b724fc255893f11b6250a4a7c099083524fe27e88db127e257a4a6c3350676049448849478bf617f4486c95719822442280c50111cd236e27e84a91986236c25c84bd12dd236e2548cc311ae12dc46d4277851609dc48649438ab215342ab855312852516285850911e52436092890c928712e4469493f8966235a495c5fd12b1246e497861d12b9242636b874f0e0d23e634c82cc91cb01d465048cf8e9a221a45ac74d1181225e1b283671701223e183888e91270d54030488f86aa0d1c030488991fa0ddc47d4885842607e2427c297059a0b2c39a8bd08fb31cd4365479d92521f044b1477987e21de41fa452f89ba139426f8d568a53083c9f193df118610944ad44ef80f62cea030c529128e0d9c2778369183624fc20e8125121202443008d030a2601844a8833b06d610c4297879d128a239427081b10a5620ec404876908160ddc46789428f3b10c400c83650a1e0214442452f80c22544218894509de049c096813511ca24ac2878327286114a62778061268e2542277c019001e13bc0448529128e018499089508a5301844a8879d19da25142778075024a14bc8e8894d121222d404680190aae06ec2948d27016a13843ba88e50f72498c11382190fb11e7627780750a5e253445a8125121213744278d27128d13be277879d128e22d4030895100f64c8447244ef80c225443ce894709de2514092852f23a20da41b588891eba132c7b048898f3a251c42781250a5e47447b2484f80c2140c4a8479d8f3a22d4092852f129a14a40dd890909ba1d5c9ae925a8fb34dbc495479d916a14a40dd8125121214bc4a685fd23a23c9c2f18d0325d114be030895106ca0da42f983f500c2254400780190a5e1de628780888a5f01846528950890f17cc67941778d0e1c7a030c061090e1f644a3877911ca137426f8d1280c301842f187d9128e0d941b4852902ee22d2294c42f084a2534107893e890f1f644a3874d024a24243ce88b5011a06ec29788410ef614a403a848682ef05dc1fa479d82ee14a603085e31941121e64280b482ef1de404288e480c31f644a3874d0ef22394664812512120cec68280610f3a322c4a284df109e321c4a78d5512862224381888f10861f8c297852902ee121c26748898f3a1de4472836506d634ba427c74d0a260d941b58853109e210c44485290e0612a432c84768f3b1de468640618f3a25343ec8947041e01820c2c31103091e763bc88e50a161f644a3877911ca322c4a284df11261e74a0388968f3b0d9c1b484230f39225e3ec89470ef22394645894509be049448485fd04da4b92449c125121217f430b88b523a206ec21792e48fb31de495688e48ef33324092890906761de44a78c870e92)) (q (ReplayFast.packedGroup 6 0x94a32dc905011a02444568157123918fe34c82d08bff556c03045838b0601822d1c9152a0d160e19083548aff0c9438d452986d20dac48d451986ca0da41f98085255a230c21589708a270d9c1b5892f0f822462286c7350e35140603e8632890f121c495890a89ef0d9c1b485f90bf6104c47344b58e7a129a243c5fb0c02244a201c74d062e4ac496693b0880301f436a425180a222b2000c251090e00021e9c32b0e350d3e65d906685870d9c1b4894e84e32054438932c841f0cdc19d89068267025c121404d8c024ce201bc36719823e6c1384001800200dc09988ed009a13ec4b2404d800204cc46b896f006e23b4161896d01f625c41b2836906d6142c107847f12ae19641f9804d010a22f446b836906d601442108f1f09963c82026c6d70a2a1d246b4894d06ca0da41f983f1010a178c45e8703009a06cc58c88910f4201840938c4a8587185c0008133006e23b407d896d128e25c44b78749129a11e41b2836706d616942858d51191611fc26389650cb21f0428a86d70d6e1a3c4914133806e04cc128ce6b091d05663ba80b08297145c28a895c826704cca5f92ad114d04ce09992ad118904ce052820f0266140467c413386ce0144210813306ee3c4a099c479112e12fc95688e8806f000401b897101a313f49778cf8806f000401b88d712de052c45e81331222055c4ab80910c0203420abc36706d2306a099c14b117a1d240d5836706d20dac660812512ae0c6409985190fda1f943f3879b0fae21d40ab896d128e05644b2861d09e6134c49993a30e6a50fc0ca84a70d1a257a0acc4e30bce4ec20abc125063205241b4836b25f6085c05f935700ea24cc30e840525fa25920a5cd6908f20134068894712da083c4ab86011222049418c82e500a21eb2099c2e5298503463a481ab1ad225341b3836906d603444b284f32746134c09381950e6a1b44253914512bd03463a481ab1ad225341b3836b0a2a1b5c09681892932214c491868d1acd0136047808d121900de0a48019001e00dca5f8088806f0d941b484fd07e5000602680d1006e0004099814b024a018423c84e50e9a06c4296883b0fae055c4b4890f02b2038c12893591261094618e825112421f4c14782bc84a30c740f0c2970579056623c84e50e9a06c4296883d0f2e0564aad893082b30c4c951415788f213943a681b10a5a20f43cb836506d613cc23f93a301c6049c0c586d302ad052e23c84e50e9a06c4296883d0f2e0d941b4836b2a260b944b4861d09e624dc952847e826711e4272874d036214b442387ef107a21d436b812d0266018418c91ed17da2302099c133060e13943a68479036214b441e88750dae1c242f1812d11ca2302099c345024a04b436b847909ca1d340d8852d107a21d400c85570636089c4608709047a08dc814413186ce0dac48e87c112a503261b3836b1ab5013623c80d1006e13943a681b10a5a20f43cb80010262235436b812d009a22940648db50a1a0184183925881930c6c23c874d03620324460413186ca0da41b5861d09e6233423f83130256038c0ab40c980ea11e4272874d036214b441e887506ca0da40a58832809b139423c874d036214b441e8797165500de000836506d600dc06488c4806f00041b2836b006e03244784037836e03443a680010a46144c23c836506ce0da41b580370f1a1e3c40f883f292a14b426e847f01f61c1c666861d2746134c40b88e3032a1cd4473943f094e100425a88e8806f0344000803706ce0dac3e0852308f2131c44b4037806e0b7c0ac87f0806f06dc3a6847906ca0dac026847f09ba14b441f887d006e309c28588e0809b11e407180fb024604144704037836e1d34289847906b60d941b587cf006e013409881050d1e51a4a6f940502461ae40e880cb0abe08242c1803901c6007c90c847f0f0213743d480c5109214b46e681e1107617fca1f413186ca0dac47080c981f6142c23f404d8c7e196c35c40378f9e11e40db836506ce0dac01b8123020a238407d8fe5072a3f9a01bc479036e1d34289835b06ca0dac071801f08fe1374296883b108e00dc06480ef0f02031409882c3026a04cc0f088a3009a1d720f0c68f28d21be435c413186b60da41b5861d09ee238c45088e102623674a0240379052137400f847906d20dac96982c30c3a13dc471870711c250fc35e946917a65014128857f019600dc10481e101de1e243d842c388f20d941b3836b1242537c1d083ad22fd0346068894506d20dac161812d025625ac30e8938858711e446e81b712ee1d4c06884dd0a5a20fc43e87cf0f1e00041b2836706d60b0c07180e5252e0f4c24187c112520b7ca348c272aae168c1a7863d07420eb4333917f187e21c21e9c523098d0b0e23c81b70ea61374296883d0f2e20fc3c782c30246338416f83071252225c23482bd052e0c3c49c40d191ba0b0c4bb81b70002148c23c836506ce0dac23b847f01c603ec47980d1107e1e3c09182df270a24a2161c36706d6041c082879c81a31d4c0db851308f20d941b3836906d63584a4a896b05864e8c2698939102e049c0ca87350da20cdc4ad83f107e6129caec84230b0a258c4618975020e1a3497d83d3122d000623c836506d2196400088dd12ee1d4c068850b08060fcc04294e31186083caec895a880720fc43e834f05ca2f42068c00112ee) (q (ReplayFast.packedGroup 6 0x15342a986990d0209442df86c884a3094c00d93e300c206d400083670d3203fc1b2835b085217345dc957b0a5209444478ada8bff348c46f45cd8036094c07f93e300c206d41ad859f0a5311e421494ed108221a43ac80190aae08a49c58281233a18a418485fd120d0d6e9f180610eb224cc4a3814b06b6167c184828125ea475a1adc61706ca0d9cabd893f15b5094e00d800104a61a6434093e300c20d6c170896d195e23fa1adc1b706ce094c15f801b01fe11e400c855700c20b843ad835b12021c2c7cd9287009a23d411492fa86b706dc00086810d3232bc1b3836b0f8225843ad84790032155c1b482292716244c0268c1b12b1094e000836506ce0d6c03082d704a602da28cc5b91b090d6e9f1801a866b006c49182d705874f8c0304277ab7218fa128c479233a09d448389170db21d6423c919d04ea186c9918c63160e13744878c8b11bd052e1b38369083e10a460d895682630c248ce40c98b7203ac39e868c816f0b5c17088f6807f0d541568c5680374ad407f80010032006c09282d7016e00fc12840b7824a33041b3836b016e03240a581310f82023c161414b824a3304000891f12a61a649a6896104ee4b642cf957a816f04946608001016e22cc48c892d0d324d34210837716fe24d205bc125036a0cd4660820f123a22b40478421029609fc05b420f8002006401fc1e50c7e06749a2401b841e006c28c801901fe155c1158479112e000436285b906b60d941b3836906d6084c31f88f9031a0ac41ac91d11d723b5476d8ed31dae3b947578ea50c76159c01380630b9a1624066803e8a33000400d869906ca0d9c56d86c9056e31cc449420f841e0144455420f8036006407f85570456014410788bf04da145e1b28367215913c639b871a841f014408c800106ca0d9c2dc820f15b50aae1d69060841f000434c85b90d9203fc459888f056e0aec955401b803203fc2ab822b002a156400d83650aa60d9c15581fb041e01842788519116622ac10c85170a520b047fb83951ff114a61b2836720760e5481c451981fe083c03084f1002a154c0fd801b0ab20aac00780190a521e9402888df01121462294c0ff041e018427880150aa607ec00d85590556014400c85570456145c3d28019001e022410c88e30a3301ec74282c11d15145e75d82c11d5913c600c85570456003c48c8251115a24143d288e10112086403d8e86880b0e3c05b420f81fe083c000836506ce0b5c48c8251115a241432d814b105a10b4129cd850b7224920a5c1b5000211e43ba877b1082507c4918cd3123e145c0838769026a04ac49084f111c103fe2ff82d705c2094c07f88f7029622b4161890501a2248c3ad82510856533c8f5882c85870004660891d0586557449242c3915a06d423c87590516109c16189232bb221043bd8251016d0b0e45684270002334c48f825106ee2dfa0a5c36b06d218742ff82d701fe248428a82e111ee094c0da8335067e000400d801502ae24740a580970d72249416189230a36334c0e38115123e069c0839251024e4e5a161c5ff05ae03fc0ab891d05c223dc129814b0d7224940da86d2829723dc000836506ce24140a586671249052e0ab891d036a000423c814b1246334c48f810724a2202c41086bd2b45052e13a87590c02108c97694ed1076211c3dc87ef26d208d498640ff80021a6412985ff066a0dac1b4861d06ce30e414b865d01fe06540ce88f9256a07940a587051286146420d82c3080914660008c39032a0a5c00c85570d6d101623c895512ae221c473414b80021a642ff8253256a568c000829711f2079434c865d06ce0dac3e081b506d2187417584791286052c4878965009a14a20a5c0010d32197414b88f903ca30e40ca80ff06d60da430e83670f82052c0da8405122225c416188ed04d21c0a161c0190aae0b0a202c0010d3219744a18c3901fe06d419a836b06d2187423c88870e0e419c29684dd09be1464202470780020a5c47c81e51872065442387ef0032155c11382fd060e0c8c3d9826911bd1c1600086992b450b0e19182c28e070cd40968d408587089c17e42538bfe0b8416b800104a63304161808f123a23ec0f2829711f10b0e16185ff05ae22b43818923038e577c0004703858617fc16b81b505c2094c47b88ad0d722494660891d0da7107c3ac8a03108e1fbc4468d2311c11af600084790d161a5ca42891e8d73557400042c38bfe0b5c1708253000230e414b88f903ca56e445442538002196c34c82c30cba094a161c08b000200642ab836706d20234047890b18720a5c35c42538002196c34c808b0586094c65886d301221af447d46d3800223d435ec5b90d1b1a0436446678b7227d2129c65b0116000400c855706ce0da4129868d115630e414b86670d73065420d86b78e6e4c92346c0010cb61a640ab86672b462442333c0010d320244ad189568587000400c89171186024461c829712b6065416188f884a7196c00080190cce094c4898c39052e02440ca88f912b20b0e161873726920c12333c0010d32022c1a2847906ce0da48e888ab0a5e4a4c0488307116e31c432142538cb60dac1b4861d04a6243c26f8157090e242c211828108f24ac442088691a49094e04882750bfa0dac1b4861d000211e461c8297032a23e40ec815712aa137c958929310760c1c3dc82fd042e) (ReplayFast.packedGroup 6 0x126c941440b8e6e18d2161c1b1058510160d888b487b30a2c6a643a3836e280a1b5c31917090da62b5947a850b26ec1424367898228621b2c75b20cd04be050812e84871824121435b8dc255521a9c1bd0c5d0d3e28d87ae8217042c3af434b8eb651da1a4c4f32a590ce60349542866b182c1ec4043808635d2196c001256d0b165d18b9685871d3458342a789661afa080c1d102010a1e1a287dc850b17644d6427785ca2eaa13ac69d157d0136255804c84df1d343ef425589724eba129c42b2685094634e82a6849f06ac8c4424d85be4692120c2d72879062604c91f2826b1a3c082833b0a2a04d40c494990fa20934162422b831a0d5a107d07705da40ba0eec4fd098a14d20edc18f0a75055e1e282ca82971cd418e95ab060104961bb8809103e102c39794848247124c9c4410986020bf42ee865e81a31304a8440b79702034405b83a307223c4a07fc0010dce1bac8e740d1816e3c241cb8f0a816f0e7c1d883ab22f901862bb92ae80a706c40d781ad13d9006e08c811d1db900667599019072a405a00ac0151dee0e848a74015872a0e4c781400f83ce2f92000c51700020a04161800104da0a0c1408125115500061b3800f01fe000495a88db0036003c23c80150032155c1b2855306ce0da41b585b90d8a2494029910f1aaa13144b0896d02120ddc4ac8cc1122607ec807806108fe137405b861d044e259c820824901a2336c5e888ee81a3006c4928339001e11e4124824f19b6233c2c18974816f014c00092b5001e0d9400d80150aa616e41b3910f1aaa25841bb8959198207ec80789130032155c115904104924c52030c001256a16e446d84c512da014c007836508d203ec88a88ef1a961394218897480a7000495a85b90036249446d86c5001e1a9c23c836706d20dac6aa84c512c225b446c8691021206dc029911b224e447c53593310c76159c1d38827103e19943ca883b10e2048c29588151951014e00d8001256a16e44928d5512c2042446d88d9098a25b40078479072a0e3c0ee949112ea4f7c03040378eb60d3a00dc0b70036240446c800f0a9a0d942a983670b7e015401b8eea803702dc00d800106ce0dac3e0814b01a218fc9598cc100a503460ce8cb106ce0dac3e08053801e0d9c28b8053118e22a444480d080a7003c1b382851172229402988b6829702dc05f854d249104c61ca8c6a80a7015402940b78002094c05b40ff86ca29ca068c0511dd902de00d88d9036a003c23c836706d203444b6875b016e2564660891304d20d4c3f688430a62306c21588be816f107400d875b001e11e4833948f06120c54383893480a70ddc77640379dda0e4c779401b80020184092801b25660f1431f401b824a000403093e3006e006c62b403786ce0dac3e0800f000211e41b285b911b2258448988bf020e06cc046826b276a01443c88eeb1dda1dec202401b80021a64aee400f8036000400784cd11ad003e00780b701fe014c01b847906ca0da494984dd2b9103fe02983070612006c46680b70dc6003c000867b2b5d02de00d88dd00a606f401b847906ce0da418b919d252610ac20e852f09ca137c60d88e709f62552007c54d001e154c2df848e801f00041b283670a32003c2a685570bee00dc00d836506ce237446c85e7261d003e007801b11b217cc00085b918aa18c2007c479016e003c44b84c50001003e2168053006e11e41b2836701fe507c4208869001e178c312859f1b09003e052801906ca003c1b48778816f04c405b814b085222f205bc0b70263006c9a388a4816f02dc07fc01b11ad02de0008053006e11e400c8557037a46740988307062a02dc07f809719fa055c114867b0e32178c974927d09ed055e120930881ff11e4029875920ce211c3f781bd006e467418380010032155c11380ff26de1b8c2ff85fd0cf62a0497440ff80362332029c0530036236403093e3114a10b409288c901fe23345008895118a498446e40ff80a6006c46c806127c622942168125119202342fe80370b06477446e939b1189014e030801b27c62294092806101fe4acc00d88c9118e014c000803700360d64757818d03b618fc46540ff800200dc1b283670b722b6a01bc01b006e049403093e3114a09ac46440b78036229201bc037003609fc4524037803603fc01b88c704de232201bc0ff003600dc19688c7050e236201bc34501fe00dc1a58349003611e42ac854d0aae154c1b3836b118e234446b820d04160b5420e8a4f11960ddc05b40ff8002006c140826911b2557446440b78f82234a00dc0ff0a9a0d942a983671a8a03fc000825100360cb49f192b300c209dc05b40ff8036094407f93e300c20b5c12a8157066a24920abc0190aae083c1158335126a244c000815712b2334c4b0837727c601841b38269043240b212ac01b04a2071c9208617003600049f1806105ae09440ab8cd30a3611e44fe82550e561b44aaf891f123a196c083880d2909095600d93e300c2055c1b2836704aa242c13a90ac84ab006c12880ff27c601840da82d7083e055c30b84870eb20a041ad809104aa144c928881110121efc3f7886326d24c3411a862686b70a040ab8617090e241c184886f0bce4d1c48b43358002094e1b283670a31094623c801b01fe094c1288335036e10a49f1806105ae2464098c2810261094612986170002)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1184733863d1945030605e851b0a3e1cfc06087dd1bd211ac3668ad91c8903c607180bd086a10cc06080f1041204c426585250d0202f421a851b0a3e131c6268ad907423822292c0bd0a36147c39f87dd1bca11ac3668ad90f7904c605e80f103b2147410a8a3e818302f426e851b0a3e1cfc36484c708f502f626e81a50a36064c0cd851d0a42202c098846b08da221c29283ed07be05b405e80c10e661ce473a88691be2386465c84cb10551cce06084dd0336202c098846d032614941f6816d07be221c2528c7918fa31443998c808183202c098846d0a4a0f7c4438cf5018233da39cc4dd0336202c098846d032614941f6816d07be221c25281191b5236ac6558daf0e6705345724525901604c423685250e661ce464b4733910e202c098846d0a4a1d744198863104e33d439983e119ba08dc64f4863826231f439983e118be08dc6284827823236ac39983e11a6e08dc655475d8a4a202c098846d08d6218c39c86fb1b86046468747399a1604646df4525901604c4235873909ba1c5c443819308da115428d819b0a3a148473a816d010a0f84413875d0df614944fb8e3c904f04c426e819b101611b40c9851b0a3a39d40b683e1110e14845438a9f153210744134887901604c4236845508d6129426e87390a3e14847038cfb1b62320c08c888711121c5c543837715212226405813108da115467d8db1190604640c984dd034a066c1f6816d197e02f4718814d015225e2443c80b026211b422a8cfb1b62320c08c846b1ca6064c26e851b0336147437886fb1cea346c7274833901604c4235873909ba178c38b846d094a147c28e85210996306461683771c2e33c431d8ca91036222a060c4cb0262064c1f681a50a36147429080c113ed09c61388ca88ebb04c41f0880b08d6129428d851d0a42385c71f8e2f09960ffc4fb8c15010a139457246659006205463d41318eba03ec405846f0262380c6d384dd0e72068428d819303361cfc28e883305620ad41688d211b2a0d5c38d8dc706020b0437f89c717761384564413190161d74237866511121d740988833805e084c92741318cca20cc098880b0eba116433288870dfe159c15883951906319c99682c110e2031414948878eba199415a839518dd04c609886648fe748743f980c50196221a3aec75d09ba220c23f8665110a22341ca8c52911b04c46dd888d01960e54633488d911e22343c087f301da487408c8c9a911f319c6cf8119091522360628889110f18f444393f091130e5464d48878ace487424587f505be519a3aec4dd110611fc6dd866506be14742908da719de380c6ca81d1019618f44428c750076046471d80ed05d61e043c4875d10ee01644458dfd2a0a379402e80631966161469f4885910a009c0108c52910b33bc00f8c749107220c405466590161994441c6c51cae202a332c4a51bc636a426e8e170ace220c23f8cf11b7648746cb87f30fea032c31e80c510c2122c9f882df0cc9220e2b3880b094a11647038883244a1fd443082b5265a1bfc6e44883894a008463c48798b222212405c4a50a36147c43c8ad9101638223f2c51b0a421f9243ecad91b6521e639f958a90eb0d1c6e8486f810a323a3efc1a50342064c0cd87de87230e4464483951bd90e461cf839118e921a626e87392b49218e64d86fb192d214e2c885be90670e5462c480d901a379c1ca8c809057053451548278996386240fc5d50e2617da408c27b04ce2722406c38f073631d2405c80b19120e5c640480b873e0e6c7194005aac200142074809875a380a403c9a313361fc626f899c8fd316942d38aae8fcf158401392248fcb37c46bb47df9912340408c8db28fbb0eb421a47d3983e108450b47bfa6ee35ea3dece21099639123ddc19306b11cae0de872a8cf3142433c928e82b306cc0ac47b98e7a183c30581830d950c369828a23061a2892115c1e5273e074c0ea810b0a5e1a420a5c14b04560b3a3d8c5ed0be2126a3d7c51d00fa19ec37087170e8e1eb62f785f50c5d03ae07585b90e4614623d0c33d0c991e760af91fa8f230464224478da58a51023c3c0cd08791de603d93bc835b06b403d92d6816b06ec05a470589c61c123b4c7972a611d7e10c87bd26b11d662b485f68e5f011c6ec472b850221ba1e9c68707a51c2e09c816c8e1301c42ef82268e0f028400e41e186460782382c12d25a620aca614703a8ae105caa4443f819a10fa369cf3123220e9c8db404b8b22163c025801c8d7f05e41c246bd9582289456e94b915c11876a1783e50c390566047810700a204940ac46b989d612fc29b818d27711ade0d9805124ba249a243c591090d1a562ee849a8b27164ca8040018002302a33bc0010ced1a4600093a48d1f000444d41838002060a21dc0010875199e0008806828b00040a2417b800205ea09cc0010271197600087868cb700043dd462f80021a52314c0012a4d189e000933a8c3700048e7460180024a722ffc00128b51736000927a8b070004580457780022e0a2adc0011a9115660008e6e8aaf00046fb4553800250aa2a6c001282914be00092788a5300048f1451980022c4228bc0011139145600092548a27000492344fb8002490a27bc00123cd133600091e8803b000400e449b8002156a247d5192935121e00092110bba060a23cc4c10d950d360da834c8863) (ReplayFast.packedGroup 6 0x1d4e9e082270d76153c31985be8e8f15643194743a85e123239fc3190e731ce46118429183d01365b78be7009a2fc239cc41f083a3112399c41f15cd1cbe2598c328db719e419946cd96ea10844e146958fa619962158f3281ff0cfc07f81a4800b4224002908c8c9f03340a680230cca1e0407746418c7632a2002c5630b920d84265863b109a151440288190009164e19e84368287050c267c13f003912ee4e384b72515127630395da87730ddc99987fb07710d96457842108562cb219bc49d26f10bce9bf90ac85e348241f38682855f10a41b24037897210ac01b414b86124b0a080c1010852107c4d78835165904065a089b1083a20d459740e798ae0abc2c940e5852e0c740a5403d8db606c425d9417107620a44228361025a133c41e87970fae20fc3e783370ea6338c67082f305e2190402e80e701ca0404a20889f103a00f43e5940505251936096874b0636138c9d8931725a5191e10e814326b609822e5c56928fd016e2e5917108da442c02d8fe2808b011402081a0899318ec3c3405b80b63c1221fc023029a486202dc6470f021e143c188150ee61db4235845508ca45ec8b69175019a18ec21f843d19521324241916107c245a47c580a900b6350c82c901f0bbe01c42469389278e089a323c01f0232115407680cd22d9172e78283b122d116ae30391f3082e554a2c9c6990d91160619e8c57090a10d434a4027804e1e822b0c0270e5d121e01384868a4b009c2c94521804e30a2069c02701a5035601380d4880f009c203417f804e05fa28fc0272a79147601394fe8a37009c4e04515804e1932288c0270c8d12b60139502894b009c82d4485804e557a224c0271b7110de0138f14886b009c32740dd804e03721d4c02726d50e46013928c8667009c28a4209804e48420e7c0272435069e0139234834b009c3a341a1804e069a0cdc62f0d95064e20b937a81b3009c397838880b7007c054805a817b1624424402781b202f463580270a22146c28f873f0326131c23286c91b4e12941ca8da8832706940d0851b0a3e064c0cd873f0d9621f205ec0d9004e144439f8209066611942298469110a10d436484a5017a082c6c683a904161a9c6b5820b0ace1e446bd40bd8666036439f84350d9212943538391004e14442348465110a114c0e7851f0a4228f451d80bd06ee33c47038de30ace112221ace5706650e460138511066611a42328209023210d42d54333839e036439f86cb072210dc19987de886f0e4439f80d90d9608240e781a103261cfc1ac8d8110fe082c1678a39055a21d21c8c39101b2073c104873f0d96146c28f86b10d56082c6c643918e7e03643658209039e068428f81930a3a0ccc1c88a8f148a082c102843706b22a2c43f84850f7e0b3a21bc209039e1cfc06c86cb06660e44522820b1b010e4608f87de866706840c9873f05620ad43b142098a36147c10484c701b2326c013851108a6320c31d846518ea159c23488850d4e3842104c73f01b21b2c64d8c890d62073c28f851b0d5606840c9835918ca21fc0ff82cf10960a3c156843718de12141a38bf2839f036428d851f0e7e0ccc0e786cb0411073e0e78333004e144423284a5101a31e2199c1cf004e1444199839108ca11a421ac4a5075333c41ca8cee8723073c01385110752047c3ef847307210ea63dd873f039e084c06c86cb034a1d0c131819307510cce0e78213034a1d0c131873f0f7603640c9811906661b2c1d4c3a9018621421d4c51b0a3e2b646c043338232073c10981a50e86098c3dd851b0a3e131c06c873f195e172c7a887e4839f03640138511086a073c66586af08ca0cca0e7c1cf086a0e849ba8760839f10d42c080d903fa326c2af8c650752319c31e81cf0c3e32021d4c3a918ca10d43b080d90e7e1b243dd851f0a420ab4637834717d20ddc5f943a9886a036464d855f0b0216ac0fe80270a2207341d48c67086e0ab41b1863b18de328c0e7887110ee21243c485e51bb6325c1f78c50875318f416093f123ee328a199c8091935036606c88830869036601385110752119c238833301b10ea6013851108ce0eb41d48c8888c32bbc24d43ab8bda18ca1c8c4a507220eac70444378a3e1474633937719050eae1998435094a31e41d58de286670ea469940f18ae2207a06cc0270a22119c2388dec8183261c4c284ad131502f664d8e03072a385a013c02701e2146c28f84c7004e03c405e84350a36147c06c4027818202f421b8027023a1f7c28d80bd0e7e0ccc3648e4a8667341c05e84370182009c08e87de804f02f421b84dd0a3e147419984610902215c06382b7004d118628d851f08c2131a013c0bd086a0ccc6d387e70ff21e2c0138c931b45118605e873f0d190cce05e851b0a3e1cfc23080bd034a068428d851f0326066c39f86cd10f9036656c94488183030405e851b0a3e1cfc06c8c75066611862359454866702f428d851f0e7e1b34104cad9191104c6199887681b302f406c80270b55036605e80d906da137428d851f0e7e04c436484c7090104c605e85ab086a158491287f90f16000c0a782b31a520adc6c840c1817a03042d540f1817a1cfca3286c8818302f439f80e301e203040988c770d9104c607180f1018236ec0c981a1003e02f421a81a50a36147c0cd84c715b2366c6d980cb01da0eb43c48ded10ee)) (q (ReplayFast.packedGroup 6 0xa8e075863705450e4e8d491871e220e4c78d42a3a4b203ac00089150a3601fc43782a303d6213415888df11592136a79823b117e228444f834711c50a8e0e982a31067160c453829d1159146e0ea945327125524024921f0d4617343058c990532160a075c1d9189e08b400081d307da4f0c07583e706aa323c155945327125524024851b0c0e063c45140eb83aa03ac41942ab9d8221341558ec2909b0e4c1ca8ec881d70054075805e9067213400a416f914636140c486f4802b0fb41f38189110d000610a8001002a05bc47588b310d2016c11e8f8907420ed47c08f85271211ac23684c1106521a6000801502de1f0e4759177047a21a47c4416f8002005411d82391d4205bc7d447a19d424fe47d4416f87663e8200ac0010c6e079c0ea88951d02160c0e9816f0f424c2496e8261011255240c7813707d600523d0c1e703aa22540f4816f04ae191c8ed825723e655240e1c1c31e06226477d41c38386455c1cd91668387226448e416f800208b411d816f20de4b74765954929d505be11d81e703aa2254740858303d200040e982570c8e476c3d083eb01ea47ccaa488bf068e1f0c09c808502de070c8de47c3a3f64f8c3e182ef233d000600081d5112a18d244cc39907663be244bd1091dd20ecc881488385623ca243ac62f0d911e860ea81e904ae079c323889523b6228a000c1d5112a074c46e861d000207969ef835711a62262000c61d03ca07a444181d300024c2496e8261115623540cb832d118623043d080f5112e3f6c08c88da802b005443a9148800318740f381e903aa095c4698647000213ec8ed891907d21c6a48ec3a122a5246ea8f8f7292331874451d1f3110d220e0e988a311061e7c1318691123223a2441ce8103a607a40f388830b064c2413080891233063c1f78136922f025c13182dd0a5e075c00593451c6e2bba489c23120ad24460798552920324040798690921f3f5477a811b227523fe32f85dd11fd243688691090d5a4412485c9090506301c1888bca9213276c18889f2920f09fc1358b5b06222dca482ce3728b924061318691031e4fb247fc5832822088a47ec99f13c2284c50d826f138923ee02f8263013e097c03685831106042c46088b291ef3c141188ebe91eb4134118915091e70c0c375846091e33acc806811f203523be7568ff502323eaa476c2630d2206740369327045123ae782823d1d1d23a6015920091cf275416b89ee90fb0d1c43e828311c52396a4088a491c72b7c18d830f180e2f2c37188a491c33d0411e901e91bf01a4084822280cf019c04448af915e414a46ec2630d22065c12f88d30de60a7473e461d8c22187246dcebf045e3a3a456c2fd114f229c1408ab6906720cc456817091b32f341888c0891af547c0568e9f0d5e3a8a46ac8d50c3a0984469850f233523560cb818f0c5205aa469c5751c4d191e32388c90b05234643e827f04d62dcc18d8ab4919f03ac02f86349107232c2c1487d910621f2459c8b3047608e47bd483390663e22466c8570bed225e1168239068e3d3c7a6861f112d22ae455822d04723d12465ce39119304fc44848c391860a044a448c7823e04647f848c59d4e047477f48c393060a0c53b48c180f20a0c4bf48bfa26644941cd8ef4917b04647ef48b990a222de4bf82e505be09ac5a742c783b2313c21a82c70a42126a45ac2a101c122ce7b6823d221522be1178f84915b3a3c08c8f3a91573db4117903e91533afc08c8fb28a371a8c089851b0a99226e03c82811135229e44b826d114d225e44b8ade914f2d6c1878ab4913720a4136889a914b19ec38c48a385ba2252450cc3502323faa44fc63729e601e444ec28104da474c5b8889b85be2d3a44bc31b061e301c93f8bca912b017c391852e91270b7c510830f1e2d224610f846183aa1182447c1f9027213dc0d0488d832e063c0b748898e6a1b22443d5491b0905760b0815d034122160c7813691070c5c608479f812e1e7a43ec997063627ca426c2dd00be173c426461d8e7a0b7402f85cf2b3619dc36445df80d2177c8ed861d07b50da639b83690e3500061a185110001090612089d490eb455c1d68ef890d30eb47bf48639be221768a98efb072a452a3cfc79f04c617d402f852f0cd650a242bc62f06651d969df87651fd9064e1f38192909b566c2ca86772851212e288849a909318dc64748278c5a4f042ea86f300de209a422d5d50aad20fe316882690671abc7c642a38cbe01a42a782a30445207675f9259103a414a294c529060520ae0c1837890532dc41368c04904f16bc2b483a909350a8e00e81fb027e0a8c084481d823e53ca40cd54d2b991c0637d8701215520369f18330901713ec38b48098bf62f22402c33f053a146c00e47fb8a3218ca3fcc70f086d0b6616c91d88fcf1a0433a87e5297616ea3f2c5af0f611f2e21487ca8fbf10ec26946bd8e7a18ca05cc2870d7901e603c8bc301711f765fa8a548fa72fa416b8bb285b30b643e989fb15891f4ea7082e5083e29723e7c63f05a216342dd47cb883a2ec23dfc73b09b11ef625f85348e871d0c8ed47bb8b721e860ee8df08f1728dc29742d985be0b6442e47878e821b2a3c2c6972ae91dce1af8363217900168438ffb212a07342c480048ec7060c0cd4005a12e00148484761a1d21bec877475d80fa0cc21d5c6030755) (q (ReplayFast.packedGroup 6 0xcde19b93a10476079400092690b120e4c924854705ba1bd413143378476079400092690b120e4c924834723c24e242a495371a31079600092692592465c00581e527820cdc000919703ca002c9e092c924d208b411c8e871e920e9c7a641e583ca00048cb800924d20d0c31483550c9219149d09283071f21743268ef9071e3bda326c39b074e4522324c239000207943148343277e465c00492c924d219149d0825f24061bcc94185d5032e213c57780bb0c3621fa322d3bf232e00bc2ba929b254e164434c82c7090a0ccc29080ff057a10ec32486ee8c53079400092c90aea16fc2c880bf0ec90796000919700164b2493481e5278222641168239113d07960f2858b8c1218d20f2c00103ca4dc492c947883cb00042ba861d03ca57347f64589847608e43d04347838608b411d906f20be0e949b942a3845a08eca6641bf969e09ac4e6405b8b72017c319401985be29d2000c05b000216e402f80190c65031e575841d15f101b618d8a7a80b7016c2948001003206fc45991d500b6084c0e993a106aa162c47d834711d601b439e860d04b6060c36580c727ad091e1ca82a2818f37c41cd84c329d20a8a036c0190002084c0df81d300b6475445983550b160d1c47081cd11d600e447d93a10686091c0fe82630d2201b437a80c711920a8c8ed822911860d7c1cf85890bba013c06a87271f0a01748ae458b8a9e162c2d888ed11810d1e0008019037e22cc1a3821306aa016c0e981d511f6141443e89010a5e4a7c485450589f622920dfc05b0a52016c00c80010426074c0ea948911d219142dd81bf0a0a1834297844f0306097419686290c8f0a8415e450591d24e841318691031e1bd409b83eb0a0a218a322c58b04c61a440c7850b026d06fe11d88e929124e840df844f04ba1bd432241bf837e23a2227c60d0a5e0bc694f8228837f4e841318691031e1bd409b83eb0a0a463202dc0bf037e0064000805b0a9e163c32f864505e2113c47b4645845a08ec8318ecb089f0e6c9b942f1910e413a02dc2f1037e496400c805b2b26113a02dc8f720924dcc1d388f500b608c4a79881d08da22a2227c00111fe245417881d50b7649640df865f11be177415880d5121a53cc462811f1179112620382bc85e349640df891505e21cdcac9830310de229a178c00111fe08ec0ea85bb037e496400c82f107d60f8404286db03ba1a040c4844911c60bbc13691c123761bfc5b9444984d20a0418a8aba85e308ec116801905e2417c76583a720d10bc600088ff122a56e411d9259037e006432f88930bba112406a88a5291a1b4ca7984b9149a0c5418d8c02837f000410981d527421b54a3a873d0e6e017c308860d0a5e060c36581bf1a3202fa151d159047a3e02128d151047a3dfa0dfc0970c8e224414f81950cae003c24983848033000410981d5003206fc12885b90c5a0d542d782a3104e22c417888bf066e1f942f987e7086a0af42368851097a22ba19bc8db113641441d3822f1f050bc60df800104a20d54109862d0b5e2134151c1d32396480c348806d119509460df85290002084c0e981d511ba1cf402f959b285a14241b441bf803202fa05dce8d1ede0e547b8403580fa566a00cc00107da06fc01a82a306aa084c31685af10660cdc9e190510b7222c42cf81d30fca0fbc2f980190022022413a92ad12fe212470a885104d619145a7401980020cdc458821303a6006404082511171006619b808919320e2400c885d049222c4178818d0a76214417280ba85e351bc4bf8cc708422d9a01ac0010c9a23fc2d7862d0b72084c3cf93c324b206fc1f681d300fe1f941f383ef05e209d428a84350a224bbc01a844f071202da01ad5b9006a2f941c2848320a20cdc42488d10f0a405c8a58249017523467598ee71e0e3bf4422c2c12a551e161d3802122b645948b1933521f90cde8818ee9074e4402023c047066d193600088ff03aa084cadc87cf122a49643cf83e7278606fc1f685e300fe0fbc04288d1016e53cc2c788f12a42241c4228385119a1e142e885ef08661364486881d049219341408a948c9b2dbc55a8b6b0c9a2dca486d1031dd20ec488249078f720622468c1d511a216c436188f291ff06440d180c291e7148446ac5f700fa2332468c2132a42163ca5d8be5268e160c343922301ea11fa0dfc001042606fc151862d06aa16bc419884d8fca17cc468929f109920ce0e994892396232c34842a38002084c0e981d5054614a61aa8c8e85472374474873d00be566c2878369285906fe00081bf04261e7c9e189150b5e14a42dc9259045a0fb40e9807f0fca02142f9827510660d1c15148339d7a410c1d39040889f160c22784c6837f0004109879f278649640e995b9122a20cc0088013012a012c06188f3037e229a419c001122a084c3cf93c324b201fc0428832919f11941fb48bf995a08bc69c48ad95be0c3c5e548ab921a22ac8bc86b122dd22ae35786b522e521261348cc701d72d5c16b8a548003000442480eb017d226646d8899075a226a44fce871e920eb47a7489b9efe08bc82648999f1208bc82b489380d223fa443c23122b1070e47b88f522ee0eb448940eb81d600040e1851b8a360852434c89b29e52136483890904d20c244dc484983aa0d544678c8e85474a2c66b889306362b02075c215000203ac15183551091) (ReplayFast.packedGroup 6 0x506c0fcd2690b1105fe32281a482eb01040fc40e786b2063c12e82610b2a183441540e582fe162c00082c901ce017c318800102fe0b2407382f702ea085c04494a106560ca4a9794b7072609ec13e898901ca48bca9440e5849e20ec3eb80e526ae27821c9d22f07250b260bf82f70b16022400092690a660b242ccc78d18da0eb43114533a3c20c744e78359031e30f2282c05113610e4e3e187932a5e000418394b7049e20ec3eb831d26ae4fac14189a885ef000404482f727c605fe0bf858b0c6d0bde58b92490646141216ec69917710b2611e9269072505fe0448fed02fe02fc7f68d19010615240eb41838c2214ca0bfc0010646162c000821f05ee0be416482dd0c5e05fc0c186c885bb02247f6809700be166400481d685930d0c16e81a50fa2121435180891fda0d0c04b82dd04c60b240d0808924d2000415a8fed017e02247f681c717ee000418380751b0a4aec973879f04f209f45ff901318091e7e00083070f3e1f9c14091d3114228e23f3ca43167a2ab4a418b468fa302247f6809705ba098c8f0857b1b0916661a181a504c619142cc81f88f8725ec1418a428f3b1e744bd47a18c120d0c31781a48f3f2a84592479d85ae269a2c5c0010112465c0058e39064a162c4694793935e0a0c5a0478d9f1e3e441d08e908f0b17443a9c6e709351a7e0bc869f09351c9e5eb932284b3335c60440898b160222120c585064647ea00ccba7003230020dbc1b7130508e628a847e8163412c1189146811302c4044825900020ad415681d503a61e9444a82b704564c2412f826103b207a40cb819d065a038412086cf047211542c4c2ab04620e4a299c05f0c1a05c633b8378811302c412c8001056a0ab40ea81d3112a0adc115930904be09840f4818f01360cb4044835904c2065c0b8819d01c2097c0ec93090002162412083311772114c947417185520c140b1c6eb093502c600080b106520004058831d245e4f8c0e991fb056e0ad412c85330d9e058c393823d0db605c49ce8df112351c9e367872702e21cc64638eab023a3cc2393d1c910c91b6e93a8e83023a3a6a299c00101620c748ed93e303a647ec12c88cf0a6518ae50e8bd704a114ce00080b1063a476c9f181d323f609641fa42218fe63a42058c0b1045607540e98259042a07a427d822100020cbc8fd832523b60adc15a85890e2e119429945898d9e23040b14221800208540f480b1064a476c0ea889504b20d0c11089030db64d1c05f8455042a079c0ea88951d02160c9ce84452a922b645be45338a120fe2110c1d503d213ec0f382b703a60ab415a83430db614249a3928f08f6195c263849b0442160c266891501c1144e284928e82c7058c0b883a3847608f4487423ba4ea3a320b1cf7d02c608f439341639eea1ab47bc40db81c2160a058c00104560adc0ea8895042a07640f481e704ae02c406d82410d9e130423293891b0903760b185330395036e0ea82ad056a1e140ea82ad056a3a040b487530b060cc410f95b90eca126a058c23b000208540ec822b056e096412080b10e62036c19191db07ed02c600082b7045608ec10a81d90482230c2c4825703ce075444a81d3056a09641a1830700ea3a0419c91fb0f3a160c19180dd0a26476c9ff938923ea1cc41518df10ca60d2c1d181b7114220ec42088e717aa1f5c3bd827f00a202c43158bca8477000410a825703ce07a40ea82ad056a08ec3c2ce3716ba4fdc198821f043a126c2c187658896038211dc21503ce07a40ea88951d0208ec2c1475385ee1d4a11dc001055a0ad411d475382b60cc22c4c58904fe0a0450d40db84ae079c0f482b703aa0ab41a183310396087c10e82f705f2068424d862f0b06036c32b4727a39244ea30ecef1225e0e6c890423b8686021448a95b90662038410f823a84b30964326861d0d4320c4130464da7be234a08dc64d0d4249bc08d822f1d191bce74e822f1d8d1b4e7da822f1e7d1a86822822f1ee9193679c822f1f61096600082b50aea0ab40e98895056e08ac46e81d904b24b7498482612a92065c0ce832d0482038436784551b0909660e98575112a23740f481d90456096432682408ca73bbc89883a12239193600088d3064a161405f4649860a0c94a5146458d421a7424d46299342278c50a87e11439030661882831c4a03022edc5db034916264f98283180d0a8e4b98281054514162a48d18858b2a6c1628c42866f18f43c64241904a230c46084bd04820cdca6a9405020a27bc3e887932769121e379825e868f175424d4337939a0a0c5d442a3850627b212cc3430baa0964466424180020c1c13f82810481094650e8a1518562682123c9d5131253f4509406f85ee01bc71c423b8a2a126a11cc197033a0cb45df924c83cb152c71383f3064a476a0e1c70f0349000600081e50472070c2b7924f2492002c3a991d4838708e40f2800124d2091c0e1823b0f85091e11c81e5000249a415185890477197c2a4924884730794000926906860cdc2b7924f249200248ea83470c12121c9d092830472094412388ea8473000419b856f249207941a191d5068e1824243924f00124e849419269047608e47c98f991d41121e927802f0ade4a6c9538591090e1a642428505057a03fc2ee843b0ca61bba1a3c001066e15bc92485bf0b22245c1aa8fec866f0cdc000926926c5)))) (q (q (ReplayFast.packedGroup 6 0x2aea1e1c6db047a1cc20b1c3050dce058a007d3e3001d07e60fc8a5086b7144428a847c84db175440f819a801f003c05f42278ad25484a5d870f0a39003e0078001008a15a41e1826d173617dc1a1870f086e2354113426d8786003c0228569044e16c413686c311fe23ca136c00f008a089c2d885690786000401a82ad056e4f0c3c388cd010a17bc48a86490661089e1e1800f008a00042b485bb29761c3c47f851c81a30ce406a404d842652242c1400f817e034403f8083009a011400082b70ade084c156822704da1b54007852e85030f1c27284df15e1003e04b94e92b72003c51b426d810a23fc48a866d0e6e56543ae422781a20134a5f84c681a303440228001056e084c11386d504d31cf43654227878653cc00080d1056a52341408b7b04d21ee4113883484d309b42148268844f011406885b70b6201341c2862303120f3c31740d180be01341e180450ade084c36a807f0106011440985bb044e1634313886901a20d6a026d3cf00990a0614094f2809b013405f46218d4615da026c62109820132336c5b70d8616c419980d5066218c637386eb0d1d013631084bf0c42017c25483c3010601fc2668075008a000448a8631009a1b5498481e703d200742dd92230a92346417a80f501c118c6a6d840909e647f419846218c421a5c311c001056e1b2a310c08300fe01141e184cd0c3e15bc2dd461f8b1e551a0d3c33f034a069c3a941fb8f0a073c33386a303f6087c97d461d81ea00722ccce791bbe51022cac08527861f942f9880d0b171b9c18243c3800201142dc805f017e18cc47f95b9078653d42c543c391fe0fb42d780b707ce1a0c1c287e50a2a0f0a2c5c3ed056a0adc2dc84c70b16124c1f7847e8b1716e4263851f0fc902ee05d823d22323bd41ca91248b130ab415a858324460382299c8b1096e091a28dc4b7097229e2264cfd322563dcc894864f225d12967e9912b226a444490e92d50991100e29085f684d31074177826916ed0a0625c826d996a0a041368b6c87272e3455e8b950fc22d8a155c5dd05550d6e8228231227507e616f8b528307344423f404d80020c1c0fc818304d2013218fd1fb00d20c7c111434b90a222dc45842f98bea17bc3224045808a18dc1a5857105f20114336817a86970be402285f10bda21d217cc05f0c6a011217bc9b7138652e44be42c9a43e4e22155c2f904490a0e332842b13ee107426f840313cd09f61e891f2848f556413f954082df18dc05f8915278617cc20586711019039e07389e104d62d82073c28304da26e2072d51705910226a57828304da2722022c04500020ca4022800106560222060d49d050609b44be40898112091c072804500020c74156922f056e05bc01f921f091e030426382c50bc608f40738fa50d5e3e9a0b7c089048e4dc40228215245e000418e80e528a6208c0b787b509520b1411e82311e9505be044824726e2011410a8001063a208c0ec922f03aa0394247827d055605bc000804501120adc917831d01ca187c47e92730156235a13ec48f00be514c0ec94bb0bee07ec2e98041083609f2164c9d504d62d52162c001060e0b1447e826b17162e4c55d82c316c10b160008307050609b44c889c913720b0c4e142ab855618847d442ab845e08f483740e5808a0004194824709d201940358001008a03940448247056e48bc156803f243e017c24780c123e6131c6f8906a81cb0394000824701124dc4022832909d20f849178215056e004403281d90d5207ec8f992bd091e09f66f8816e848f4f8c022418397162aec5c38b912906294a072c04500020cac04480e526e200040158045065247ec27482150022514c0fd94bb0b1105be0b7824704d62e2c5aa94fd14a505be141826d138625f4a7e89b681cb0114000807f01120c7411181c5067a56e448a80c31ade02541558215259257342a383890b11033e10c8749137901160448c8f017e022464794790002011401582b7019e03941f6807f07d64a3c2bb40e5811251e428d8d84819f000415b804500ea02246479479019e0fb4437934707d60f8403e8915251e06241ad82151772076413e40cf811251e41558214809b20a40c184b717fd01160448c8f28f2000401582ad056a08540b78045243e07ac9c48d8500fe0fac3008915003a1e64a7980e1058a4bbc22a80cf16f9011604494790002323c10a81d9189e05bc15a82ad005601d4a2982ab07c221bc03f83eb2b722454198804d008a030c00e80e501c21114182845516fa49b4068d48d15b1013604494f3058a00041989311191e51e410a9453183656e40ec81a9038e09f406882c90d360d2c808804c8593000419893110112323c60d865305de09a430e8b931576138c5c342c59142474a13ec08929e621a413e889d019d0aae04494531b0909f6000830703f20b140c1826929de2dda0fcc001060e0a0413681f910522db464a8b6a82df0fb43bf94bb07ce05ba127c05f0349085e9378231121d07e6140826d1569060e0008307279a20a2072d451031e0392073cf75047a44ea072d5530a9e1292044c0e700020cac0fc80e701ca02247f681832611039e07381f981ca4b748e59549011207e493492c9055608bc2cc40e781ca085c12781f904be039c02f41f981ca4b74044954903f1093e10b80e50efe1a8210bc0e501123fb498494750efe) (ReplayFast.packedGroup 6 0x12f406885af007e18b42b4859f00020c1ca26806f0baa4f049aa955305561c2424d8011002e069c8f985110a2a05e4345869d04ee0d2c08a81a101ba11fc1b685f301ce09ac0288b4f16ce0ee45b440e793d2279c4f98749054d034602285af00020ad4003804d007e011406886d302361b6c08c822f1d89034631685690baa4f04aa98709093600448f985110a2a4a0c05b80af87d211ea026c04524960004007803f008a02bc0228001007e013492582b501770fbc1f6862d0fca016e19e80270a2211fa026c03f07da01341f7805b032219f429d800f008a2c142dc8341069606fc051c3a718d1016e022800f160a16bc01f93c3009a18b400080bb01a2028c02d8c99194d03460078045160a16e4026803f00020fbc9e180bb0a76131c123862d0b5e12a42b485e301a20f9c2f987b108260a0c21d817881a3003c0df8b04817716bc316818b02be188c2f987b1066210d4182405b87da16bc2dc83ef0c5a15a402d853b098e12542498521109611fa02dc5af0c5a063c0af862307ce1ec48f986be809b013401f83ed008a016c1f3862d016e163c6178359031a063c8f983850f62009c3d5404d800200fc022805b0c5a16bc1f6804d07de0ae423b80270f6102c62f6803e81470364a499282809b011401f862d00b60fb42d7833d0099016e007805b007e01143168b051d020fb405b95390146064c96e405b80020114007803f00b602be109802b0482472a02dc001008a003c01f862d07da02dc02d8ca700223264941405b808a16e401f83ef0a6a0edc00383ed0b5e18b4026c35b0f6100fe02d80b1009a000402280af249e0d6418e803f0016063c95393448163013402285c3227202ba02dc0bb015e003c0268fed0c1202c41a1805b008a00049278231055a002c07380d5254e550c3cc819d25bd02ee000804d008a0ab42b79269001e3fb4057805b0b824a6c2c6858f01a221fc05d40af80b601340078001060e2c140b487a5046248bc18e832b095209bc13d8267102226444dc89c3058604ac3a684e5047a02ba137c00f00020c1ca9a826f04d62c245538b0309ca01ec2158cd484df003c4d2898f135209bc4d7424faa7e1704333858f0b26499ca6d84a682d3003c0b4827b04ce25f210bc051136505a60078a3504d625ea068d3b7240502c6058827f04f628e2058c00f130609e44bd405b808a492c026c045009a16dc05880010426034402d8359031e098c39e87370a5e085c362816908aa0ab432b4169808a02c41098359031e0974a278045009a1b1405882130b6e0d640c782630a5e1cdc39e825d00020bd40b48656842f02c4022804d0b6e084c02d8359031e098c30685b10ec5016e00780b1008a01342db80010426034402d88c30462039c29787370d861b141568657001e016c461823108aa05a622983fa81cf0d0c131825f01aa026caa140d1816200040228213274201342db82b500b6003ca4482b7005623a407382ad02d20c8c46189cf042e1e2c1a180d104bd085e00794211be20a8c25c8b7a809b0004058805f008a084c12f82630136027c12793a125060674a45804d245e15bc15a821700b6003c40987cf0452230417a80bb08aa036a127c04d245e085c02d800f118608c61e18000842f016c0078001008a02c402f821311d2097c19188131a31013600080b1008a084c026805f04c6026c12f805b063a204c11440e7865223a2026c001056a02c402d800f118601341d180b100be01141098263013e026c0ce800129161622026c00f008a000415a805f0426098c04d825f2a86027c0ce948b068600ac474804d055a0c8c08580e11a32093c28a854f2a8a1a92058c05b001e323c91780b100b6003c64780e70181055e25480888163016c0078c8f016201142db87a5001e000415b84e9162e022403584a90d961f6439e85e10c5d02c602d800f018202c464780e780020ad41d184a9065202260078c8f00020c7419582c5047a003c0448c8f00020c1c194831d058a039c2f388fd04d60f1c0958aba8163003c02d848f008a030410982170952003c02d8c8f008a167c00082b700560ca4156831d06560c7c1628157011208c42f380e50e9223f416f93fb04d606cc0588ebd11022e2c37d80ad26bd085e007805b01820114109800f00b6323c000821700560c7a10bc00f00b6323c00082b5055a085c0ab82df01c90f0e15a83a28473144411c43b7801e14ca126c00f007a0b7c4e8899309c2274a09ac4a900be003c022859f06ea12541db81a510021ffc368879510820944a4a813504d609345a942f780020c1c135862883f3003c09a82f712f226341378980807b003c0008307007a0b7c0fc826b169a1b645ac41f993a2264c1e189d2807b003c000830705be19241358b4d16a22acc01e81f88c9304d44e88993078700f44e543a387860e8a314ca51143e01ec32441bf801e214402285b91162084c0008307048e131ca5c894b28be06fa1c9c5e109350946000830704a209ac1c98b95171208c45c684df0e4d09460078001060e09441188628826b0bdc50b89df130e274c50589f90e920b7c04881348c93287c73a8cd51491188e2da85af0e6a19740d3833080b7016c02244058ad24a6460e833d0809003e00780be880b101454445bd8e1e4efc0d2447d8ad2100a202c7f90b79003e022800f24950f1e5c58b93080a)) (q (ReplayFast.packedGroup 6 0x136422984da83bf18bc07f41c1a6fa07041d983a7222d070677583a51de506fe19882970609055e00f87908123055c0488acb06222b8a0c9c3410936191421a95c482f317740d2416fa82629d20b4c3ad1dc5046e00080c9a04e425411a9082818f159400091cd1e8502e626390a2801f0324007409186120c5c56a400f817e02441f792ef07ce1a0c2f685f300fe02141f689150056003c92c811b000242d43f2883f04ea055c06380b882530c345194091922a02fc0008043001e496408d8637278a084c9548501010a04a41f083eb0d064bbc26c81690602213c1478ab9012105a60009445018e336486d40c7959e055c20e80c6825302fc03f8085001e046c92c8915278a18dc2808213255216bc47f800100860bcc0d4818f038e05a41818301109e1c249bd828f07e213cc048c091025105a631b85af11fe0004007811b24b202fcadc89150b6a140417981c7215a01fc04282130056055c56784bb267a131c249945f01721074063868307020f3c00e849b01ea22d2063c0c7062e2b5a094c0b9018e0c5c0944091862a0c6c5fe8a7b16e62eb46048beb025a0cec04881de817302e48454157862a0c6c1878bce826b0894111854f140904ae0008f67047e43da08dc00f00023b4405f8915023642641f683eb07c24f14280808525de429426c90831cea046408f8fbb08da428a08dc00f00023b441d3909e81cb436c1cd90c481b70e6c84d400f817e003c97d80db017e003c97d82ad122a02142ca93c50a020c1440640db810a05ba068d0ef0fe641e2060d02b1eb208dc85b40b180024852057c0010a0d0056813932f2129003e05f800f27864aa43048015017e003c9e192a907da079c0f48585289a00042da81fb271242b2044c483216642e483984930b3242c2022ca75097a3002007c637001e4aa404b8243254d00fe83d90f50b32438201ed0dd20ee1664869400f817e564c319400180020224007803d008a00fc7f6937106b2063c9df826080030224007803d0002011401f840526e20d0c2b485d51c4e18bc2de4089815e00fc0008045042600f42b4800f01120d0c12f825d0a2e089c39e85f90efe063c38983590d96230c25480c1263e02c2060c32f11d10226057803f008a084c01e8569001e0304647922f06b21e940c687cf01ca036c0ab8001001e00f4647922f056a034408d822f11de0b041568089023a3eba06dc00f007a323c000803f245e0ad41f782b707da02242548480815f0004007803f015e01142b485d5007a389ca26870f086e126c32688c32a42233413685f909521314058c03d001e01141098c8f274200fc00085e30b3e0a8c6f88255016209fc0288e9700f60cbc56f40b1801e00f46478001060e27bca47939f11cd02be0158240813f174c8f9403d807a036c04f8359031e4b7c0e0922f015e12a405840cf886a186a058c03f0bc6003c0008307063a0cac137827b04ce20444e18991058626e2057c03d008a00fc2b480af0b5a17b43b140af807e01143168c2f24d202da026d575033a47ca01ec045004f16bc2dc80db013e0cf401f862d0ad248bc1ac818d031e4b7c05784c7004e17b424d8667086a147c1679452804f01142dc809f245e02bc26384830952036c01f8359031e4b7c0c681a90f4a16bc19e862d0ad20004a2f82b50bda126c333802702f2147c0d386d10e1e10ec01e836d07d20f7c8f980b1009a04d417b404d81b6013400780ab015a27dc74a8e9909961bca058c03f008a027c1ac818f0c5a0f7c8f987a50002036c96f81a9245e16e402685e3001e0c1c058862b019e1322058c00f13ee1a5405884e30fe100f6022803f0ad20004026809f067a48bc3d28359031e02bc2f6862d0b72131c2d7849b02f21c3c33381a708761b442888027086a0ad4a2f84830952036c96f81a900b613741f191f3025605a425282f7007a09420b4d273015602b47518e8b04423a0a095c03f0bc6003c00083070162129431580cf849a07e2058c03f0bc6003c00083070162285c36689df142a033c4ce40b1883a19944ee82c3133102be022803f013e0cf431685690b5e02c424d8511004e000415a80af067a0d6a073c645059d036e04f80db06b20114000803f031e480c2c8812b0baa18b42b480e72542550c2c0865082570114109920281b700fc000809f063a4d5204fc001056a027a068c6db0475027e068803f008a18b42b4800101b604ac96f91cb033a027c2c8929b2a660b1c3cc412b8baa039caa181158016493a073c3430ad21e8421b92a081b701142d780d1068600fc31685690002084c243948b2406472c10f821d05ea067404f849b0a2a036a06ec6710661034600082b5001e2c1402285b9009a00fc00080d1068206640c8833f069603741f4816d0255037633e80a3814636b2068c0dd001e2c14022803f0c5a000408a83e901ce10d406893810a76188c0c58305025717cc19840d1808a00fc316800f10a2045458285b9116212f406883e901ce14542aa85af009a15a400084c702f2199c3878623087638341ef85cd0696003c582804510a216e445884bd01a2131c123804d007e18b42f1800109920a0c8f9812f032e02742c44115801e2c1402288510b7222c425e80d1007e18b400080e7047218b427e85b9098e142c311817881cf003c58280450fca00fa06ec00f160a011442885b91162) (q (ReplayFast.packedGroup 6 0x4ab42f985ed0bae077c3628331090e064c58280911ac602d202ac055001208dc91785690c5a093e43f83410be617b4334817f0c8a10d414b86ef05a213b43e64055801208dc127922f0ad218b400792ad0be617b40ef848706622c1402a424f846e18b461780012629090e32e8716846f002425284fd07e201ac956800f09d1022e917800981160024111c2430c6908068a191470dfe4502094cc0306122f72051c31714650026045800911f20a6c30d83c70b661fea004c08b001219f41008343067a16e400780a3044204a42158d7304e631fa094c79d1355044685590a90df64292044c1110d3d01568418ecf05560154094400981160224111862d0b5a16e400785d70d8603fc2438b05215a493c00492848447022c2dc822281a30024927408981160d640c792030b72175c36286c306aa0c749ef87a50b5a16f411185e326aa1484067924f0a86002434180010b3242b4068838b20560f5404482670cb5088e31992090c06492c927800b058902d69278543001a1122057c0511ce9022e10f86830b7a003c1278f0d0b5e02bc2e684c70906517c3388001011618b46b990ad2002124c24a90d30a42126c21a851120ee211486e408b8002003c4bf867101160ad415682b71db240048578fc320ee43740288c9c81170064007897f0ce209e41118841108e1dec3f7808b00ea01ec8cc8286811706ec0008b3b016602d4028808b2406292c17a8a56844706eca0f8531026b1d3412c40bb89d2299c64c8388815f093c7868355056a0cf42d78683000202bc31690ad05ce131c05d8483092a124c290849b069a10d42cc80d11ffa42e48398845216103461d38fc320ee1fcc86e40af80021a8c1aa86830b7a034400086a306aa0ad4a3e8683063a0ab415b8001241211dc2cc8135015e088c7ac82372055088e0008223046e3eb43f9902484473cdc3f98f52826b1c2409a822307f201642298773072a3ff485886491f791a8e12787a50b5e003c5339209071242b21cac3951f7e431c3f99074849f1a0c2eb84c728be21fc9ef835506b20c740c6856f049e131a350cf3701523f0a34fc0a11fe505e668b81791a311a0e00090851d9e0e9c8454287850e2b0451282df15c119c64bf842b003119b63228f2280e70b341658645033a174c039466990fe17b42d4466586360c5412c426784322c241338b0e8cc710d428882bc8cb72a9c10c8aa88c9b242418b89f3061227921b1c3630c930334179462b861e2f7a314c31b06222b4a30fc4e3187516f6000938e8b1316f453d831114d109ce02882728587187c24d866705850f561ea81ff04163ad21eaced3040a3ff2139ca3904e628d2186d4a907a904a6186812914f60c2c536401ba4e2162400d45dbaa92176a1c9c001072643b2311c607001e32649c8461d871653a49dd401ba11e006c7e3460d886e126a302c001247d034615a80d08c03191416845dba8be0e14715859705a103460008fc71ec642cc876823f21460adc15680d08baf49a42e6c00105cd0d762c8835c8b7b0c5c1848a6c8b53191416645999da63b942cacea50b271fcc7664589823e04747524581914a1cd4a164565832e099229fc0011dc514ce334853f0cc5146ea8e88551a3913ce279883681fb03f430e450780024352280c83123e513de2118a5c89b7138c50544cf8002423a022c51b0089035e06b847a8977156c2094301968610bc4d9421d85fe0c0410e84ce86cf15541b344a589fa0fea247c48f094a285c2138c1e894b108c21789fe8723108c674415f8442444c211839082b7057c0ad81a0891f286c6228425184511de85b8fcd20fe1fcc87d43c3956e22b2189c313078511365378a77084629d2202c5d70bb50f8e6108a83083a2a6a1edc55b10690f1e1a086990a410c4e2d4831318090f0e1898b2682ff0d040bf43b98d321532171d3fd05c621621dbc54f0a9216fa1d6c7350d8d0e8e39e87370cae156a1c9d0a3047e3d8a1c8ca3b16260b5c591436da81a1ccc57a43678a9617da1adc7e915f616a45564351a5d61c8484986ad212d0d362338675089a0fca1a5cae9133e109457a433b8ab6106218fc52f04c50c4e2d385a516510c160da81af145d0c0e8468f55211242443278fb885f30be417bc07d03850a06291828082b310840ac414b8002052a01ac00f0069060620f818085731a8c2e6424580020912100c2b904010a8e37382a2821b04341b342f580020d42120c1d904810bce00f86e885cf4e3c99e42c587ea0f6c27983fa82df05bc16240cf8c5a033a169c62d0b22064a0b7c16f05c20b9c60042c5964a2d0c1728a4085871454251401990f6006215ccc4f040a07fc6304201989e357c1008c688407080c9f042ab85562c6c18c830b16410aae558922715550a9e48a830285470a7c17f42798cba09e2147c5150fbd0a0e26684a284ff14641c9427b8cb61c6213cc71d08ce1c6213ad32b250509be8459425212509b614d851884d71a7c0d2426786260b0a12ac3410bda1ec4322843505a50946304940281ef03cc07b801c849b0e6478e424787ca1782121c6030c0a20aa120cc4f0721003e0078818828b051426a419983321efa039c19500e613da11ec29705f907e637681f884771d349684105820a0d32118c3b51da908865208b2505ae2c5210fc001216907ee3008b5c8227044ca37849a83f3) (ReplayFast.packedGroup 6 0x51b2157c14f00050aa62e1929b0011099e000908084bb128c56c40558b6216dc02a421d8e2e087436f86dd0d1d0876444871683cf0b7c3a441e58ad61c342f5862d0a22183209fc4b9055d04de09b84870aea0bd429786730e6e563c2ba8137090e0bd429786730002273c07982ad027e097404d81e5006628da0f2c2b50aea0ab438a832b0a5e19cc0f285750b9e16a430481e706f24c6412e809b0a5e074c51b41e790fe3fa410a41e5a1223ee47aa908520e221ac84b413f8aea04dc243852f05ea18242e780f30452002c8cb873d0e6e19cc1568657042a04fc22a82691fd104fe38a81e4826f15d409b8033027e0ab4192800911a611da09fc137006600bc2ba8009027e099c15e8e270ce614bc369413f826e00cc004802f0aea04fc159829f0a2e389c17d871a827f04fc14f85170a12389a09fc267057a1c4471341378aea04dc39b852f05ea19cc24841378aea0aa48cb869104c604fc1ce819d1cfa234c09b82b501c2079c22587b083cf1a442ba82a9073a04fc8cb8e7d11a616bc10a41378aea0aa42ea8691027e39f4469883f042903ce2ba92c9005603cc09b85850baa01a437183250272100427483ef089e1dd209cc1e703d2087424d40f380564b242ba82f51d0213c400784e907de1dd40f381e9027200743d880f305424a7c2c28261033a1d923bac4870d22098c191888489e315d496483671c4e0fb428b8213043d0bd6304959a826f22ec1f683ef259215d409b80010a5e19cc278832f09d2522410990b4826f00ac740826105ea13a40c7832f026d0496047922d024a1dd23abc7c50eae548a3e2cb410ea22d0a330c68104d10d4e00783e305de0b5c3e5800f07c60b5c1a98bb48b430a8432b41cb800235ca069c1cb01a515162b187c50f8e031442d854510e217a42d086608d7344dc89e86ff220914de2b488572a4113ae27584410d7214dc39a8e128fa3084c00447cd8a1e05ca3e1c4b315d91efe0cb8730820b014408247b9966a2cda3dac50f0e3d1ebe1f4857304d91b1e2148ace82d305a485b43ad8d8e0eb43d687188f430fb41f5871e8f3f0fb49e8479d80d24dea3cac08512091e4e46783f4849b1e4c1d9824c8f2746ac1cd8f348f233cac8df83a123411cce1d08f94873b005c14e8e3884631ccc1ce82308f1b1e34566830915ad1e361878315178d1e2e37f870121f51e1687986fd21e915762b1855d21f11dfe292838a8ef3151c92446e78dce2aba3b1cd8724251d76024801c8e471c8c33f855a8ea707e4253474da32a0ecc78846b58d6a389a0c1c183057919e633c942c8e932f0456184e3176d1cce770839f21850d4e20f8bae836f0d4c0db472786a61c9c0d989ec8e63067407082788c57436c66c909e8c5318a43158afe8e4f0d4c0db8a748e4327ac4f684df13e506ee8b291bb046a41920dbc1bb036d1c1e86890f50996439a382c31b04751bce9a78a6e8b9b3d7c8648fc30b9a435a366cf2b1f46029c86e44ed814e3cf21e3c3c70d9a13b2377ca6127e51766473898886970d2c3e940bb800202ea250c4bf09410566259815884b7176412d46ed801e23ca218c43128851aee23a8882889f113c35d46eb89f21eba374c001260d1ade21686b6830b00040c2410585ae041210ec29f04391b9e59f84e116851b6e25d8415054209e236ac8610a650fe61fc8af715fe137c579466580f63d7a11bc237063622aa217c665050d0d2e1728ac681d703ac5b84151a13e3d7c0a890d684e713c4acd4237869608dc217834b04e608da369c263090e065c9444061850e0004030420f803225fc2178078807b083c01e43f987f213942708c408da3174c3ac46cd815a02ac74e46bf84f247ca35ac5d524a64d5212dc25b2aa51aa62a8869d2b890cb6196852f04c1083e107909e8d474afc299469fa0d641b435886b5237d19a632285fe8cb710b4210805115050c2e8da899513ca0c2c4d1465583b61052147cf8701523c020ccc55103320a3a327d1f3082a183c1c540df8caa037c2de461f9eae3eec84e90a50c9e42822e6c64f21a516f613c85ad8ab647ca2ccd0c707363b922b2d0dd0dfe435a219c4330e091286250845b0f791286a6384a089db3b7c0548f64896312c486a44c3aa92105c1ca44b19db20e7c85d44a5a1760e8486c44778a2e09740cb858a84fb007413c827c884f514c1a6d2dd06990aa628b82a9084d0d361a695490a8e52d2224c70d0a39109e196825c87f3187c62343d596962d0c2728aae878f435c7ce80a71e490e569c4921728a50d3696e95490a2e52f412e416b832e063c0b542f5865a0982168c4bd096228a2162c42b085226c2155caa509ca28c213cc09d0e0d09ce211899884db13ec38d426785460bf42978564849f1cd439e826a846f0d2c4ce842715cd07e639a873d0e8209aa0a3c14703f1077e0ef8c0306362b720efc317062a2be205dc1bb0ef1028e9028dff0935015627d8718801b003480a400980aa088c004406d80da028c512406d862a01b2004c055042a0022045c6af0abe055a004c237017600242f8808b10fe19a4136824e83272d7c2ed84c310fd02ee0e080558d0608dc02a85af0b72002491780bb00024ab42b4862d001e0b9c856849704aa25fc143807b1d123d641d38f5e81774ab4316800f017602d600090ac80ab002411b80550b5a48bc2b4862d001e))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec28488892461050e1d883af1de504be285888c81a74e842cd93c6816f15bc1ce406781aa175a02dc0011f9d00fe74b87331f3d005e127804d095216e42b4862d0bc6003c05b803f0016004400b85f30fca09f494187d108da0fb41ef845500b60c1c0338199000217344fb869501a61074215819f03622662069c0d30842267427190cd07fe4302069cae713f2138c1e340678022002c3858e0d0322147c263405b828600042e681730c3e0d540ef403f8fa215a42d783df001e013422a87df06e611ac1f6846d0fca17cc2f680d3016e12a42dc862d0bc6131c0b684830cce019c26682b9034e016c114812f069a27dc34a86d700020c0c0ba833d06aa0d6421a83070352067c0f383c7007e26744e1875f13f1079e1fc81e71ce9067e36b84df047505d655c801908ee0a1a069c5af0fca18b402685b9016e03ec3e883df01a60fb470683730bda15a400784c70886019caa482550f4a05b40008671060505b61f680010b99059e0cb818f02d9034e316804d191a1b948f9830d09260e042888197031e03dc68d847e80b7016c1f687d080b7016c2d78569093618b407b80d308861d4c1c487d106e60f7ca1b870a81a702dc2dc84c70099016e2d78569093602dc2dc804d01a6092c05b85b9009a131c2d78569093618b43338753034e0e2407e805b0be60cc41ef850080b7016c696847e81a716bc2b4849b0cea16bc2b4849b009a1f44019846d0c8e007205bc0d302ce16bc05b804d097e18b40ba830d000243041cd8ede81a7013429d819101a5059e29d819102ce0134069c62d0fca034c33141678b5e059c0bac04d097e14ec0c8818f0316509c9c085690c5a174c24d923d086a17cc198858b0e12123430e93c682cf0c1c0b387350d1614ec0c8818b0ad218b400784d902ea17cc2f687e50c8a067c1f680290471067e316853b03221f9428a818f23e606a4a139381009a12a42dc859f07e611b400085cd033e1084082827713ae2972082cbb3020a2a120cfc42117d62f8c2718ad682eb14ec39a818b09b206a4a139381009a12a42dc85690b3e17cc183868b001e17b4322897f141e1e9c4cb89f309c627aa0b3c53b0322509c9c085af0ad218b429081a7034a126c32e8167066214ec0c8862d0cc5059e02680d388da1f4205bc00121ad01ae0ce82cf02e9019e266875280cb0a04a39403d89ca136a014c16705760ad407d939114ce02dc234846d007a130401488890efe01aa014c0fb0052059c05b803d098213149c8806514ce019c15882b50a861b0c1098355059a034a035c06b07e215d49648d85028b16e42d8826d075100f607d939100d6299c05b846d00ca0ad401e84bf24ca193c1c381450a861f441099489191e42b20a2ca67097e0194035864f070e361201ec0fb272202dc22c846908da0ac415a82bb028a131c241803d00d609742ba83f0807b2c5c6f880010079051607d80b708da0ac40048623098e552490f8a67001221e46c240b7aa1e175c0a280b70fa2181205bc19f01f60ad415d85d703aa299c0068029046e09cc13e80b6846f05140cf80fb272201ac1f8420fa5760b3205bc0fb028a299c3029283016d067e07d82b505760ac42eb81d5028a00a40338b1705fa4e4422f83ef0a1201ac0328b172492067c12e820f046e002412442378426228a107d249162e1cf40008559041e084c11b862a841f2c5c16683550c56077c107908284bb0e8c64c414585760ad415880fb2722019403583ed24d215ec1f58463162e067c0a28535042a0974417824884bb15ec2d786bd278a1aec13f42499be206ee000862a828b0fb407d8b1705760ac49c8806b0af649a4231819f14ce00a41f58145056a1e8403382fd0426130c31b8f19049206ec29e8c8f06a24f645f741bb9be21a7c1fc81ba849303ec2bd83eb24d20ad4158939100ca299c006802900ce2c5c0b3938b1d020cb41aa8535298a034a0efc1df061610943c64237891e08dc9e4411182221e2c3c2410f821e0b2a116cbdb05be2e620cfc2690fb21b3c2f0862f0cae1a3a0b3c22d07de059c15a82bb0e761c640cf833f067a02420cfc2b50002358a0b3c191033e059c29d419f856a08b422482bb033e1d041a1833d0492117c234800709461e1c2574249845a345c6b18d31046a0fbc6c4422d845a345c03a825d0fee0aec627873b067e0d0c15a871b09e2357c6e08da11a6a363c37f824905da2d92278cd17189e0cfc1a080011b1635746988d6305820bb437f8b9e845b345c6a78d83056a08b46e9425d85760974236878684bb067c0c8846d23f2001c3a0846304b911263a286350e8a112402686328893313c0ec846d00110806100910d220e1bec88541e58ae2079422443a98ad252ec1d485ba88fb1d1439e862d08f9096e209825b08290ea6361847c8287050c1d441858bfa179c0c244918bf6108c395444d801e1132161c29b0d5109ee33d827a80ab0154472404daa1e0132127c3e90fa1013627885d70b5e16e4161862d0ad21f441f683e90be61f942f683df0a2a144423d82b509220c34127804c89230d540078c8d09222b646e5850712fe1ae434a44f18bae0b0c31685690fca17b421a82130b511246127849e88ef13943824397872e0ec476a42c38002001c63083b11ae501362c7830d009a0b0a200d21d0daa1fd21cec21310a50bee2c782f58ad6) (ReplayFast.packedGroup 6 0x1c62648095112e01dc387820880c308a419c807107ed001619e81dd0a060dc42dd837d0b1e0014008c1db067500161b885bb0b1e164410d86e10dc656341be83410a064d1c99081c9002200341f683e1137e08b43de853500b20004228846d000a25fc03c842d1f863b6486490d721a641dc00f8fff078100461b8821b0dc60d049a39321039200441ef91db00020056058801512fe0a1c32d866480230dc42dd83410a064c840e493470696089c00885350a7611b40c7833308aa323c03083028697140c1fb43438ac64cb21a0c5030a7606341a0871f251e521a1a0c5030a7606341b885ef0cd249a219fca070c690cf650385c48667184413042d185a21f0c518417580b61abc7e54007800e05d217ec0070751079600381e4828b001c0a242f9800e0be20aec00702b90bde003866285db001c201415b800e056a162c0070809033e00380ce8387001c0e14285800e0bda135c00704d5089e003822684eb001c42b425b800e223a125c0070dd9036600380d88477001c3754235800e149206ac00701a908b600384068437001c28e420d800e1442104c0070959073e0038436834b001c21a41a1800e0cca0c0c0070411056600381ce8243001c0d240b3800e068203bc24b0ca50096000820d00ee00943a8874b13e229e45f48c0902b24c8403d8ae080ef2fcc4f48a7117c2023c2fd86b6804b00040c08a6f127624f44f38be90366014425981070b4a1894433886d0f1e1ff4410877d02420eec1de941901660dec01280cd00ee01ec62d418186ee060428d89f0841b29dc4f78c0517e22f9c0d9805129f653649164207858a26bc2168b4084073b8c08c8fcc80cf001c03341ff838e12220ebc69708f1034e94880d30e11058e0eb8163040e3adc0ff8202840f058c106820283af058c105820282c7058c1018211040a401a0b1ceaf1dc2081c1014109800e15a436085b10a4219dc20140dba78e1c2412d40c980023eea04bc28b23d902563c6841f078500ae04c802b2a9200040158093012a3b84a538ed8812b12941d9839b2185024e109924a810b3b8c87b90fb21ca022c7e6402b8002025c0498197012a042415b880f0192001c0158109079208540c782b706ae154c04a8197033a0aec07080970126203c17e80010476036c04280010d8a160400d8588810b063c0158109056e0d5c2a9810b012e065c04a8093101e0bf415d8001010a3b8c83f90091f9a0bb481a408581320214143800f00f2000411a878d01224a2c187902f08464d1c1168f168213000410d81090af642b2084c21b00560254000800f03ae085413a85bb021242b401593e30aa606740cb808501ea038415e84550cf20cc2084c007001e16ec01581d70002026404b819d031e065c08481630c620a1415a80d5291a006c1f184b084eb00ac0eb82150436025400085b1215a00ac2a98099033a065c00780f501c21154222801b291a2b641f190d4843702640c7821a812b02640c78095043709d437a82150ef102560c7802b05660ab41ab819d012a20140008085292e024406dd09f01b63b420ecd4011aa628b20e5c34b0de62a120d1c9d913ae2872003c0011abe001c0d18cde800f072c6308399070e362c627834108da0ac40038d5d0d62047c1608a648347072c63083871b16313c08c81a303b21ac4003845506c635e20ecc39906820cf46308119189e0cfc53292950582358c1568d5c83470d041cc8c4f03b20cfc0d1834300b23cb46988d2b04361f721ccc3871b16072c3a086a70d9611b466f846508aa31846c18d79003e04640ab830b0ac6132c6c483df1ae10e1e0e58c4f067e0d0419e82b308d631846ae8007023e0b0452d8a59056e0c246b141cb800219f40e583a718c10bb608c82c105da29621b4c5190c121aa4128435f87da05ca1a8c27908290d367b480a921b5029e05380ad1f410cb60078a4286431b3405480ad1ed50c7e0008ee4861b0004768430b819a1d8a167c63d258d0b2e2b18276850302640e380c2817b0d7c05e4255965e2c2c5568b4904aa2c7213bc0cb0c7a297a12ec11901d10956000875e849f0c845494249897e13aa0dbc7270a4606da078c00f01e108ee2b08430846f163c18640f9831e03e413c4231879a06220efc635002e18ca01fc23119d500463438237098a140c11b824900224c7c0c794270bea4c842ea823b0e7a07e4322944d01e215fc2c291db03be47cc2368455095a00fc127424d849a1e4201fc97f050e01e403d842d007d093e264824b8496448c1cd8ef284970e641d98eec8477140ca13823704920044a2681a50e360c942fa85d5044a16148ed81df082e11b422a823a802317d42ea87350e6e1b8c27d822523b638e420b800b002212fc1c3859d03d2465a11dc73d000214bc11d8f2f10fe0c0a124c237289a0924262822684934c7c0c785030bea51342ea83690a6e15442c78591086e0cec3718487049108de24c8236849351342ea93550c2a1b8c21b853684774f9c10a42398dc60c9422e871a846f17543ac8e270ae618120f3c423174103c607880f3017d077e2c291b281e3234c9aa850901e21b8c2bf40f18ae2389c2b885d501e219cc24d40f18ae215443868241034e03c415986b4835308542eb41a7812e0c7a0cfd42708ca14f20ccc55b0311064603c8429003106163a5818482eb17d427d826a82db)) (q (ReplayFast.packedGroup 6 0x242c885dd02e2078408a822880bb005c06c80090b22175c36180670b66005c06c800900ba146414d836880bb005c06c80090b220174068c0d103ed017606c80090b2216cc24280e5002e175c36180ff090a03ec06c80090b221e6403582610bba346402e40e5858e4f12033c1f504a20d74328806701fe4eca06cc01724d102f63d2887e815f1bbc11040ab83d6043a051c0eb198e347a031c107036601442108124802317d42f7801080bf024430f405d8a16383202cc06b25bd009e31b80178b72005c01385af00ba017c3e8803308c6543c56c86bd00b1017e02f802700ba005c15a839280bf0174007802880bb000402e87d10066017a022c04515b2006425b80a3154a0c5c97c405f8b72009ca878ad90b5e005c35e805f00b355d414183d100b1017e2dc80272a1e2b642da85af08860eac24d405d804e005c2dc800f0426543c847805d056e1af486a835505660b34338405d804e3f1c3e88edd0426400c847801b2a1e005c876800f21de0174874821b0df6263454f842b21a901761f583dd08b63d8c86590df06c201743244059893e128c0ca818d033a10e406c4027804e1f42027c187098d009e013860708da003c027802d07c2326422a8439032e1cc413784e8809f08e4013c465004e013c236805f08d6115402c80011dbd016610985b5001e0f840008fc9219a401487090f52122007c1b085c9039a033431d856302320bcc076805900c61e048188815017a2c5c21e90c1089e120c11b405f809e11941e3801707ee16d42dc800f08aa084c2358743045e017c917853b075619b44bf405f8d7a0f1c117805f098e003c3e084a7078a25fa02fc00f0bb625fc1aa82ad0ab2077a013c04f002e009c23290f2809f16e400b85af01560534126804f097e017c1c280e4809f005c02780ab01de068c0da8455029a09341f084dd0cb2090c057814900a2000c000878121ca433c40a8640815f13741f08017278a134c057426f855a04ba126c0ef0df6005c0da93c50d7a01d40d184dd0cb2090c055804f0b720144126942727020d3c53d8a33154a2a1c52b8755029e1084985424d81de068c37d800f002e013c05580510ac616d40da93c507c216bc30b824d0b8e15542f4827f10be1e240018149162d09362d785b5036a03bc0d186fb001e005c26e865904861a5402780ab00a211541f0801f0c2e126c31c85630df6222c43b88730f12216c07685e9019a17248d741b588aa03bc00b804f0156029c0d181b5019a18ec2b186fb003e222c513800100f621dc7aa8789023203b2053c0a7069906d6055804f0b72017c7b080a921a5068e22a801701de013c236861703460f840008fc31f8a3f347e086fb0ac6172426585e910be10ac27341a38156013c23686a1015a13b2077c46d01de11ac02d40ef809e02ac23580ef0b5e16d426e84550fbe000486e8707212e04640a6842114fd053600b920881df0f8419040ab88da11ac07780ab004e3a92077c5b900be3b92055c01701560f8422a853f0df6158c0008edb1dae18ec13840ab809e005c055901d1dc502ae235804f036a02ac22a80011db502ae23681a3019a008c0a680ef0f1221dc05586fb068502ae77280ab1e5506d60008e8883473a940558ea8809f11ac00b804f0a7e068c02786fb063d068e000804f09ba005c00782430b72068c76c92090d29068e0079209000a017c0ef8ee308d612fc7728b5f0df646e476a404f88aa16d42dc8017042611ac02784dd0d7a068c00081108347068c15682cd001e25fc00094f083470d541568746807b00f4403404f802e084c22a846d009e00047e690e5212a402400f80cd04061dbc6a1404f801e005c26e846b048616e4109845508da12a42cf8001049a27cc4c68a1d036a013c1728b35212e42347dc8a090ac62bf4a2f81a2849b003c50e922f2412285c263898d0d2a517ca5c89d8807b00f450884e1142d08e622a80170b6a16bc2358239049908be7bb9047045e4242126d3c50d7a11941fb83cf0936195c15680c68473005c9e286bd0b6a16bc11c84172522195c14f939c8473005c384879281472a7455282ab09be028c54b422d8ace4892104c3cf0975010e02187a281e71a1c07941838ce61a142ad40f38a1e554407d80f3065e0d7a079c32f01f60824079818326de0c9c9e18172841355442ba80fb04120cbc2868cbd0bde17fa10dc017048503ce287832f2aa203cc8cd420981f6082419787cc841b17cc6f84209865e4b243da4181898e175a0adc15b066105c62b5820d093502562ab856b2a42025424d41058ae217bc11a849a812b17440c040438002010a03bc00f27de003c17082d514c501c603d825280bf017c0ef40618bf6107c99440258056030a00acecf0736421a008c17104e900360008446800b1a1c0ee93470392140c9908371000a0cfc29a846d24d200cc29d818f06821bc4008800d0f3e0fb48fd92b909f611542be8333042a323c2cd877304de25fc03c80850bca1574730824d085a18ec996903d24650046281853b031608e4934818f000a0cfc1a08371268e4c840e480250e3e1c5c40586df0dba01841998c8f042a166c0088014804b4d1c0e48503000a0cfc29a846d24d20d041ef84bf08aa009432a9389042900962f1853b031608e429a84a9264201c44bf828700f2000403d842d004a547c18a83d90209) (q (ReplayFast.packedGroup 6 0x2b6a07fc71306ae063c0c1841881fb0e8c35f40fb8ad200b2075c6c707850396072869b08561762072c42d0852274c4f682d7130d037e07d80e881b3420c0a7909081ab153c2a4802c817b03540e7802c815b2a442558a9e81170abc37f86a280db3f0c84590d91db2437404590d280970174000856f0b7e163c93490ac805b170400b85ba802b25fc2168078800700041f583ed002a1c7c025802d00da0f8408880ad0006005c646860701d64b6a001c02d07c20054036804b07d60fb438f8111015a0d5420b83fd000615b407e80e501d21b6c35380eb0a66156cac988710546200c05e809102524f3c215864c817b42743b39028815b15b405e800f002e2ccc21089b4802b012c036800307da0f841f582b5055a49a4049801701fa0054000900920fe42547e680cb1dc6007c10180de802b0ab400a86fb000253dc76f907b200a02b47e44015a4d2005c000801501b103f601683e10ada03a407780fb81d6104a077c26908aa0e8a075d1f3046e043413c40e98ada2de498e85ba81cb0774a6b865481b315b405ec739033e07742dd858f094202f420f8aa3180e312459a8c36817b2a1c5f58c25166a304a00ad269002e0ab42b6832b000a4a3c68a821d059a16ec2c784131be20d4c00a40ad803e0b0408c80cb0189012e1f583ed0006012c15a82ad0002435c76c8fc321b6422c83b86fb0232007c16540a98c620352025d2690426000c1f683eb00961a9c054800121ae3b647e18111213e422c08c8533029e04c2054c3e108da118c014866100fe56e407e87ab046e2f92025d269002e084c01683ed0ada2de41be85bb102602a407a80290aa601fcadc804a815302a40d3865f037502a6056865f01522c5a056c25f0a5218aa036c1fd24d1016e0008ece80771274209400381ca016c18f801f017a0fb41f083eb00da43ec8e39147015a082c08c80030f061db402b8d430076408c8d682130e05000e07680030196053c13382ad22f501b6072805b063e007c06c80b700da0ab4934826703fa032c00090972016046406fc2c1018b03b40628780814703143b5406d81b200b418f80e500b602f41f6856d07c20fac38f926901460a3492c8001212e42ac08c806c81470af405185bb0b1e00042cc40a38b621eec06f800108f61c1c3ef90f50e02028a072c31f08da02f400083b121dd03163d480c50a82078a05ec00121b902a60978262814716fc2dd821d098a502a04dc0011f71021e17a80170c95020625485d680e715bc93482a880d710a4a76406783fa01769348008808b017431b8081010e000402e806b00ce0114051822b057e003c0a485e326aa041c04d90f921561acc039807502ca05d400090ab03fa3b941568119003e091413387b701961fac07487810f0603143ea829105d20864a92897c80e702040008087013642ac02e90f900d6019c02280a304564d5497582bf02923e5c0e981d501f60ab40ba807304ce008c0658ee5023203a43c080c505260e848738123218d026e02e8045010e02040358001057e052435790a701363e5c07d82ad02ea41f401180cb27e21f24770878904b9026e02e8001010201ac35790a7010e011415f814902ca05d477082ad003e0b3c83e4081810e000402e806b00ce0114051822b0102041c1198f9703a602f2040c00126aa51147cb812b047e1abc87d406b814601ac3d280f30102162404d88d881030004033805d008a01ac07d8081055a487c95680a881a3487c1c68597041d02a600084c7042a4e2401f408180ce01ac02280a9255a02e40e980810c4102a606487a500d6003c7ab817309ba4ab47688119153a262c53c80a925f102e656c80b88147011402e80a3293e5662051c13b008a019c1919599109e17440f68460808b019c02e86370146011494f87b103d204da022c0a301de01ac3d292ad0032003c0db805d0c6e17c42f1800112fe021c03380f3273a121c0e581e9084a1ec486e90d90d5e0394022825906221b649a9932317f61374ad8404580d61e949568019001e25fc21280f301a206dc000814b2a4a1fb43be922d023e0112051c06b0f4a4ab400c800f00ba18dc2f885ed081625fc04380eb039603fc33880a2820f40cc35790368147000486e90d90d5e028a07fd29f27b6034c2d540eb8002109486e90d90d5e028c19193db27864662051c0a300024d54075902e81df01ac3d292ad0032017431b85f10002003c4bf80870c12181c28c80a303964a7c212853921ba436481786af01d70864072cb9d179903463ad8134810f021c0ef8066817b020437b857681370c5c18482e517bd021e33a86890a31019e033806b80ba088a033c0bd00d600240338573010e17b4300408780d6002403385d701f611941f68e0c80d7017431b805d0f4a01ac0078b05017a0b0ca2b8adb0ae605ea035c0bd03e207bc03580670baa465c2ba800b05e20d1a035c609017a0174130819d013601aca19854d290e021c063406b817a0674a3787b080cf18dc02ec01700ba02f406c80090b22019c3048603058615bc24d4067802e0364004859101a2005c02e80d90012164405e80670d3a1ec43194067802e017405e80d9001207bc07d859100ce098404d806b0a9a021c156816a80cf005c02e80bd01b200240f7859104ae019c0ac959923b60fd41f8808700d2058412d4067802e017405e80fb01b2) (ReplayFast.packedGroup 6 0x2c9c92c8021164e0c740108b2700ca020404b81c51282095204bc021164e0ca40109259164d020601093e5164d008600093cf155a0d141968021028a00341718097014607fc12484bf16922cf4219921680432d0404093cf2afe4a4c96193cf155a13840108b3c828b13142eb4097801a170c25e80a3097e025a0a0d3cb1dc104fe3498656827b0a64070413b827610ac2168a9a827726242148986812f339404b40dd8aea528c06e4137847a0242093c58f01f5045e284850c8207131c26740c58a960d9c2848272817726244c68981030a25f2051c00f065a1ee4593409790fe133a047cd4301960b0405140718df6553a032c1c52481018e2b4814480c30b4c94040078bde001a021c227277e0bf436181c2807b00f42168064806f37c41e68817006e151c1b883f300861cdc8c584d314ce4e1a021c3cd23be53740cb83ca806f0f340a083490ab616f42798373087652ec1f840218042137401b83cd04621cdc48a84d8806f003c26e85230e721394152836c8043149c26e85230dc21a1c04795a5004201f411882ef07c610a420e8001279e08ec1b691d9062a2cd491b8c0f0fda11043cd84d71bae049c71b807507c254340a940218dc237c41a484f324d6156a006c00d168648bc0008061001a2d0c0108005018900860218b47006e00849e789b280c3010c5a3800d168610b420f89b305022cc2021cb2900c60036038852300860f545a58aaf001a2d1c00789b3012e02ec8d1817d0ed220f2006c043169601c455784290019010e081852300861d5c5a38071155e06c4000806109ba1b9c20493131662108c35583910a62178c423824f0fde348c59440618002010c5a38071155e045c4d9807b00c20dba08bc1030a46010c3ab8b4700e22abc0d88117108e4d9429641178fde348c53e8b28820701c45578b1f061e00040218b4702062ca43d987ed108604fc5224103a7ca01c455789b300f6000429180430eae094c522408f8dc213d41e94043801e26cc0388aaf00f600040d8852325fe2cc4047842502061ddc3bd8797108204dc59f86e70b0e04b429587290086055408b8a44826f003c4d98071155e01ec00092ff1662040c3bd87eb0be61b8427c871d060e1ecc1958b2880e301c45a3800f136610ac3d28b29000203cc5a5831701024b0a038c7a5165206f4000852300e20c040798b4b062e179c09b92f9258612449a984dd16622cfc1e684d508821aaa038c7a516520004291807101e62d2c18b9365258504de09d8b1f027a0c449a98b3e812f025c038c00f08522d1a031cb432a1e13f425484bf148a000459c800f255a2abc4d98063166234ec82e8b3f271201c400480051695025e21589b280c3085c522403796962ca45578b4700c2291401b80010632025c5988d3b00e22cfa04bc41f101101c68f687ed0fc60c640d784e324ae13441b585e3077e01d48964061955e2ca45a58b4307aa0c640009365252500de5a38b4b16522abc18c803716860f54214800125f100de5948b4b168e0c6401b8b310002179c0304037965200dc14089b2806f2d1c18c8051085a00dc04b83d90fda2cc43be87e31a7620b459f8b0d09a20efc20b4021814a0a242168020806f04dc2d28757168601c401b81471e8d00de03893650eae16945a1941d108e1fbc09b81b3014a0c4c1448037261a03cc43f8c0d2a6e0602038c1370b4a1d5c0388b42828f0ca4038c35b000201c209bca430b4a291209ac5051485003618d81b109ca179c006872d1855009601280be82630ec4770412f93a610a44ea412988562ffa090cdf100d9047e16488f8823b1eb409041158d32189a054c0a90d8605e202ac67b00a90076266801d04f20e0425a841a8223515ca01841881c70004853408b800201b60718fc30042422c045806c804300842eb408b825e008417380e31f860084845808b213e0ab403685d68117038c7e1802121aa422c08e86b10116435c1f4811121b5038e01090d51db2038c1da90d881c70aec06282b500060aec86e80e321b6427c37e802121aa3b64845811f018a11cc0bb919b02a228ca071c2b5213e0aec071908b004215d486a8ed9023e0b9c1cf83e908c642ec86b856507be434c2c790c909961ebc3ef8a9881c7008407183ed247d038e010923f0576008436782b120ee435486e90d90d5a157c15a83e908c6466c0a890d3066e120c16840c585ce00860628455004103160988fc301c6045486c8017042640048458129018904c622c802081c7008422a8021022a4364856856f02460024a3f4021804243742358579022a436436282a9004243742378fc3211611ac08a90d90426005c094806c8043434c32c8ed9026a42bc08a802121b2038c7e184690c76196415a8131213d04d6869863b1db211b42328fc321ae007c066908b02320c2c07684cb0f12432443b83df1116436a098d0dd215e159c2b28d59045904be15990dc825315bc85681290ade163c043812b01c647ba095c49326ee55b4688838507ae051a094c2e7215a1f3c092c58f092d04562cf90b482230fac11f8f5e81c742bc8698ed921ba159c07190ad021f15bc083c58f0059038e3538157211501b60629001042642d486c8ed901c60e8485d83b521aa11ac091806c818b41dc06581fd05823b6400f8119018903fe38685f50bde4f1c07f8c8f0ce6126c25d81cf07be)))) (q (q (ReplayFast.packedGroup 6 0x1d617082d5011613dc03b4069811601a41d294d280d31d340454045898a170a020c60b0c1e20aa01fd47f071d00ae9e380410e4620d2012d0f721f21bec8784007856e022c15a82ad00d2001c000909307663b3a003c2b7056a0ab4034800724d2087a003c007007e02fc15b802527ca00ac48a95b90166071c15a82ad00fa01a4192808b03aa011410a4069817e492c049800303fa1a0c00080691f7a011c7524069814a01a47698ffd011e41ca034c075008e164a022c045273a0d4a022c08b001e514c411883505b2028c10e824710e900fe01280072b720adc2899486804b009405f4035815e022c007815f089a01dc16d81e6804b00040038025006a0adc01595b902b60bac15a82ad010e030c0e38915011602740ea80bb00f220e405586690f3213fc034879d008a034409e9223007d02ee87b83b31dc501e6045800f0aba02ec03c814121fe18642f38fcb21f2096400f944a8177022c1bc90b507c206241a9409da4d242d2043c0930006000403a8087008e1652043c0a520e63b4c7fe8fbd01961be43b88d4280eb3b9485c8047874e022a01ac035017e0adc0018682806b009400381c1017e0adc0158001056a0ab404d95b9212a425c838909302b60744065863d05d60f8414a908906c217241f594f70a89009600381c50049001e01a93e30116003c2ba80072b3617dc2e981890e724f3c03a874f05dd00d6ab893cf001e001c0789181122a0372003d3e50aea027428492ef27ca1c3c2ba82ad006a0a1441a8189008e08d41f385d304ea001c07380870205027628492ef0e1e022c00785ef006a0be4135811d05b2040a03ac08b001e15d4acd85f70ba606241f1836d035603c42f1830701ba0bbc71b80750dd1021e0078079011601ac20f8a8d039501be037808a81030f3c0cc406f801e04b2035c00f03210066000800f00f2038400c40678f2a2444a3540658766038a030cb8f25862b7c31292e300d5017e56e899d15ea06e4145814e80270024009405d8002030202cc3070122190c217404d801218ca022c583055a02aa01dd3a10241009e0048636802f0024013400b971e4ba2004c009009a002c01d8c8d07be3612005c00b0002002402681488017175c004c009007636142f983df0be20fa41f6800b0a320004236845508d6156418182ad053e01141aa805e801718d4004c01724d2005c31685ed0be2002415480610b22002c30d40498e1a090201dc05900765524004846d07da0fa41ef8455001e019c02e8001009201b418183650c6a48bc0c9405d802e0852024c62d00b900ee0328017042a01942ba93890092166c00b860700de102c0e985ed0f6209f415c82a128a600ec9ce406f80ca15d402c9389092a048c2cd80170bda1ec4205811328a6109c156939d00de117432b40658c0e53e402ec0590ad202f409385d1019e047c8f0805c80b3175c0268575042a1814aa481350bda0272005c1a5002e493c2a192a700160bdc322817f2a86016201dc1392759004e2b98087000a08341f483df002600ec04080650f5a16c413681a1055a03ba009c087000a17bc1ef820d0ae602ec23588750192004c24d837f098d004e0438005041a0f7c1b980bb0ae611ac22a801304f203f48f982ad0189004e04386dd0aa2001410683df0bde02ec2b9846b10ea11540648013071607e42d040c988aa15cc0a284148177021c002837307be0fa41068573017612ec07f841306a22f1422580d6817715cc04380050bde08341ef8417035202762cd83952ad24e22043c57307be566c2fb808701be077406a408786e60fa4a5d83670ae617dcacd809d07da0f7c09b8df1007a105c19a85bd29ba0434222926901ea188404382ad053a02ec89f83b31de102ee05d862902760b7c097842b085a2ef205dc28f1e02032408c80ba826f0fa42b983df07da02740cf81dd02aa11b422a84bf0a76389ca5d83672946062c00082ed0d4a06fc09b861e82ab0fa429a4153802604341c5409d87da0f7c2b9959b07d202749568df0813b02748f940df86e6037c6f841519f92046484841338c2604ca081cad90205053e5d28624829b179c5a2414b9cb6206c2074149842a552401f400d8b4a169c00641478092130c1c483d10eb904b6171842902dd0386214806c810f1efc2d6403d806e00f2027c45708d604b400b82fb00ca1b142b580872b1a119c2c8804f01c24f1c1fd83f103b6177c13240e18292051c070812d002e323a0a4c12d002e11ac17d90ac828f48bc027c00100da021c2c68457025a005c17d86c501c215acac6804f1be105160ce8753098d04b62b586c508d60aa2070c00f0d8a170c00782fb010e164405f807f05760accadc891517ca160c22b80e081ef09a436587d9023a4a3a050c12d011a06b204ec0a102ce027407b413587be4b742ea85aa815b02b425c872e82230bbc39f836c820f15b408340a38dbe1b743478888812f4a6c94082c30a321212020c1f30082044201dc5cb007502061be81270975019600b8065297603ec337809480cb005c08481e48043022c0328021040d019603284dd01021ef459b40818042020409a8a43039212cc04b800d098a000476e4097812e2c9a040c06509ba509c0ee8b27001a290c0408b37012f000459a40819692019426e8249097e2cf4a1084e31559019627e8001004204d476f40218042) (ReplayFast.packedGroup 6 0xec02182e7215a0024020870907ca02c41d3805c808315bc020806d003a010c0e98125007e043c31f858f000e0fd402294dd23e602a4249818f0f7e0d64156804902350116092804f0822057403481d72885010e23283dd009611c4134804280230044022404b802201fa01dc011007500f6008803c806f004401b401580220052024c01100ed010e00880e880830044a3f403f802202da01cc0110f9d00d60088b78805f0044033402180220082014c0111545002e0088079000a00440054019803201b401483b31dc900a60368019005200ae1d983af1db900a603680190026005c2ae846d08aa11941d9805b1d4a3b6c76f86af019a396c0a5887709961e2476b843f07c23a22012cee50df63b7a00fd0c70df6430200cd0930032020400b855d1dc243e4236846508aa3f2c01290f121c6046400f827715fa41f415680e2803343ac00c8ee0804f004403e401d802201e2006c11921090026004802908da0fd42368009005200bc15a82b1249e003436182c50d1e013c1fd8453027e18c48ed80c6801b043c05a4009856a11b40008009001a049c85640179dc6005c00e90b7003211b4876401d874e01b200bcee3002e43b400cc3b100d9005e0088fcd1dc6425408c801f002e1154235846521ca43ec04290f3019a02dc076830b20121e0c2658039040a1db4867805707c2029a00bc0111f9a42540b490f7009e43ec98781250b1e42dc77181190ade02dc24587f30f9e033483f812b21c90046008801700e6009a008c223009a005c30487370b66025c025400d801a19ec051958e801b19eca4b800d098a001a006c67b003200341db80110b01006633d83ac802315a40cd400980120bf2006c00904f5002e00580210842308a005c42d083e0152003c009000e52ec1b3800b05fa1d642b4847d0da203ec04a800100f20044045800d29660cd40ce87ab00fa065c04080fb02a603e400c845f003500661f9806509010046003800900161d64000807906ce15a4104400d801217dcacd809e800f0024003800b044e3fa4093800100f210640cb80fb0b2200ec2f7955324fe0d54079808b002603ac1c7400b8002020a003c03f000e08542fa85ef0022012443a400780b200fc00481090146047400080790c26142407b8063060e17e4254859f01e6178c00680070852002a003c0090bc6001c216806b0032014c96040078012178c312800710da014c994877d003213bc5b6400d80b200fc00481090146047400080790c26142407b8063060e12a42f7868f0b3e03cc2f1800d17fe2bd45c58041060a01ec0468725064a2f62006c00900f2178c00e9313001a0184215802a801b00d4961929308561384006403596de017c5fc803509c2028200ec009044a01d400e952d008500765b78b611922007203acadf005632445684059807e0024084850901ee0cac03140438012010c02c800d043213848184043885601b201fc0f30012000403c85f50a12021c3d680750d9203dc02193bf017a0d5437180090116004c075803e80eb0024335870d020a01d2043c0090002170c041c06d002642d2040c01300d9017e0948034800f001c02f4013800e004a03fc00701bd01f6003813a8077001c01d403d800e00f201bc007006d01e60038120802b001c00a4077800e039203ac00701fd00a6003802880df001c390406b800e0e0a034c00714cd014e003805280cf001c6f84065800e4e4202cc00713c1015600389fe808f001c4c64041800e284a01ac00713dd00ae003899e8043001c50d401d800e271200cc00713d9003e0038a16801b2834003c007279e003400c9259297e022c007801d0b4603aa00ec035001b006492c801d297e022c006816d00d5003600e800d24b252fc045806b0cf601542db85b1022e092a00cc01900420c340458065061a000405f804700ee426200cc02b24b20074a5f8018805700ac00681d5001a07eca3780810cd100ae010802b006b003405f80410d3237540418034808302fc00694bf010601fc0008621017100d603f83b88057496400e94bf06a6022a010d259297e022c0078111001a4964048801d004200ac02c873d031210bc09982970e120bfa015c00d24b21cd439b80bf1932020c2bb842e8043003492c809100421cd4318868c804300340ea9259012200d400e80210056062406982a6806b1554577829f031649049d6402b801a1cdc206860b0c2619fc9d6829f0331008600692590122008441a80db0e7a1cdc15180590cfe0f6a010d4bf24b2022c0078110803b1a0c0108033000e022c2bd94bf001e1194235846d08aa0af405f83ed00060f843d0801d0402131c39c837903110076a5f808b001e0fb41f0807f0f42080439c819905420072010c6830066001ca5f84cf00420aec04d800100ce1a0423880d903b1008634184cf011602fc0018142801b003492580be801b02fc01a800d297e00ac03c807f0106003c01085d7011602942638041020206249c483e107ce04540e08069015e4f940a6400d8bae1304015800f0042003403a94bf000201bc8494075a97e00ac03c8099247100d6045802b001e10a4010402ba79e01f4015800701c60844186402b82c601f4a5f8307010e496401582dd012256e461c402b815e478401580750069021e03e8307297e4964037407da4d2070203cc08b001e305a03bc6810005)) (q (ReplayFast.packedGroup 3 0x15b4005858f024a00fc00e8039101600dc00387a5007a0542003c049212253dc037800f0fb60082001c04f00123a940088003000e131408740079da63b940038017003a043c01286a708010046856800380160024752804f00da000c74480231dca004c00b8563003a115476f80711db5002e036804f0ada004c00b922f08ca00cc00f8011098a0dd41cd802d00b600942c6801500163c642bb403587363efc08c9086803f48bc036804f0ada004c00b803f08ca00cc00884c5021e00d40169087003e163400a800b1baa042c13e403b804e01b2006c3a7001a3ef200cc46b0031006e00d8026803b01b400e8007007e) (q (ReplayFast.packedGroup 2 0x3a003c00305ce15b4036801b08e6118c0188475005e004c00b83970762163c08380251016054c13480ad028e022413e4005800614d427e801c80070014856810f000601b42628026800b000c01d806d000a004c00b804f08ca007c1cd8025008e10b40144003809e0024254806d0006003402880350026) (ReplayFast.packedGroup 1 0x8003216a00640368003005604c49a54003800a000c173856d00da006c23984750026005c01380071dba1d841cd8051217e163c40580210852)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34019 : (runProg 6 (evenMask 217) (s34019,get4 s34019 0) p34019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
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
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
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
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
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
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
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
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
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
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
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
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h68 h76 h82 h86 h88 h90 h92 h100 h102 h104 h106 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34019 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3660,(R (R Z7313 u88 88) u104 104),(R u1 Z4 1)⟩,⟨Z976,Z4889,Z976,Z976⟩,⟨Z1983,Z5748,Z1983,Z1983⟩,⟨(R u63 Z2826 63),Z6567,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z3863,(R Z7500 u88 88),(R u102 Z282 102)⟩,⟨(R u22 Z1197 22),(R Z5032 u76 76),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u106 Z2188 106),(R (R Z6004 u68 68) u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u106 (R u90 Z3007 90) 106),Z6712,(R u106 (R u90 Z3007 90) 106),(R u106 (R u90 Z3007 90) 106)⟩⟩,⟨⟨(R u15 Z513 15),Z4244,(R Z7633 u92 92),(R u15 Z513 15)⟩,⟨Z1496,Z5209,Z1496,Z1496⟩,⟨(R u106 Z2387 106),Z6152,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3197,(R Z6835 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),(R Z4739 u76 76),Z7736,(R u15 Z735 15)⟩,⟨Z1809,Z5496,Z1809,Z1809⟩,⟨(R u49 Z2597 49),(R Z6384 u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3412,Z6983,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7395,(R u1 Z39 1)⟩,⟨Z1065,(R Z4908 u76 76),Z1065,Z1065⟩,⟨(R u36 Z2037 36),Z5835,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2880,Z6612,Z2880,Z2880⟩⟩,⟨⟨(R u79 Z344 79),Z3902,(R Z7516 u88 88),(R u79 Z344 79)⟩,⟨(R u90 Z1271 90),(R Z5054 u76 76),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2237,Z6038,Z2237,Z2237⟩,⟨(R u127 Z3062 127),(R Z6729 u68 68),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z587,Z4452,(R Z7656 u92 92),Z587⟩,⟨Z1530,Z5257,Z1530,Z1530⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6256,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3232 63),(R (R Z6863 u68 68) u104 104),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4766,(R Z7781 u104 104),(R u79 Z753 79)⟩,⟨(R u36 Z1828 36),Z5600,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2652,(R Z6450 u92 92),Z2652,Z2652⟩,⟨Z3463,(R Z7020 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R Z7424 u92 92),(R u65 Z126 65)⟩,⟨(R u22 Z1100 22),(R Z4933 u76 76),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u106 Z2110 106),Z5868,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u49 Z2929 49),Z6654,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4044,(R Z7535 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨Z1343,Z5116,Z1343,Z1343⟩,⟨(R u106 Z2271 106),Z6082,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3099,(R Z6783 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z657 79),Z4531,(R Z7683 u92 92),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5307,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2515 49),Z6314,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3259 127),Z6921,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4808,(R Z7832 u104 104),(R u79 Z787 79)⟩,⟨Z1885,Z5649,Z1885,Z1885⟩,⟨(R Z2697 u100 100),(R Z6490 u92 92),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3547,(R Z7087 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3823,Z7458,(R u1 Z212 1)⟩,⟨(R Z1179 u88 88),(R Z4987 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2170 106),(R (R Z5974 u68 68) u88 88),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2987 u26 26),Z6684,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z455,Z4140,(R Z7553 u88 88),Z455⟩,⟨Z1411,Z5146,Z1411,Z1411⟩,⟨Z2352,(R Z6116 u88 88),Z2352,Z2352⟩,⟨(R u127 Z3153 127),(R (R Z6803 u68 68) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z712,Z4684,Z7710,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5451,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6356 u88 88) u92 92),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3320,(R Z6953 u88 88),Z3320,Z3320⟩⟩,⟨⟨Z940,Z4846,Z940,Z940⟩,⟨(R u102 Z1957 102),Z5726,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2750,Z6535,Z2750,Z2750⟩,⟨Z3596,Z7124,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3680,(R Z7318 u88 88),(R u65 Z19 65)⟩,⟨Z980,Z4893,Z980,Z980⟩,⟨Z2001,Z5752,Z2001,Z2001⟩,⟨(R u127 Z2841 127),Z6584,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3873,(R (R Z7504 u88 88) u92 92),(R Z294 u86 86)⟩,⟨Z1201,(R Z5042 u76 76),Z1201,Z1201⟩,⟨Z2197,(R Z6012 u68 68),Z2197,Z2197⟩,⟨(R u106 (R u90 Z3011 90) 106),(R (R Z6717 u68 68) u88 88),(R u106 (R u90 Z3011 90) 106),(R u106 (R u90 Z3011 90) 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4328,(R Z7640 u92 92),(R u15 Z531 15)⟩,⟨(R u22 Z1502 22),Z5218,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z6163,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,⟨Z3201,(R Z6839 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z741 15),(R Z4748 u76 76),(R Z7749 u104 104),(R u15 Z741 15)⟩,⟨(R Z1814 u100 100),Z5501,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2610 49),(R Z6394 u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3418,Z6989,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R Z7400 u88 88),(R u65 Z66 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4915 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨(R u36 Z2047 36),Z5854,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2884,Z6623,Z2884,Z2884⟩⟩,⟨⟨Z366,Z3984,(R Z7520 u88 88),Z366⟩,⟨Z1280,Z5061,Z1280,Z1280⟩,⟨Z2242,Z6052,Z2242,Z2242⟩,⟨Z3073,(R (R Z6741 u68 68) u104 104),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z619 15),Z4468,(R (R Z7660 u92 92) u104 104),(R u15 Z619 15)⟩,⟨(R u90 Z1538 90),Z5266,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2475,Z6284,Z2475,Z2475⟩,⟨(R u63 Z3236 63),(R (R Z6867 u68 68) u104 104),(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨Z758,Z4772,Z7794,Z758⟩,⟨(R u36 Z1832 36),Z5605,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u36 Z2667 36),(R Z6460 u92 92),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3498,Z7034,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R Z7432 u92 92),(R u65 Z130 65)⟩,⟨Z1130,(R Z4954 u76 76),Z1130,Z1130⟩,⟨(R u106 Z2116 106),Z5872,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2943 113),Z6663,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4064 u76 76),(R (R Z7539 u88 88) u104 104),(R u1 Z411 1)⟩,⟨Z1387,Z5126,Z1387,Z1387⟩,⟨Z2295,Z6091,Z2295,Z2295⟩,⟨(R (R Z3119 u92 92) u128 128),(R Z6790 u68 68),(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z671,Z4541,Z7688,Z671⟩,⟨Z1623,Z5311,Z1623,Z1623⟩,⟨(R u113 Z2526 113),Z6328,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3265 63),Z6936,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z794 79),Z4812,Z7852,(R u79 Z794 79)⟩,⟨(R Z1896 u38 38),Z5659,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2706 49),Z6500,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3560,(R Z7091 u88 88),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3829,(R Z7472 u104 104),(R u65 Z226 65)⟩,⟨(R u22 Z1184 22),(R Z4991 u76 76),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨(R u106 Z2175 106),(R (R Z5982 u68 68) u92 92),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6691,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R Z480 u26 26),Z4168,(R Z7557 u88 88),(R Z480 u26 26)⟩,⟨(R Z1415 u26 26),Z5169,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6126,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨(R u127 Z3164 127),(R (R Z6818 u68 68) u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z717,Z4704,(R Z7716 u104 104),Z717⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5458,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6363 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3327,(R Z6957 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z950,Z4853,Z950,Z950⟩,⟨(R u102 Z1967 102),Z5730,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R Z2774 u38 38),Z6548,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3616,(R Z7153 u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,(R (R Z7336 u92 92) u104 104),(R u65 Z24 65)⟩,⟨Z990,Z4897,Z990,Z990⟩,⟨Z2022,Z5826,Z2022,Z2022⟩,⟨(R u127 Z2850 127),Z6592,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3879,(R (R Z7508 u88 88) u92 92),(R u15 Z320 15)⟩,⟨(R Z1256 u26 26),(R Z5046 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2214,(R Z6019 u68 68),Z2214,Z2214⟩,⟨(R u63 Z3037 63),(R Z6721 u68 68),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4356,(R (R Z7645 u92 92) u104 104),(R u79 Z556 79)⟩,⟨(R u22 Z1509 22),Z5236,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2401,Z6234,Z2401,Z2401⟩,⟨Z3220,(R Z6846 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z745 79),Z4753,Z7761,(R u79 Z745 79)⟩,⟨(R u36 Z1820 36),Z5506,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u113 Z2624 113),Z6408,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3436,Z6998,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3743,(R Z7407 u88 88),(R u65 Z70 65)⟩,⟨(R u22 Z1080 22),(R Z4919 u76 76),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R Z2054 u38 38),Z5858,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6632 u104 104),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z375,Z4003,(R Z7525 u88 88),Z375⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5072,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R u36 Z2250 36),Z6062,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3087,(R (R Z6767 u68 68) u92 92),Z3087,Z3087⟩⟩,⟨⟨(R u15 Z632 15),Z4496,(R (R Z7670 u92 92) u104 104),(R u15 Z632 15)⟩,⟨(R Z1550 u86 86),Z5290,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2479,(R Z6294 u88 88),Z2479,Z2479⟩,⟨(R u63 Z3242 63),(R Z6876 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4781,(R Z7799 u104 104),(R u15 Z762 15)⟩,⟨(R u36 Z1836 36),Z5629,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2682,(R Z6472 u92 92),Z2682,Z2682⟩,⟨Z3505,(R Z7070 u92 92),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3773,(R Z7437 u104 104),(R u36 Z159 36)⟩,⟨Z1148,(R Z4962 u76 76),Z1148,Z1148⟩,⟨Z2135,(R Z5956 u68 68),Z2135,Z2135⟩,⟨(R u113 Z2955 113),Z6671,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4092 u76 76),(R Z7545 u88 88),(R u1 Z426 1)⟩,⟨(R Z1392 u92 92),Z5135,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2319,Z6098,Z2319,Z2319⟩,⟨Z3124,(R (R Z6795 u68 68) u88 88),Z3124,Z3124⟩⟩,⟨⟨Z691,Z4552,Z7695,Z691⟩,⟨Z1630,Z5438,Z1630,Z1630⟩,⟨(R u113 Z2531 113),Z6336,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3269 63),Z6944,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4833,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1901 102),Z5681,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2731 113),Z6516,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3578,Z7103,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3842,(R (R Z7489 u88 88) u92 92),(R u65 Z239 65)⟩,⟨Z1189,(R Z5006 u76 76),Z1189,Z1189⟩,⟨(R u106 Z2179 106),(R Z5990 u68 68),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z2997 106),Z6699,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z4184,(R Z7561 u88 88),(R (R Z485 u26 26) u42 42)⟩,⟨Z1470,Z5184,Z1470,Z1470⟩,⟨Z2378,Z6136,Z2378,Z2378⟩,⟨Z3177,(R (R Z6825 u68 68) u92 92),Z3177,Z3177⟩⟩,⟨⟨Z721,Z4720,Z7725,Z721⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5462,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u113 Z2572 113),(R Z6370 u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3357,(R Z6973 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z961,Z4857,Z961,Z961⟩,⟨(R (R u102 Z1971 102) u104 104),Z5740,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u102 Z2791 102),Z6556,(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3620,Z7165,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3703,Z7344,(R u65 Z30 65)⟩,⟨(R u22 Z1025 22),Z4901,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2028 u104 104),Z5831,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2871,(R Z6604 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u79 Z335 79),Z3883,(R Z7512 u88 88),(R u79 Z335 79)⟩,⟨(R u90 Z1264 90),(R Z5050 u76 76),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2229,(R Z6027 u68 68),Z2229,Z2229⟩,⟨(R u127 Z3051 127),(R Z6725 u68 68),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z579,Z4424,(R Z7650 u92 92),Z579⟩,⟨Z1516,Z5245,Z1516,Z1516⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6244,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3225 u128 128),(R Z6853 u68 68),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),Z4760,(R Z7777 u104 104),(R u79 Z749 79)⟩,⟨(R u36 Z1824 36),Z5594,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2635 113),Z6430,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3455,Z7007,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3756,Z7413,(R u1 Z91 1)⟩,⟨(R u22 Z1090 22),(R Z4926 u76 76),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨(R Z2104 u42 42),Z5863,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2912,(R Z6644 u104 104),Z2912,Z2912⟩⟩,⟨⟨Z379,Z4028,(R Z7530 u88 88),Z379⟩,⟨(R u90 Z1333 90),Z5098,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u36 Z2260 36),(R Z6076 u104 104),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3094,(R (R Z6779 u68 68) u88 88),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R Z7679 u92 92),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5301,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2503 u128 128),Z6306,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R u127 Z3255 127),(R Z6889 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4801,(R Z7826 u104 104),(R u15 Z766 15)⟩,⟨(R u36 Z1842 36),Z5644,(R u36 Z1842 36),(R u36 Z1842 36)⟩,⟨Z2691,(R Z6480 u92 92),Z2691,Z2691⟩,⟨Z3536,(R (R Z7083 u88 88) u92 92),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z194,Z3810,Z7442,Z194⟩,⟨Z1168,(R Z4979 u76 76),Z1168,Z1168⟩,⟨(R u106 Z2166 106),(R Z5968 u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z2965,Z6679,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z441 65),(R Z4112 u76 76),(R (R Z7549 u88 88) u104 104),(R u65 Z441 65)⟩,⟨Z1401,Z5142,Z1401,Z1401⟩,⟨Z2345,Z6108,Z2345,Z2345⟩,⟨(R u63 Z3128 63),(R (R (R Z6799 u68 68) u88 88) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z695,Z4640,Z7703,Z695⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z5442,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2537 113),Z6346,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3273 63),(R Z6949 u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z917,Z4837,Z917,Z917⟩,⟨Z1913,Z5702,Z1913,Z1913⟩,⟨(R u113 Z2739 113),Z6528,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3591,Z7120,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u22 Z259 22),Z3854,(R Z7496 u88 88),(R u22 Z259 22)⟩,⟨(R u22 Z1193 22),(R Z5010 u76 76),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u106 Z2184 106),(R Z5996 u68 68),(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u106 Z3003 106),Z6704,(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u106 Z503 106),Z4212,(R Z7565 u88 88),(R u106 Z503 106)⟩,⟨Z1482,Z5189,Z1482,Z1482⟩,⟨(R u102 Z2382 102),Z6147,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3188,(R Z6830 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z728 15),(R Z4733 u76 76),Z7731,(R u15 Z728 15)⟩,⟨(R u36 Z1772 36),Z5486,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6378 u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3394,(R Z6979 u92 92),Z3394,Z3394⟩⟩,⟨⟨(R Z967 u81 81),Z4879,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1975 102),Z5744,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2806,Z6562,Z2806,Z2806⟩,⟨Z3641,Z7298,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7315 u88 88),(R u1 Z5 1)⟩,⟨Z977,Z4890,Z977,Z977⟩,⟨Z1989,Z5749,Z1989,Z1989⟩,⟨(R u127 Z2834 127),Z6568,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z286 102),Z3864,(R (R Z7501 u88 88) u92 92),(R u102 Z286 102)⟩,⟨(R u22 Z1198 22),(R Z5033 u76 76),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2189,(R Z6008 u68 68),Z2189,Z2189⟩,⟨(R u106 Z3008 106),(R Z6713 u68 68),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z517 15),Z4252,(R (R Z7636 u92 92) u104 104),(R u15 Z517 15)⟩,⟨Z1497,Z5210,Z1497,Z1497⟩,⟨(R u102 Z2388 102),Z6156,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3198,(R Z6836 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z737 15),(R Z4740 u76 76),Z7737,(R u15 Z737 15)⟩,⟨Z1811,Z5497,Z1811,Z1811⟩,⟨(R u49 Z2598 49),(R Z6386 u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3413,(R Z6985 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3721,Z7397,(R u1 Z40 1)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4909 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2038,Z5836,Z2038,Z2038⟩,⟨Z2881,Z6615,Z2881,Z2881⟩⟩,⟨⟨(R u79 Z346 79),Z3922,(R Z7517 u88 88),(R u79 Z346 79)⟩,⟨Z1273,(R Z5055 u76 76),Z1273,Z1273⟩,⟨Z2238,Z6042,Z2238,Z2238⟩,⟨(R u127 Z3063 127),(R Z6730 u68 68),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z588,Z4456,(R Z7657 u92 92),Z588⟩,⟨(R u90 Z1532 90),Z5260,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2454,Z6272,Z2454,Z2454⟩,⟨(R u63 Z3233 63),(R (R Z6864 u68 68) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4767,Z7784,(R u79 Z754 79)⟩,⟨(R u36 Z1829 36),Z5602,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u36 Z2661 36),(R Z6452 u92 92),(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3464,(R Z7021 u104 104),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R (R Z7427 u92 92) u104 104),(R u65 Z127 65)⟩,⟨(R u22 (R Z1101 u18 18) 22),(R Z4934 u76 76),(R u22 (R Z1101 u18 18) 22),(R u22 (R Z1101 u18 18) 22)⟩,⟨(R u106 Z2112 106),Z5869,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u49 Z2930 49),Z6655,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),Z4048,(R Z7536 u88 88),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨Z1364,Z5123,Z1364,Z1364⟩,⟨Z2274,Z6083,Z2274,Z2274⟩,⟨Z3105,(R Z6784 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z658 79),Z4532,(R Z7684 u92 92),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5308,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2518 49),Z6318,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3260 127),(R Z6932 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4809,Z7846,(R u79 Z788 79)⟩,⟨(R Z1892 u38 38),Z5650,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R Z2698 u100 100),(R Z6492 u92 92),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3553,(R (R Z7088 u88 88) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3826,Z7459,(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),(R Z4988 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2171 106),(R (R Z5975 u68 68) u88 88),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6686,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z459,Z4144,(R Z7554 u88 88),Z459⟩,⟨Z1412,Z5147,Z1412,Z1412⟩,⟨Z2358,Z6120,Z2358,Z2358⟩,⟨(R u127 Z3154 127),(R (R Z6804 u68 68) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z713,Z4692,(R Z7712 u104 104),Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5452,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),(R Z6358 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3323,(R Z6954 u88 88),Z3323,Z3323⟩⟩,⟨⟨Z941,Z4847,Z941,Z941⟩,⟨(R u102 Z1958 102),Z5727,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2753,Z6536,Z2753,Z2753⟩,⟨Z3613,Z7126,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3683,(R Z7319 u88 88),(R u65 Z20 65)⟩,⟨Z987,Z4894,Z987,Z987⟩,⟨Z2002,Z5823,Z2002,Z2002⟩,⟨(R u127 Z2846 127),Z6588,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z300,Z3874,(R (R (R Z7505 u88 88) u92 92) u104 104),Z300⟩,⟨Z1202,(R Z5043 u76 76),Z1202,Z1202⟩,⟨Z2203,(R Z6015 u68 68),Z2203,Z2203⟩,⟨Z3018,(R Z6718 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4340,(R Z7641 u92 92),(R u79 Z550 79)⟩,⟨Z1503,Z5219,Z1503,Z1503⟩,⟨(R u106 (R u102 Z2392 102) 106),Z6164,(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,⟨Z3203,(R (R Z6841 u68 68) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z742 79),(R Z4749 u76 76),(R Z7751 u104 104),(R u79 Z742 79)⟩,⟨(R Z1815 u100 100),Z5503,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2621 113),(R Z6398 u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3420,Z6990,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3735,(R Z7401 u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R Z1075 u81 81),(R Z4916 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u36 Z2048 36),Z5855,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z2885,Z6624,Z2885,Z2885⟩⟩,⟨⟨Z369,Z3992,(R Z7521 u88 88),Z369⟩,⟨(R Z1287 u81 81),Z5062,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u36 Z2247 36),(R Z6056 u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3075,(R Z6746 u68 68),Z3075,Z3075⟩⟩,⟨⟨(R u15 Z621 15),Z4472,(R (R Z7667 u92 92) u104 104),(R u15 Z621 15)⟩,⟨(R u90 Z1539 90),Z5267,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨Z2476,Z6286,Z2476,Z2476⟩,⟨(R u63 Z3237 63),(R (R Z6868 u68 68) u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4773,Z7795,(R u15 Z759 15)⟩,⟨(R u36 Z1833 36),Z5606,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2669,(R Z6464 u92 92),Z2669,Z2669⟩,⟨Z3500,Z7053,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3767,(R Z7433 u92 92),(R Z139 u68 68)⟩,⟨Z1135,(R Z4955 u76 76),Z1135,Z1135⟩,⟨(R u106 Z2119 106),Z5935,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u113 Z2946 113),Z6664,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4072 u76 76),(R Z7541 u88 88),(R u1 Z414 1)⟩,⟨(R Z1388 u92 92),Z5127,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2300,Z6092,Z2300,Z2300⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6791 u68 68),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z688,Z4543,(R Z7690 u104 104),Z688⟩,⟨Z1624,Z5312,Z1624,Z1624⟩,⟨(R u113 Z2527 113),Z6330,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3266 63),Z6937,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z810 u76 76),Z4826,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1897,Z5660,Z1897,Z1897⟩,⟨(R u49 Z2707 49),(R Z6508 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3561,(R Z7092 u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3830,Z7483,(R u65 Z227 65)⟩,⟨(R u22 Z1185 22),(R Z5000 u76 76),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨(R u106 Z2176 106),(R (R Z5984 u68 68) u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2992,Z6692,Z2992,Z2992⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4172,(R Z7558 u88 88),(R (R Z482 u26 26) u42 42)⟩,⟨Z1447,Z5171,Z1447,Z1447⟩,⟨(R u106 Z2375 106),Z6128,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3165 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z718,Z4708,Z7719,Z718⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5459,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6364 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3351,(R Z6958 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z951,Z4854,Z951,Z951⟩,⟨(R u102 Z1968 102),Z5731,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2781,Z6551,Z2781,Z2781⟩,⟨Z3617,(R Z7155 u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3690,(R Z7340 u92 92),(R u65 Z25 65)⟩,⟨(R u82 Z1000 82),Z4898,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R Z2024 u104 104),Z5827,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2852 127),Z6594,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3880,(R (R Z7509 u88 88) u92 92),(R u79 Z328 79)⟩,⟨(R Z1259 u26 26),(R Z5047 u76 76),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2217,(R Z6020 u68 68),Z2217,Z2217⟩,⟨(R u127 Z3045 127),(R Z6722 u68 68),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4360,(R Z7647 u92 92),(R u79 Z557 79)⟩,⟨Z1510,Z5239,Z1510,Z1510⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3221,(R (R Z6849 u68 68) u104 104),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z746 79),Z4755,Z7764,(R u79 Z746 79)⟩,⟨(R u36 Z1821 36),Z5507,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u113 Z2632 113),Z6410,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3437,Z6999,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3745,(R Z7408 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u22 Z1084 22),(R Z4920 u76 76),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2083,Z5859,Z2083,Z2083⟩,⟨(R (R (R Z2909 u88 88) u104 104) u128 128),(R Z6636 u104 104),(R (R (R Z2909 u88 88) u104 104) u128 128),(R (R (R Z2909 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z376,Z4004,(R Z7526 u88 88),Z376⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5089,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R u36 Z2251 36),Z6064,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3089,(R Z6768 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u15 Z633 15),Z4500,(R (R Z7671 u92 92) u104 104),(R u15 Z633 15)⟩,⟨Z1553,Z5291,Z1553,Z1553⟩,⟨Z2493,(R Z6296 u88 88),Z2493,Z2493⟩,⟨(R u63 Z3247 63),(R Z6881 u68 68),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4782,(R Z7820 u104 104),(R u15 Z763 15)⟩,⟨(R u36 Z1837 36),Z5630,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2684,(R Z6474 u92 92),Z2684,Z2684⟩,⟨Z3527,Z7071,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3774,Z7439,(R u36 Z160 36)⟩,⟨Z1151,(R Z4963 u76 76),Z1151,Z1151⟩,⟨(R u106 Z2163 106),(R Z5960 u68 68),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u113 Z2956 113),Z6672,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4100 u76 76),(R (R Z7546 u88 88) u104 104),(R u65 Z434 65)⟩,⟨Z1393,Z5136,Z1393,Z1393⟩,⟨Z2342,Z6099,Z2342,Z2342⟩,⟨(R u63 Z3125 63),(R (R Z6796 u68 68) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z692,Z4628,(R Z7698 u104 104),Z692⟩,⟨Z1631,Z5439,Z1631,Z1631⟩,⟨(R u113 Z2532 113),Z6338,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3270 63),(R Z6946 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u90 (R u82 Z904 82) 90),Z4834,(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,⟨(R u102 Z1905 102),Z5694,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2732 113),Z6518,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3579,(R (R Z7111 u92 92) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z244,Z3845,(R Z7491 u88 88),Z244⟩,⟨Z1190,(R Z5007 u76 76),Z1190,Z1190⟩,⟨(R u106 Z2180 106),(R Z5991 u68 68),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u90 Z2998 90),Z6700,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u90 Z491 90),Z4188,(R Z7562 u88 88),(R u90 Z491 90)⟩,⟨Z1471,Z5185,Z1471,Z1471⟩,⟨(R u106 (R u102 Z2379 102) 106),Z6139,(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,⟨Z3182,(R (R Z6826 u68 68) u92 92),Z3182,Z3182⟩⟩,⟨⟨Z722,Z4724,Z7726,Z722⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5463,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u113 Z2573 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3375,(R (R Z6975 u92 92) u104 104),Z3375,Z3375⟩⟩,⟨⟨(R Z964 u81 81),Z4858,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R (R u102 Z1972 102) u104 104),Z5741,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u102 Z2793 102),Z6558,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3632,Z7170,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3704,Z7348,(R u65 Z32 65)⟩,⟨(R u22 Z1026 22),Z4902,(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2029,Z5832,Z2029,Z2029⟩,⟨Z2872,Z6607,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z340 79),Z3884,(R Z7513 u88 88),(R u79 Z340 79)⟩,⟨(R u90 Z1265 90),(R Z5051 u76 76),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2230,(R Z6028 u68 68),Z2230,Z2230⟩,⟨(R u127 Z3056 127),(R Z6726 u68 68),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z580,Z4428,(R Z7652 u92 92),Z580⟩,⟨(R u22 Z1520 22),Z5247,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6246 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3226 u128 128),(R Z6854 u68 68),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u79 Z750 79),Z4763,(R Z7778 u104 104),(R u79 Z750 79)⟩,⟨(R u36 Z1825 36),Z5595,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u113 Z2636 113),Z6432,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7017 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3758,Z7414,(R u1 Z92 1)⟩,⟨(R u22 Z1091 22),(R Z4929 u76 76),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨(R Z2105 u42 42),Z5864,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2920 49),(R Z6646 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4032,(R (R Z7532 u88 88) u104 104),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5099,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨Z2261,Z6078,Z2261,Z2261⟩,⟨Z3095,(R Z6780 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z647 79),Z4521,(R Z7680 u92 92),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5303,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6308,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨(R u127 Z3256 127),Z6890,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4802,(R Z7828 u104 104),(R u15 Z767 15)⟩,⟨(R u36 Z1843 36),Z5646,(R u36 Z1843 36),(R u36 Z1843 36)⟩,⟨(R Z2694 u100 100),(R Z6484 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3538,(R Z7084 u88 88),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3813,Z7444,(R u1 Z200 1)⟩,⟨Z1171,(R Z4980 u76 76),Z1171,Z1171⟩,⟨(R u106 Z2167 106),(R Z5970 u68 68),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2966,Z6680,Z2966,Z2966⟩⟩,⟨⟨(R u65 Z447 65),(R Z4116 u76 76),(R (R Z7550 u88 88) u104 104),(R u65 Z447 65)⟩,⟨Z1402,Z5143,Z1402,Z1402⟩,⟨Z2347,Z6110,Z2347,Z2347⟩,⟨(R u63 Z3140 63),(R (R Z6800 u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z705,Z4648,(R Z7705 u104 104),Z705⟩,⟨Z1659,Z5443,Z1659,Z1659⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6348,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u63 Z3274 63),(R Z6950 u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z922,Z4838,Z922,Z922⟩,⟨Z1923,Z5703,Z1923,Z1923⟩,⟨(R u113 Z2743 113),Z6530,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3593,(R Z7121 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u22 Z261 22),Z3858,(R Z7497 u88 88),(R u22 Z261 22)⟩,⟨(R u22 Z1194 22),(R Z5011 u76 76),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨(R u106 Z2185 106),(R Z5998 u68 68),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u90 Z3004 90),Z6708,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z4224,(R Z7566 u88 88),(R u106 (R u90 Z504 90) 106)⟩,⟨Z1491,Z5190,Z1491,Z1491⟩,⟨(R u102 Z2383 102),Z6148,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3194,(R (R Z6832 u68 68) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z730 15),(R Z4734 u76 76),Z7732,(R u15 Z730 15)⟩,⟨(R u36 Z1774 36),Z5487,(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R Z6380 u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3395,(R Z6980 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R Z969 u81 81),Z4880,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5745,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u63 Z2814 63),Z6563,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3652,(R (R Z7308 u88 88) u92 92),Z3652,Z3652⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3665,(R Z7316 u88 88),(R u1 Z12 1)⟩,⟨Z978,Z4891,Z978,Z978⟩,⟨Z1990,Z5750,Z1990,Z1990⟩,⟨(R u127 Z2837 127),(R Z6574 u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u102 Z288 102),Z3866,(R (R Z7502 u88 88) u92 92),(R u102 Z288 102)⟩,⟨Z1199,(R Z5034 u76 76),Z1199,Z1199⟩,⟨Z2191,(R Z6010 u68 68),Z2191,Z2191⟩,⟨(R u90 Z3009 90),(R Z6715 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z518 15),Z4320,(R Z7638 u92 92),(R u15 Z518 15)⟩,⟨Z1499,Z5211,Z1499,Z1499⟩,⟨(R u102 Z2389 102),Z6159,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3199,(R Z6837 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z738 15),(R Z4745 u76 76),Z7738,(R u15 Z738 15)⟩,⟨(R Z1812 u100 100),Z5499,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2607 49),(R Z6388 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3415,Z6987,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3722,(R Z7398 u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4910 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2039,Z5837,Z2039,Z2039⟩,⟨Z2882,Z6618,Z2882,Z2882⟩⟩,⟨⟨Z353,(R Z3976 u76 76),(R Z7518 u88 88),Z353⟩,⟨Z1274,(R Z5056 u76 76),Z1274,Z1274⟩,⟨Z2240,Z6043,Z2240,Z2240⟩,⟨Z3068,(R (R Z6734 u68 68) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z590,Z4460,(R Z7658 u92 92),Z590⟩,⟨(R u90 Z1533 90),Z5264,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2465,Z6276,Z2465,Z2465⟩,⟨(R u63 Z3234 63),(R (R Z6865 u68 68) u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z755 79),Z4769,Z7788,(R u79 Z755 79)⟩,⟨(R u36 Z1830 36),Z5603,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u36 Z2664 36),(R Z6454 u92 92),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3465,Z7028,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7429 u92 92),(R u65 Z128 65)⟩,⟨(R u22 (R Z1102 u18 18) 22),(R Z4935 u76 76),(R u22 (R Z1102 u18 18) 22),(R u22 (R Z1102 u18 18) 22)⟩,⟨(R u106 Z2113 106),Z5870,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u49 Z2932 49),Z6656,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4052 u76 76),(R Z7537 u88 88),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨Z1366,Z5124,Z1366,Z1366⟩,⟨(R u106 Z2280 106),Z6088,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3111,(R Z6788 u68 68),Z3111,Z3111⟩⟩,⟨⟨(R u79 Z659 79),Z4536,(R Z7685 u92 92),(R u79 Z659 79)⟩,⟨Z1606,Z5309,Z1606,Z1606⟩,⟨(R u49 Z2524 49),(R Z6322 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3261 127),(R Z6934 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4810,Z7848,(R u79 Z792 79)⟩,⟨(R Z1893 u38 38),Z5651,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2699 u100 100),Z6494,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3557,(R Z7089 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3827,(R Z7470 u104 104),(R u65 Z221 65)⟩,⟨Z1181,(R Z4989 u76 76),Z1181,Z1181⟩,⟨(R u106 Z2173 106),(R (R Z5976 u68 68) u88 88),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6687,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z460,Z4148,(R Z7555 u88 88),Z460⟩,⟨Z1413,Z5167,Z1413,Z1413⟩,⟨Z2364,(R Z6124 u92 92),Z2364,Z2364⟩,⟨(R u127 Z3162 127),(R (R Z6805 u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z714,Z4696,(R Z7714 u104 104),Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5453,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),(R Z6360 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3324,(R Z6955 u88 88),Z3324,Z3324⟩⟩,⟨⟨Z948,Z4848,Z948,Z948⟩,⟨(R u102 Z1959 102),Z5728,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u22 Z2757 22),Z6540,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3614,Z7131,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3684,(R Z7332 u92 92),(R u65 Z21 65)⟩,⟨Z988,Z4895,Z988,Z988⟩,⟨Z2015,Z5824,Z2015,Z2015⟩,⟨(R u127 Z2847 127),Z6590,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3875,(R (R Z7506 u88 88) u92 92),(R u15 Z308 15)⟩,⟨Z1207,(R Z5044 u76 76),Z1207,Z1207⟩,⟨Z2204,(R Z6016 u68 68),Z2204,Z2204⟩,⟨(R u63 Z3024 63),(R (R Z6719 u68 68) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4348,(R Z7642 u92 92),(R u79 Z551 79)⟩,⟨Z1504,Z5220,Z1504,Z1504⟩,⟨(R u106 Z2393 106),Z6167,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3208,(R Z6843 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z743 79),(R Z4750 u76 76),(R Z7752 u104 104),(R u79 Z743 79)⟩,⟨Z1817,Z5504,Z1817,Z1817⟩,⟨(R u113 Z2622 113),(R Z6400 u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3432,Z6991,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R Z7402 u88 88),(R u65 Z68 65)⟩,⟨(R u22 Z1078 22),(R Z4917 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u36 Z2049 36),Z5856,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨Z2886,Z6627,Z2886,Z2886⟩⟩,⟨⟨Z372,Z4000,(R Z7522 u88 88),Z372⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5070,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2248,Z6058,Z2248,Z2248⟩,⟨Z3085,(R Z6764 u68 68),Z3085,Z3085⟩⟩,⟨⟨(R u15 Z622 15),Z4484,(R (R Z7668 u92 92) u104 104),(R u15 Z622 15)⟩,⟨Z1542,Z5288,Z1542,Z1542⟩,⟨Z2477,Z6290,Z2477,Z2477⟩,⟨(R u63 Z3238 63),(R Z6871 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z760 15),Z4776,Z7796,(R u15 Z760 15)⟩,⟨(R u36 Z1834 36),Z5607,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2678,(R (R Z6466 u92 92) u104 104),Z2678,Z2678⟩,⟨Z3501,(R Z7068 u88 88),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3769,Z7434,(R u36 Z150 36)⟩,⟨Z1136,(R Z4958 u76 76),Z1136,Z1136⟩,⟨Z2121,Z5942,Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6667,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4076 u76 76),(R Z7542 u88 88),(R u1 Z415 1)⟩,⟨(R Z1389 u92 92),Z5130,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2312,Z6094,Z2312,Z2312⟩,⟨(R (R Z3122 u92 92) u128 128),(R (R Z6793 u68 68) u88 88),(R (R Z3122 u92 92) u128 128),(R (R Z3122 u92 92) u128 128)⟩⟩,⟨⟨Z689,Z4544,Z7693,Z689⟩,⟨Z1627,Z5431,Z1627,Z1627⟩,⟨(R u113 Z2528 113),Z6332,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3267 63),(R Z6939 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4827,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1899 102),Z5661,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u49 Z2719 49),Z6510,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3572,(R Z7093 u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3831,Z7485,(R u65 Z232 65)⟩,⟨(R u22 Z1186 22),(R Z5001 u76 76),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨(R u106 Z2177 106),(R Z5986 u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u106 Z2994 106),Z6695,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4176,(R Z7559 u88 88),(R (R Z483 u26 26) u42 42)⟩,⟨Z1452,Z5181,Z1452,Z1452⟩,⟨(R u102 Z2376 102),Z6130,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3166 127),(R (R Z6820 u68 68) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z719,Z4712,Z7721,Z719⟩,⟨Z1712,Z5460,Z1712,Z1712⟩,⟨(R u113 Z2570 113),(R Z6366 u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3352,(R Z6971 u92 92),Z3352,Z3352⟩⟩,⟨⟨Z952,Z4855,Z952,Z952⟩,⟨(R u102 Z1969 102),Z5738,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 Z2782 102),Z6552,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3618,(R Z7156 u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3697,(R Z7341 u92 92),(R u65 Z27 65)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z4899,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨(R Z2025 u104 104),Z5828,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2855,Z6596,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z331 79),Z3881,(R (R Z7510 u88 88) u92 92),(R u79 Z331 79)⟩,⟨(R Z1260 u26 26),(R Z5048 u76 76),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2223,(R Z6022 u68 68),Z2223,Z2223⟩,⟨(R u127 Z3049 127),(R Z6723 u68 68),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4364,(R Z7648 u92 92),(R Z562 u76 76)⟩,⟨(R u22 Z1514 22),Z5243,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6240 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3223,(R Z6850 u68 68),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z747 79),Z4756,Z7766,(R u79 Z747 79)⟩,⟨(R u36 Z1822 36),Z5508,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u113 Z2633 113),Z6412,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3439,(R Z7002 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z88,Z3746,(R Z7409 u88 88),Z88⟩,⟨(R u22 Z1085 22),(R Z4922 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2095,Z5860,Z2095,Z2095⟩,⟨(R (R (R Z2910 u88 88) u104 104) u128 128),(R Z6640 u104 104),(R (R (R Z2910 u88 88) u104 104) u128 128),(R (R (R Z2910 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z377,Z4008,(R Z7528 u88 88),Z377⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5091,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨Z2252,Z6066,Z2252,Z2252⟩,⟨Z3091,(R Z6769 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z634 15),Z4504,(R (R Z7672 u92 92) u104 104),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5299,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6302 u92 92),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨(R u127 Z3253 127),(R Z6882 u68 68),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4783,(R Z7824 u104 104),(R u15 Z764 15)⟩,⟨(R u36 Z1838 36),Z5640,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨Z2686,(R Z6476 u92 92),Z2686,Z2686⟩,⟨Z3528,Z7077,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3794,Z7440,(R u36 Z161 36)⟩,⟨Z1153,(R Z4964 u76 76),Z1153,Z1153⟩,⟨(R u106 Z2164 106),(R Z5966 u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u113 Z2958 113),Z6675,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4104 u76 76),(R (R Z7547 u88 88) u104 104),(R u65 Z437 65)⟩,⟨Z1399,Z5137,Z1399,Z1399⟩,⟨Z2343,Z6100,Z2343,Z2343⟩,⟨(R u63 Z3126 63),(R (R Z6797 u68 68) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z693,Z4632,Z7701,Z693⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z5440,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2534 113),Z6339,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3271 63),(R (R Z6947 u88 88) u92 92),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z4835,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨(R u102 Z1906 102),Z5699,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2733 113),Z6520,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3582,(R Z7116 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z247,Z3847,(R Z7492 u88 88),Z247⟩,⟨Z1191,(R Z5008 u76 76),Z1191,Z1191⟩,⟨(R u106 Z2182 106),(R Z5992 u68 68),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u106 (R u90 Z3001 90) 106),Z6702,(R u106 (R u90 Z3001 90) 106),(R u106 (R u90 Z3001 90) 106)⟩⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4196,(R Z7563 u88 88),(R u106 (R u90 Z495 90) 106)⟩,⟨Z1478,Z5187,Z1478,Z1478⟩,⟨(R u106 Z2380 106),Z6140,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3183,(R (R Z6827 u68 68) u92 92),Z3183,Z3183⟩⟩,⟨⟨Z723,Z4728,Z7728,Z723⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R u113 (R u82 Z2574 82) 113),(R (R Z6375 u88 88) u104 104),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3392,(R Z6977 u92 92),Z3392,Z3392⟩⟩,⟨⟨(R Z965 u81 81),Z4877,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5742,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u102 Z2796 102),Z6559,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3637,(R Z7295 u92 92),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3706,Z7350,(R (R u65 Z34 65) u81 81)⟩,⟨Z1063,Z4903,Z1063,Z1063⟩,⟨(R u36 Z2035 36),Z5833,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2875,Z6610,Z2875,Z2875⟩⟩,⟨⟨(R u79 Z341 79),Z3885,(R Z7514 u88 88),(R u79 Z341 79)⟩,⟨(R u90 Z1267 90),(R Z5052 u76 76),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2235,Z6030,Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R Z6727 u68 68),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z581,Z4440,(R (R Z7653 u92 92) u104 104),Z581⟩,⟨(R u90 Z1527 90),Z5255,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6248 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3227 u128 128),(R Z6855 u68 68),(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u79 Z751 79),Z4764,(R Z7779 u104 104),(R u79 Z751 79)⟩,⟨(R u36 Z1826 36),Z5596,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2645,Z6440,Z2645,Z2645⟩,⟨Z3458,(R Z7018 u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3759,(R Z7416 u104 104),(R u1 Z100 1)⟩,⟨(R u22 Z1092 22),(R Z4931 u76 76),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z2107 u42 42),Z5865,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2921 49),(R Z6648 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4036,(R Z7533 u88 88),(R (R Z401 u68 68) u104 104)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5100,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u36 Z2262 36),Z6079,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3096,(R (R Z6781 u68 68) u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z648 79),Z4523,(R Z7681 u92 92),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5304,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6310,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨(R u127 Z3257 127),(R Z6894 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4805,(R Z7830 u104 104),(R u15 Z768 15)⟩,⟨(R u36 Z1844 36),Z5647,(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨Z2695,(R Z6487 u92 92),Z2695,Z2695⟩,⟨Z3540,(R Z7085 u88 88),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3814,Z7450,(R u1 Z201 1)⟩,⟨(R Z1176 u88 88),(R Z4983 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u106 Z2168 106),(R Z5971 u68 68),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2976,Z6682,Z2976,Z2976⟩⟩,⟨⟨(R u65 Z450 65),(R Z4120 u76 76),(R (R Z7551 u88 88) u104 104),(R u65 Z450 65)⟩,⟨Z1403,Z5144,Z1403,Z1403⟩,⟨Z2348,Z6112,Z2348,Z2348⟩,⟨(R u127 Z3151 127),(R (R Z6801 u68 68) u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,Z4676,Z7707,Z706⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5446,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R Z6350 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R Z6951 u88 88),Z3317,Z3317⟩⟩,⟨⟨Z935,Z4841,Z935,Z935⟩,⟨(R u102 Z1955 102),Z5704,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u113 Z2744 113),Z6532,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3594,Z7122,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z269 u38 38),Z3860,(R Z7498 u88 88),(R Z269 u38 38)⟩,⟨(R u22 Z1195 22),(R Z5030 u76 76),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨(R u106 Z2186 106),(R Z6000 u68 68),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u106 Z3005 106),Z6710,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4232,(R Z7581 u104 104),(R u106 (R u90 Z505 90) 106)⟩,⟨Z1494,Z5191,Z1494,Z1494⟩,⟨(R u106 (R u102 Z2385 102) 106),Z6150,(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,⟨Z3195,(R Z6833 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z732 15),(R Z4736 u76 76),(R Z7734 u104 104),(R u15 Z732 15)⟩,⟨Z1783,Z5494,Z1783,Z1783⟩,⟨Z2594,(R Z6382 u88 88),Z2594,Z2594⟩,⟨Z3397,(R Z6981 u92 92),Z3397,Z3397⟩⟩,⟨⟨Z970,Z4881,Z970,Z970⟩,⟨Z1977,Z5746,Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6564,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,(R Z7310 u88 88),Z3654,Z3654⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R Z7317 u88 88),(R u1 Z18 1)⟩,⟨Z979,Z4892,Z979,Z979⟩,⟨Z1998,Z5751,Z1998,Z1998⟩,⟨(R u127 Z2840 127),Z6580,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z291 102),Z3868,(R (R Z7503 u88 88) u92 92),(R u102 Z291 102)⟩,⟨Z1200,(R Z5035 u76 76),Z1200,Z1200⟩,⟨Z2192,(R Z6011 u68 68),Z2192,Z2192⟩,⟨(R u106 (R u90 Z3010 90) 106),(R Z6716 u68 68),(R u106 (R u90 Z3010 90) 106),(R u106 (R u90 Z3010 90) 106)⟩⟩,⟨⟨(R u15 Z519 15),Z4324,(R Z7639 u92 92),(R u15 Z519 15)⟩,⟨Z1500,Z5214,Z1500,Z1500⟩,⟨Z2390,Z6160,Z2390,Z2390⟩,⟨Z3200,(R Z6838 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z739 15),(R Z4747 u76 76),Z7739,(R u15 Z739 15)⟩,⟨(R Z1813 u100 100),Z5500,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2609 49),(R Z6390 u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3417,Z6988,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3724,(R (R Z7399 u88 88) u92 92),(R u1 Z44 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z4913 u76 76),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2040,Z5853,Z2040,Z2040⟩,⟨Z2883,Z6620,Z2883,Z2883⟩⟩,⟨⟨Z365,Z3980,(R Z7519 u88 88),Z365⟩,⟨Z1277,Z5058,Z1277,Z1277⟩,⟨Z2241,Z6044,Z2241,Z2241⟩,⟨Z3071,(R Z6737 u68 68),Z3071,Z3071⟩⟩,⟨⟨Z618,Z4464,(R Z7659 u92 92),Z618⟩,⟨Z1536,Z5265,Z1536,Z1536⟩,⟨Z2469,Z6280,Z2469,Z2469⟩,⟨(R u63 Z3235 63),(R (R Z6866 u68 68) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4771,Z7792,(R u79 Z757 79)⟩,⟨(R u36 Z1831 36),Z5604,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u36 Z2666 36),(R Z6456 u92 92),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3467,Z7030,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7430 u92 92),(R u65 Z129 65)⟩,⟨Z1129,(R Z4953 u76 76),Z1129,Z1129⟩,⟨(R u106 Z2115 106),Z5871,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2940 113),Z6659,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z406,(R Z4056 u76 76),(R Z7538 u88 88),Z406⟩,⟨Z1382,Z5125,Z1382,Z1382⟩,⟨(R (R Z2293 u76 76) u100 100),Z6090,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨(R Z3118 u128 128),(R Z6789 u68 68),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u79 Z660 79),Z4540,(R Z7687 u92 92),(R u79 Z660 79)⟩,⟨Z1617,Z5310,Z1617,Z1617⟩,⟨(R u113 Z2525 113),Z6326,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R (R u127 Z3263 127) u128 128),Z6935,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨(R u79 Z793 79),Z4811,Z7851,(R u79 Z793 79)⟩,⟨(R Z1894 u38 38),Z5655,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2700,Z6496,Z2700,Z2700⟩,⟨Z3559,(R Z7090 u88 88),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3828,(R Z7471 u104 104),(R u65 Z225 65)⟩,⟨(R u22 Z1183 22),(R Z4990 u76 76),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨(R u106 Z2174 106),(R Z5980 u68 68),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6688,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z470,Z4160,(R Z7556 u88 88),Z470⟩,⟨Z1414,Z5168,Z1414,Z1414⟩,⟨(R (R Z2369 u38 38) u42 42),Z6125,(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨(R u127 Z3163 127),(R Z6807 u68 68),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z715,Z4700,(R Z7715 u104 104),Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5456,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2549 49),(R Z6362 u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z6956 u88 88),Z3325,Z3325⟩⟩,⟨⟨Z949,Z4851,Z949,Z949⟩,⟨(R u102 Z1960 102),Z5729,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u22 Z2768 22),(R Z6544 u104 104),(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3615,Z7139,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,(R Z7333 u92 92),(R u65 Z23 65)⟩,⟨Z989,Z4896,Z989,Z989⟩,⟨Z2016,Z5825,Z2016,Z2016⟩,⟨(R u127 Z2849 127),Z6591,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3878,(R (R Z7507 u88 88) u92 92),(R u15 Z309 15)⟩,⟨Z1235,(R Z5045 u76 76),Z1235,Z1235⟩,⟨Z2212,(R Z6018 u68 68),Z2212,Z2212⟩,⟨(R u63 Z3025 63),(R Z6720 u68 68),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4352,(R Z7643 u92 92),(R u79 Z555 79)⟩,⟨(R u22 Z1508 22),Z5221,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u102 Z2394 102),Z6168,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3212,(R Z6845 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z744 79),Z4751,Z7755,(R u79 Z744 79)⟩,⟨(R u36 Z1819 36),Z5505,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u113 Z2623 113),(R Z6402 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3434,Z6992,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3742,(R (R Z7404 u88 88) u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u22 Z1079 22),(R Z4918 u76 76),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2050,Z5857,Z2050,Z2050⟩,⟨(R (R Z2906 u104 104) u128 128),Z6628,(R (R Z2906 u104 104) u128 128),(R (R Z2906 u104 104) u128 128)⟩⟩,⟨⟨Z374,Z4001,(R (R Z7524 u88 88) u104 104),Z374⟩,⟨(R u90 Z1321 90),Z5071,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2249,Z6060,Z2249,Z2249⟩,⟨Z3086,(R (R Z6765 u68 68) u88 88),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z631 15),Z4492,(R (R Z7669 u92 92) u104 104),(R u15 Z631 15)⟩,⟨(R u90 Z1545 90),Z5289,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2478,Z6292,Z2478,Z2478⟩,⟨(R u63 Z3241 63),(R Z6875 u68 68),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z761 15),Z4780,(R Z7797 u104 104),(R u15 Z761 15)⟩,⟨(R u36 Z1835 36),Z5628,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨Z2680,(R (R Z6468 u92 92) u104 104),Z2680,Z2680⟩,⟨Z3503,Z7069,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3771,Z7435,(R u36 Z156 36)⟩,⟨Z1141,(R Z4960 u76 76),Z1141,Z1141⟩,⟨Z2125,(R Z5954 u68 68),Z2125,Z2125⟩,⟨(R u113 Z2953 113),Z6668,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4080 u76 76),(R Z7544 u88 88),(R u1 Z423 1)⟩,⟨(R Z1390 u92 92),Z5134,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2318,Z6095,Z2318,Z2318⟩,⟨(R (R Z3123 u92 92) u128 128),(R (R (R Z6794 u68 68) u88 88) u92 92),(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨Z690,Z4548,Z7694,Z690⟩,⟨Z1629,Z5432,Z1629,Z1629⟩,⟨(R u113 Z2530 113),Z6334,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3268 63),Z6943,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4830,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1900 102),Z5662,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2727 113),Z6514,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3575,(R Z7094 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3832,Z7486,(R u65 Z237 65)⟩,⟨Z1187,(R Z5004 u76 76),Z1187,Z1187⟩,⟨(R u106 Z2178 106),(R Z5988 u68 68),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u90 Z2995 90),Z6696,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4180,(R Z7560 u88 88),(R (R Z484 u26 26) u42 42)⟩,⟨Z1468,Z5183,Z1468,Z1468⟩,⟨Z2377,Z6132,Z2377,Z2377⟩,⟨Z3175,(R (R (R Z6822 u68 68) u92 92) u104 104),Z3175,Z3175⟩⟩,⟨⟨Z720,Z4716,Z7724,Z720⟩,⟨(R (R Z1737 u38 38) u42 42),Z5461,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R Z6368 u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3355,(R Z6972 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z960,Z4856,Z960,Z960⟩,⟨(R u102 Z1970 102),Z5739,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u102 Z2787 102),Z6553,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3619,Z7159,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3701,Z7343,(R u65 Z28 65)⟩,⟨Z1023,Z4900,Z1023,Z1023⟩,⟨(R Z2027 u104 104),Z5830,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2859,Z6600,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z334 79),Z3882,(R (R Z7511 u88 88) u92 92),(R u79 Z334 79)⟩,⟨(R u90 Z1262 90),(R Z5049 u76 76),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2224,(R Z6024 u68 68),Z2224,Z2224⟩,⟨(R u127 Z3050 127),(R (R Z6724 u68 68) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z569,Z4368,(R Z7649 u92 92),Z569⟩,⟨(R u22 Z1515 22),Z5244,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6242,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3224 u128 128),(R Z6851 u68 68),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z748 79),Z4757,(R Z7776 u104 104),(R u79 Z748 79)⟩,⟨(R u36 Z1823 36),Z5587,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u113 Z2634 113),Z6416,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,Z7006,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3747,(R Z7410 u88 88),(R u1 Z89 1)⟩,⟨(R u22 Z1086 22),(R Z4924 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2096,Z5861,Z2096,Z2096⟩,⟨(R (R (R Z2911 u88 88) u104 104) u128 128),(R Z6642 u104 104),(R (R (R Z2911 u88 88) u104 104) u128 128),(R (R (R Z2911 u88 88) u104 104) u128 128)⟩⟩,⟨⟨Z378,Z4020,(R Z7529 u88 88),Z378⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5094,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨(R u36 Z2259 36),Z6071,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3092,(R Z6776 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z645 79),Z4508,(R Z7678 u92 92),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5300,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2502 u104 104),(R Z6304 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3254 127),(R Z6887 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4800,(R Z7825 u104 104),(R u15 Z765 15)⟩,⟨(R u36 Z1839 36),Z5643,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨Z2688,(R Z6479 u92 92),Z2688,Z2688⟩,⟨Z3531,Z7078,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z162,Z3797,Z7441,Z162⟩,⟨Z1167,(R Z4965 u76 76),Z1167,Z1167⟩,⟨(R u106 Z2165 106),(R Z5967 u68 68),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨Z2961,Z6676,Z2961,Z2961⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u76 76),(R (R Z7548 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1400,Z5140,Z1400,Z1400⟩,⟨Z2344,Z6106,Z2344,Z2344⟩,⟨(R u63 Z3127 63),(R (R Z6798 u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z694,Z4636,Z7702,Z694⟩,⟨(R (R Z1656 u88 88) u128 128),Z5441,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2535 113),Z6342,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3272 63),(R Z6948 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u82 (R Z913 u81 81) 82) u86 86),Z4836,(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨Z1911,Z5700,Z1911,Z1911⟩,⟨(R u113 Z2738 113),Z6526,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3589,Z7119,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u22 Z250 22),Z3848,(R (R Z7494 u88 88) u104 104),(R u22 Z250 22)⟩,⟨Z1192,(R Z5009 u76 76),Z1192,Z1192⟩,⟨(R u106 Z2183 106),(R Z5994 u68 68),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3002,Z6703,Z3002,Z3002⟩⟩,⟨⟨(R u90 Z502 90),Z4204,(R Z7564 u88 88),(R u90 Z502 90)⟩,⟨Z1481,Z5188,Z1481,Z1481⟩,⟨(R u106 Z2381 106),(R Z6144 u104 104),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3185,(R Z6829 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u15 Z726 15),Z4732,Z7730,(R u15 Z726 15)⟩,⟨(R u36 Z1770 36),Z5485,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2575 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3393,(R Z6978 u92 92),Z3393,Z3393⟩⟩,⟨⟨(R Z966 u81 81),Z4878,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R (R u102 Z1974 102) u104 104),Z5743,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R Z2801 u86 86),Z6560,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3639,Z7297,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3716,Z7351,(R u1 Z37 1)⟩,⟨Z1064,(R Z4906 u76 76),Z1064,Z1064⟩,⟨(R u36 Z2036 36),Z5834,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2878,Z6611,Z2878,Z2878⟩⟩,⟨⟨(R u79 Z343 79),Z3886,(R (R Z7515 u88 88) u104 104),(R u79 Z343 79)⟩,⟨(R u90 Z1268 90),(R Z5053 u76 76),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨(R u127 Z3061 127),(R Z6728 u68 68),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z585,Z4448,(R Z7654 u92 92),Z585⟩,⟨Z1529,Z5256,Z1529,Z1529⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6250,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3229 u128 128),(R (R Z6856 u68 68) u104 104),(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u79 Z752 79),Z4765,(R Z7780 u104 104),(R u79 Z752 79)⟩,⟨(R u36 Z1827 36),Z5597,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2647,Z6448,Z2647,Z2647⟩,⟨Z3460,(R Z7019 u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,(R Z7423 u92 92),(R u1 Z104 1)⟩,⟨(R u22 Z1096 22),(R Z4932 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2108 u42 42),Z5867,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2926 49),(R Z6652 u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z4040,(R Z7534 u88 88),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1341,Z5101,Z1341,Z1341⟩,⟨(R u106 Z2269 106),Z6080,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3097,(R Z6782 u68 68),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z656 79),Z4524,(R Z7682 u92 92),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5305,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2511 49),Z6312,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),Z6896,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4807,(R Z7831 u104 104),(R u79 Z786 79)⟩,⟨Z1871,Z5648,Z1871,Z1871⟩,⟨(R Z2696 u100 100),(R Z6488 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3543,(R Z7086 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3816,Z7451,(R u1 Z206 1)⟩,⟨(R Z1177 u88 88),(R Z4986 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2169 106),(R Z5972 u68 68),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z2986 u42 42),Z6683,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z452 65),Z4132,(R Z7552 u88 88),(R u65 Z452 65)⟩,⟨Z1404,Z5145,Z1404,Z1404⟩,⟨Z2351,(R Z6114 u88 88),Z2351,Z2351⟩,⟨(R u127 Z3152 127),(R (R Z6802 u68 68) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z711,Z4680,Z7708,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5450,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z6354 u88 88) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3319,(R (R Z6952 u88 88) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z937,Z4845,Z937,Z937⟩,⟨(R u102 Z1956 102),Z5707,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u113 Z2745 113),Z6534,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3595,Z7123,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u102 Z277 102),Z3861,(R Z7499 u88 88),(R u102 Z277 102)⟩,⟨(R u22 Z1196 22),(R Z5031 u76 76),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u106 Z2187 106),(R (R Z6002 u68 68) u104 104),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u90 Z3006 90),Z6711,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z512,Z4240,Z7630,Z512⟩,⟨Z1495,Z5192,Z1495,Z1495⟩,⟨(R u106 Z2386 106),Z6151,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3196,(R Z6834 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z734 15),(R Z4738 u76 76),Z7735,(R u15 Z734 15)⟩,⟨Z1808,Z5495,Z1808,Z1808⟩,⟨(R u49 Z2595 49),(R Z6383 u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3399,Z6982,Z3399,Z3399⟩⟩,⟨⟨Z975,Z4882,Z975,Z975⟩,⟨Z1978,Z5747,Z1978,Z1978⟩,⟨(R u63 Z2821 63),Z6566,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3656,(R Z7311 u88 88),Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34019 ok34019)
