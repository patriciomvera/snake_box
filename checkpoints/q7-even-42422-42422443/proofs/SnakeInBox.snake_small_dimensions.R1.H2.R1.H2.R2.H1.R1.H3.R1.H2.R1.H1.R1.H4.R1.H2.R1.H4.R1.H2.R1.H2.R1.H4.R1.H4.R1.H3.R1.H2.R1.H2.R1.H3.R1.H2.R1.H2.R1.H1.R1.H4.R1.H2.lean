import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s18947 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 9150404794865009737744) (lf 155655) (lf 155655)) (node (lf 127554691580040) (lf 14966898758) (lf 127554691580040) (lf 127554691580040)) (node (lf 16711885015) (lf 120959433146436) (lf 16711885015) (lf 16711885015)) (lf 3391803)) (node (node (lf 9597722763) (lf 927833887852838952) (lf 9597722763) (lf 9597722763)) (node (lf 2039991) (lf 1004423677276291154) (lf 2039991) (lf 2039991)) (lf 1990819) (lf 3424633)) (node (node (lf 3691175955) (lf 8265105220901695832128) (lf 3691175955) (lf 3691175955)) (node (lf 11953940565910645915652) (lf 7231871355800711905300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16712114419) (lf 1116999920441557020)) (node (node (lf 270359) (lf 122604942393356) (lf 270359) (lf 270359)) (node (lf 8781650092016033906830) (lf 882808885621522468) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1958111) (lf 927847087293972544))) (node (node (node (lf 1409359877) (lf 981863889644453904) (lf 1409359877) (lf 1409359877)) (node (lf 61026049810471) (lf 891817741525762098) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029609626) (lf 118761349382226) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342661)) (node (node (lf 9731940485) (lf 981886979388424236) (lf 9731940485) (lf 9731940485)) (node (lf 102816351084699) (lf 91268592222216) (lf 102816351084699) (lf 102816351084699)) (lf 15638257831) (lf 123158389325859)) (node (node (lf 14563844233) (lf 9150566958536455831630) (lf 14563844233) (lf 14563844233)) (node (lf 15637995657) (lf 8560090972305744085012) (lf 15637995657) (lf 15637995657)) (lf 66528306077785) (lf 102265520603180)) (node (node (lf 1564815) (lf 1004418175557320724) (lf 1564815) (lf 1564815)) (node (lf 1089990970752647314) (lf 1098997064119549988) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 3162371) (lf 1008919579315667022))) (node (node (node (lf 1543577607) (lf 837755296490553372) (lf 1543577607) (lf 1543577607)) (node (lf 133603213598867) (lf 1004421476776607804) (lf 133603213598867) (lf 133603213598867)) (node (lf 1826911) (lf 1098976173398556722) (lf 1826911) (lf 1826911)) (lf 3408215)) (node (node (lf 7600842263877932630150) (lf 1117010363385823276) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 106115557187741) (lf 9002956938666584981512) (lf 106115557187741) (lf 106115557187741)) (lf 7181262891) (lf 927848735286345744)) (node (node (lf 12550627467) (lf 1117015860944175200) (lf 12550627467) (lf 12550627467)) (node (lf 14698537163) (lf 8117513229723985657876) (lf 14698537163) (lf 14698537163)) (lf 2056435) (lf 878307492130979886)) (node (node (lf 12953329809) (lf 115461539381284) (lf 12953329809) (lf 12953329809)) (node (lf 48933972254741) (lf 8117513239619590307878) (lf 48933972254741) (lf 48933972254741)) (lf 3457297) (lf 1008926176385433690))) (node (node (node (lf 1188972292932182020) (lf 927827292662120476) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1387172460931465236) (lf 1004423676470984774) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 106390194929471084095471648) (lf 945863679390908484) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3539297)) (node (node (lf 5570453523) (lf 8265006138411358617658) (lf 5570453523) (lf 5570453523)) (node (lf 11806492703664705601568) (lf 127552744914956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 7852679251) (lf 878297595318222876)) (node (node (lf 121506572230805) (lf 1004406080123928584) (lf 121506572230805) (lf 121506572230805)) (node (lf 44535523139655) (lf 13288128548) (lf 44535523139655) (lf 44535523139655)) (lf 1810621) (lf 107214598209590)) (node (node (lf 127005875364007) (lf 1004423674323501094) (lf 127005875364007) (lf 127005875364007)) (node (lf 103367511432038939215052822) (lf 108863597101106) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326245) (lf 756683905188560912)))) (node (node (node (node (lf 1335429) (lf 7600923328666862616592) (lf 1335429) (lf 1335429)) (node (lf 102816082649227) (lf 14094426194) (lf 102816082649227) (lf 102816082649227)) (node (lf 2040025) (lf 118760544075846) (lf 2040025) (lf 2040025)) (lf 3375425)) (node (node (lf 11476787339) (lf 963862685006069800) (lf 11476787339) (lf 11476787339)) (node (lf 2039977) (lf 1099000919389798492) (lf 2039977) (lf 2039977)) (lf 7047258149) (lf 3187075)) (node (node (lf 1237127) (lf 9150593972437638709312) (lf 1237127) (lf 1237127)) (node (lf 12027664488512300269574) (lf 97866467393556) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8121147447) (lf 837761900606865448)) (node (node (lf 86441664369572614215221262) (lf 105013292859412) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 62128917192721) (lf 1098981670956531748) (lf 62128917192721) (lf 62128917192721)) (lf 2105473) (lf 963877535526600768))) (node (node (node (lf 2483134469) (lf 8043744265628499492880) (lf 2483134469) (lf 2483134469)) (node (lf 131403384971431) (lf 1004421476105519154) (lf 131403384971431) (lf 131403384971431)) (node (lf 53332555816989) (lf 127557845188696) (lf 53332555816989) (lf 53332555816989)) (lf 3342663)) (node (node (lf 3154255887) (lf 1008911876090232876) (lf 3154255887) (lf 3154255887)) (node (lf 9224227824150620029082) (lf 107761266884616) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16577781927) (lf 878294295977984016)) (node (node (lf 1777801) (lf 1008923970718318676) (lf 1777801) (lf 1777801)) (node (lf 127557845958852) (lf 7969840197942238478356) (lf 127557845958852) (lf 127557845958852)) (lf 13872528070710259417176) (lf 13086916652)) (node (node (lf 4362346525) (lf 105014769303588) (lf 4362346525) (lf 4362346525)) (node (lf 64327403610195) (lf 103365233573926) (lf 64327403610195) (lf 64327403610195)) (lf 3260675) (lf 117653516222499))) (node (node (node (lf 11208302727) (lf 963856087935975452) (lf 11208302727) (lf 11208302727)) (node (lf 1089973376418857106) (lf 1004411581708681284) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778319) (lf 9002983983354093436978) (lf 778319) (lf 778319)) (lf 3359067)) (node (node (lf 10035389081661512728588) (lf 1117015860944044076) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 105565801365660) (lf 972854491231846412) (lf 105565801365660) (lf 105565801365660)) (lf 7449731119) (lf 981891930814890000)) (node (node (lf 1286173) (lf 122608834625599) (lf 1286173) (lf 1286173)) (node (lf 14832722117) (lf 9003001981259928535060) (lf 14832722117) (lf 14832722117)) (lf 16846119099) (lf 963877534318641198)) (node (node (lf 319523) (lf 122610311200804) (lf 319523) (lf 319523)) (node (lf 64327672045589) (lf 111062083518506) (lf 64327672045589) (lf 64327672045589)) (lf 3391773) (lf 123156241973344))) (node (node (node (lf 11342520455) (lf 85769423847452) (lf 11342520455) (lf 11342520455)) (node (lf 65424633159703) (lf 122609103142986) (lf 65424633159703) (lf 65424633159703)) (node (lf 9445746397716005191840) (lf 9002956971651933814852) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3211625)) (node (node (lf 14161191059) (lf 1008908577555513402) (lf 14161191059) (lf 14161191059)) (node (lf 565315) (lf 7969939272735994298380) (lf 565315) (lf 565315)) (lf 16443662547) (lf 864780749122306076)) (node (node (lf 121506840682645) (lf 122604673957896) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535523106831) (lf 14496235556) (lf 44535523106831) (lf 44535523106831)) (lf 115457138689183988937637950) (lf 100066497790006)) (node (node (lf 8486285992611741450374) (lf 860285396771553322) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191327264458147414166) (lf 127555295051826) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3375405) (lf 8043537100045640073232)))) (node (node (node (node (lf 1597575) (lf 864770300809052176) (lf 1597575) (lf 1597575)) (node (lf 837765199679471754) (lf 15570821224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 51133398278171) (lf 118760812511306) (lf 51133398278171) (lf 51133398278171)) (lf 3506497)) (node (node (lf 1155085) (lf 1116985074618368040) (lf 1155085) (lf 1155085)) (node (lf 32439015923739) (lf 76974940848136) (lf 32439015923739) (lf 32439015923739)) (lf 1892455) (lf 3383707)) (node (node (lf 14429642899) (lf 1008919572671791182) (lf 14429642899) (lf 14429642899)) (node (lf 15503843527) (lf 115458653700116) (lf 15503843527) (lf 15503843527)) (lf 16712130775) (lf 963862690173468712)) (node (node (lf 1564833) (lf 14966489108) (lf 1564833) (lf 1564833)) (node (lf 47834460741651) (lf 1098986069003108388) (lf 47834460741651) (lf 47834460741651)) (lf 8657969249) (lf 105564055928896))) (node (node (node (lf 4630814725) (lf 9150566924451595370512) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260774) (lf 1098983324385181746) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101305051) (lf 134155988795496) (lf 15101305051) (lf 15101305051)) (lf 3342667)) (node (node (lf 9731956871) (lf 113257214492716) (lf 9731956871) (lf 9731956871)) (node (lf 4362575931) (lf 127552476479496) (lf 4362575931) (lf 4362575931)) (lf 66528037642281) (lf 878297594512916496)) (node (node (lf 6107144219) (lf 123152819290196) (lf 6107144219) (lf 6107144219)) (node (lf 127557845958792) (lf 7969876226739257507860) (lf 127557845958792) (lf 127557845958792)) (lf 17249018101) (lf 123156241842220)) (node (node (lf 6510092321) (lf 105015977410596) (lf 6510092321) (lf 6510092321)) (node (lf 51132995624981) (lf 11140726822) (lf 51132995624981) (lf 51132995624981)) (lf 3227913) (lf 10939662420))) (node (node (node (lf 11208417415) (lf 1116978477548273692) (lf 11208417415) (lf 11208417415)) (node (lf 7852236851) (lf 1004423676336767044) (lf 7852236851) (lf 7852236851)) (node (lf 1827023) (lf 7969876248729490063420) (lf 1827023) (lf 1827023)) (lf 3277149)) (node (node (lf 79724123619464) (lf 1116988373153480750) (lf 79724123619464) (lf 79724123619464)) (node (lf 516143) (lf 7969759128750899150860) (lf 516143) (lf 516143)) (lf 131407076245678) (lf 107212048302096)) (node (node (lf 51131384569877) (lf 105012487553032) (lf 51131384569877) (lf 51131384569877)) (node (lf 14832722061) (lf 1098969576328445988) (lf 14832722061) (lf 14832722061)) (lf 2056381) (lf 1008913530592428078)) (node (node (lf 1466531) (lf 14966636582) (lf 1466531) (lf 1466531)) (node (lf 48934106587207) (lf 127554758180906) (lf 48934106587207) (lf 48934106587207)) (lf 3359007) (lf 136350381572208))) (node (node (node (lf 1187977) (lf 92364614238248) (lf 1187977) (lf 1187977)) (node (lf 12282290327) (lf 1099000918181838922) (lf 12282290327) (lf 12282290327)) (node (lf 876647) (lf 8117513257211776352326) (lf 876647) (lf 876647)) (lf 3457393)) (node (node (lf 1220629) (lf 8043708263219759530048) (lf 1220629) (lf 1220629)) (node (lf 1614019) (lf 882786895388770324) (lf 1614019) (lf 1614019)) (lf 16846315731) (lf 107212853379100)) (node (node (lf 121508719730837) (lf 1098983321566609416) (lf 121508719730837) (lf 121508719730837)) (node (lf 131405532717255) (lf 846774590507466788) (lf 131405532717255) (lf 131405532717255)) (lf 2105567) (lf 927843788759089210)) (node (node (lf 22542605918217) (lf 12819251250) (lf 22542605918217) (lf 22542605918217)) (node (lf 1777753) (lf 12617121852) (lf 1777753) (lf 1777753)) (lf 3506479) (lf 927820693310373904)))) (node (node (node (node (lf 1335443) (lf 8043708236831480463376) (lf 1335443) (lf 1335443)) (node (lf 33538124849165) (lf 860290894866645042) (lf 33538124849165) (lf 33538124849165)) (node (lf 104576584825608357357961242) (lf 14496235600) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3195205)) (node (node (lf 9887580933094851559428) (lf 9150593959243499175976) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399648939) (lf 7748299118475156291592) (lf 103916399648939) (lf 103916399648939)) (lf 6912794663) (lf 107212852977692)) (node (node (lf 1237129) (lf 8265105228598277226574) (lf 1237129) (lf 1237129)) (node (lf 14564253893) (lf 134150351650836) (lf 14564253893) (lf 14564253893)) (lf 16577781975) (lf 107213658914856)) (node (node (lf 1564827) (lf 1004410478975811604) (lf 1564827) (lf 1564827)) (node (lf 133605092909203) (lf 972892974139195428) (lf 133605092909203) (lf 133605092909203)) (lf 2105569) (lf 963883583041880142))) (node (node (node (lf 13221666949) (lf 756690504942682140) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 891817742196850748) (lf 1466419) (lf 1466419)) (node (lf 1843421) (lf 9002857882564526833714) (lf 1843421) (lf 1843421)) (lf 3178833)) (node (node (lf 13892706443) (lf 7516880940) (lf 13892706443) (lf 13892706443)) (node (lf 4362575917) (lf 7748515291257270468616) (lf 4362575917) (lf 4362575917)) (lf 15638257833) (lf 878304191582781456)) (node (node (lf 12550643867) (lf 1008923971792142422) (lf 12550643867) (lf 12550643867)) (node (lf 12175328519692063694914) (lf 7969903248337021779988) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16712016089) (lf 819750800632234030)) (node (node (lf 15100813469) (lf 122608834625572) (lf 15100813469) (lf 15100813469)) (node (lf 51133264076869) (lf 134151559610406) (lf 51133264076869) (lf 51133264076869)) (lf 3293453) (lf 1008923977362178134))) (node (node (node (lf 1122313) (lf 864776895999770652) (lf 1122313) (lf 1122313)) (node (lf 4093943829) (lf 108864469598278) (lf 4093943829) (lf 4093943829)) (node (lf 53332555735073) (lf 7969939299124273365052) (lf 53332555735073) (lf 53332555735073)) (lf 3440993)) (node (node (lf 1204243) (lf 1008906378532257846) (lf 1204243) (lf 1204243)) (node (lf 1564847) (lf 107761535320076) (lf 1564847) (lf 1564847)) (lf 1657395039200723024) (lf 85764860043292)) (node (node (lf 85837127663781805736280084) (lf 12818907144) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1613965) (lf 990885382684229668) (lf 1613965) (lf 1613965)) (lf 2105533) (lf 864791194952532022)) (node (node (lf 30239724216359) (lf 1004411579695415334) (lf 30239724216359) (lf 30239724216359)) (node (lf 65426781003847) (lf 9002893906963499352106) (lf 65426781003847) (lf 65426781003847)) (lf 3178789) (lf 702640712344371216))) (node (node (node (lf 1812045835) (lf 783718699776720936) (lf 1812045835) (lf 1812045835)) (node (lf 1581239) (lf 120959097602128) (lf 1581239) (lf 1581239)) (node (lf 1990887) (lf 9002984000946279481426) (lf 1990887) (lf 1990887)) (lf 3277173)) (node (node (lf 10537312403) (lf 981890277923520576) (lf 10537312403) (lf 10537312403)) (node (lf 1613893) (lf 990873288056274964) (lf 1613893) (lf 1613893)) (lf 2007157) (lf 1008895937198424092)) (node (node (lf 8117414157133615939732) (lf 12818939916) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1071978770998051014) (lf 945853783786012708) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2056415) (lf 981891933633462330)) (node (node (lf 1333122667058085896) (lf 14966816828) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 66526963769429) (lf 134153036005436) (lf 66526963769429) (lf 66526963769429)) (lf 3473719) (lf 79172353753104))))) (node (node (node (node (node (lf 155659) (lf 837748701165731856) (lf 155659) (lf 155659)) (node (lf 32438747504683) (lf 13557555274) (lf 32438747504683) (lf 32438747504683)) (node (lf 16711950553) (lf 127556503011396) (lf 16711950553) (lf 16711950553)) (lf 3440955)) (node (node (lf 10403029131) (lf 8043708250025619996712) (lf 10403029131) (lf 10403029131)) (node (lf 1581225) (lf 1099000918718709842) (lf 1581225) (lf 1581225)) (lf 133056343589026) (lf 3449251)) (node (node (lf 5838659603) (lf 8265123235300205346880) (lf 5838659603) (lf 5838659603)) (node (lf 1613957) (lf 7748380189865518874644) (lf 1613957) (lf 1613957)) (lf 16645005554) (lf 92369915838504)) (node (node (lf 270351) (lf 1004418175020449804) (lf 270351) (lf 270351)) (node (lf 62128917192783) (lf 103359462211620) (lf 62128917192783) (lf 62128917192783)) (lf 1958079) (lf 927848738507571264))) (node (node (node (lf 2483101701) (lf 1008885487811330064) (lf 2483101701) (lf 2483101701)) (node (lf 11142328850567594852366) (lf 1004411580500721714) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956382669815962) (lf 120960372670546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3162439)) (node (node (lf 10537279629) (lf 1008908577555300396) (lf 10537279629) (lf 10537279629)) (node (lf 138001260109995) (lf 93467615510536) (lf 138001260109995) (lf 138001260109995)) (lf 16040911047) (lf 734172510832263184)) (node (node (lf 1777813) (lf 9150593980134220103758) (lf 1777813) (lf 1777813)) (node (lf 15638143173) (lf 9002812830075578630164) (lf 15638143173) (lf 15638143173)) (lf 70926621024345) (lf 105564055535660)) (node (node (lf 1826959) (lf 1098983322371915796) (lf 1826959) (lf 1826959)) (node (lf 8929206034056095482002) (lf 1099005860212703268) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 3187075) (lf 113260637323342))) (node (node (node (lf 2617319431) (lf 864776894657429532) (lf 2617319431) (lf 2617319431)) (node (lf 837769598262853778) (lf 990896933999181884) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 794719) (lf 7969939293626715226162) (lf 794719) (lf 794719)) (lf 3424599)) (node (node (lf 1187857) (lf 1008926169741606956) (lf 1187857) (lf 1187857)) (node (lf 12953559227) (lf 666609713080860684) (lf 12953559227) (lf 12953559227)) (lf 1957999) (lf 89619862028304)) (node (node (lf 14698111115) (lf 14965792804) (lf 14698111115) (lf 14698111115)) (node (lf 13893197963) (lf 9002956945263654748180) (lf 13893197963) (lf 13893197963)) (lf 2056411) (lf 927837191689322542)) (node (node (lf 15100813457) (lf 122609640030244) (lf 15100813457) (lf 15100813457)) (node (lf 64327403610133) (lf 9002956955159259398182) (lf 64327403610133) (lf 64327403610133)) (lf 3490065) (lf 119857707090010))) (node (node (node (lf 9731907719) (lf 963856087936303132) (lf 9731907719) (lf 9731907719)) (node (lf 1499191) (lf 1098987173548294214) (lf 1499191) (lf 1499191)) (node (lf 106390194929471083827036192) (lf 1098986069003206724) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3162467)) (node (node (lf 10134659219) (lf 927843783457488954) (lf 10134659219) (lf 10134659219)) (node (lf 1441222253865320480) (lf 134149814779916) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 7718199347) (lf 878301993364799516)) (node (node (lf 121508719730843) (lf 1004410478170505224) (lf 121508719730843) (lf 121508719730843)) (node (lf 61028331806795) (lf 13556596772) (lf 61028331806795) (lf 61028331806795)) (lf 1153058959936684220) (lf 963870386754863158)) (node (node (lf 127005875298439) (lf 1099000915765919782) (lf 127005875298439) (lf 127005875298439)) (node (lf 103367511432038389123694614) (lf 11946033202) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3162407) (lf 7600815242275805528080)))) (node (node (node (node (lf 1597573) (lf 864770298930003984) (lf 1597573) (lf 1597573)) (node (lf 102266259726498) (lf 14966997074) (lf 102266259726498) (lf 102266259726498)) (node (lf 1794139) (lf 127556637229126) (lf 1794139) (lf 1794139)) (lf 3408193)) (node (node (lf 11476885643) (lf 981877083783987240) (lf 11476885643) (lf 11476885643)) (node (lf 136352328237224) (lf 1099005865245966440) (lf 136352328237224) (lf 136352328237224)) (lf 7852564549) (lf 3219847)) (node (node (lf 1499287) (lf 1116998268758130752) (lf 1499287) (lf 1499287)) (node (lf 12027736546106338197510) (lf 103364025614356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7986667575) (lf 864783498371137576)) (node (node (lf 1319067) (lf 122605478903828) (lf 1319067) (lf 1319067)) (node (lf 1513262256791076880) (lf 945863679390810148) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 8658034801) (lf 981891934036115520))) (node (node (node (lf 4630618117) (lf 8265105194513416765456) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971407) (lf 990896933328093234) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133398294557) (lf 134154915053656) (lf 51133398294557) (lf 51133398294557)) (lf 3162443)) (node (node (lf 5301739535) (lf 113255335444524) (lf 5301739535) (lf 5301739535)) (node (lf 9224227824150619963546) (lf 9127460872) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 15503777959) (lf 89619861700624)) (node (node (lf 972865490509791368) (lf 1008926169741606996) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 118760544960648) (lf 9002857866071852417044) (lf 118760544960648) (lf 118760544960648)) (lf 136905775554793) (lf 117660831105068)) (node (node (lf 6509830173) (lf 1564708) (lf 6509830173) (lf 6509830173)) (node (lf 48933972369429) (lf 107763280150566) (lf 48933972369429) (lf 48933972369429)) (lf 3285391) (lf 117660831105108))) (node (node (node (lf 13355786375) (lf 981870486713892892) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 122608700489796) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1843423) (lf 9003056040948131495986) (lf 1843423) (lf 1843423)) (lf 3391835)) (node (node (lf 10035389081661512728584) (lf 136347495825452) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 532543) (lf 990868890009763852) (lf 532543) (lf 532543)) (lf 16040911055) (lf 1008895936393117712)) (node (node (lf 51129237069837) (lf 122609103093823) (lf 51129237069837) (lf 51129237069837)) (node (lf 1663173) (lf 9003056024455457079316) (lf 1663173) (lf 1663173)) (lf 2056437) (lf 981880387217866798)) (node (node (lf 417827) (lf 134153237332004) (lf 417827) (lf 417827)) (node (lf 64327135043605) (lf 11409162282) (lf 64327135043605) (lf 64327135043605)) (lf 3473693) (lf 123158389456992))) (node (node (node (lf 11342520453) (lf 1116978477548601372) (lf 11342520453) (lf 11342520453)) (node (lf 11437512784544503578646) (lf 1004418179181199434) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1153045214564941984) (lf 8117540277710028996676) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3285391)) (node (node (lf 12013756563) (lf 9150593969139103825978) (lf 12013756563) (lf 12013756563)) (node (lf 581699) (lf 9932406804) (lf 581699) (lf 581699)) (lf 16443662515) (lf 878307490923020316)) (node (node (lf 121508719763613) (lf 1004418174752014344) (lf 121508719763613) (lf 121508719763613)) (node (lf 100949364644900102929465358) (lf 14764703780) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2105595) (lf 107214598438966)) (node (node (lf 8486322021408760414342) (lf 1004410480452206634) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061571222) (lf 134152364916786) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3457325) (lf 8264898028930557345808)))) (node (node (node (node (lf 1204363) (lf 9150449830861283524624) (lf 1204363) (lf 1204363)) (node (lf 33538124898341) (lf 15571083368) (lf 33538124898341) (lf 33538124898341)) (node (lf 67626206978123) (lf 127556905664586) (lf 67626206978123) (lf 67626206978123)) (lf 3522881)) (node (node (lf 24740152582155) (lf 8265105207707556298792) (lf 24740152582155) (lf 24740152582155)) (node (lf 67623924949035) (lf 666607514057605128) (lf 67623924949035) (lf 67623924949035)) (lf 7986815079) (lf 3473791)) (node (node (lf 12282159239) (lf 113257214541902) (lf 12282159239) (lf 12282159239)) (node (lf 13893165191) (lf 118757188632596) (lf 13893165191) (lf 13893165191)) (lf 16712130743) (lf 1008898686447255592)) (node (node (lf 1826977) (lf 860285395295158292) (lf 1826977) (lf 1826977)) (node (lf 50033618214931) (lf 990900775847247908) (lf 50033618214931) (lf 50033618214931)) (lf 8657969217) (lf 107215269527616))) (node (node (node (lf 9463472261) (lf 9150593946049359642640) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260750) (lf 1099000916571226162) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1810651) (lf 7231970451485188653106) (lf 1810651) (lf 1810651)) (lf 3359055)) (node (node (lf 11745239183) (lf 117653516222508) (lf 11745239183) (lf 11745239183)) (node (lf 35738222026797) (lf 134149546344456) (lf 35738222026797) (lf 35738222026797)) (lf 13282160193960349040680) (lf 819744752043212816)) (node (node (lf 6107389979) (lf 1117015860944044116) (lf 6107389979) (lf 6107389979)) (node (lf 127557845942408) (lf 8117450179329202356244) (lf 127557845942408) (lf 127557845942408)) (lf 16712114409) (lf 123158389325868)) (node (node (lf 1319069) (lf 122608163455012) (lf 1319069) (lf 1319069)) (node (lf 64327135158341) (lf 118758396592166) (lf 64327135158341) (lf 64327135158341)) (lf 3326217) (lf 13087146068))) (node (node (node (lf 13355901063) (lf 819740899725983772) (lf 13355901063) (lf 13355901063)) (node (lf 3422855189) (lf 1098986074036666436) (lf 3422855189) (lf 3422855189)) (node (lf 1843297) (lf 9002893916859104002108) (lf 1843297) (lf 1843297)) (lf 3318163)) (node (node (lf 87970662170764) (lf 864791189650931766) (lf 87970662170764) (lf 87970662170764)) (node (lf 1581247) (lf 8117333081340843999244) (lf 1581247) (lf 1581247)) (lf 70926084153425) (lf 1116982327450206224)) (node (node (lf 51131384569869) (lf 122604673597448) (lf 51131384569869) (lf 51131384569869)) (node (lf 1663117) (lf 11408850980) (lf 1663117) (lf 1663117)) (lf 2105589) (lf 95668451278894)) (node (node (lf 3020234789) (lf 1004400584578973734) (lf 3020234789) (lf 3020234789)) (node (lf 65426915254355) (lf 134151828045866) (lf 65426915254355) (lf 65426915254355)) (lf 3440927) (lf 136352529055856))) (node (node (node (lf 11342585993) (lf 1008898681950535720) (lf 11342585993) (lf 11342585993)) (node (lf 16577388711) (lf 115461539381328) (lf 16577388711) (lf 16577388711)) (node (lf 942183) (lf 8117513259410799607882) (lf 942183) (lf 942183)) (lf 3482023)) (node (node (lf 5704425491) (lf 8265069192104676802624) (lf 5704425491) (lf 5704425491)) (node (lf 1630403) (lf 81369229459476) (lf 1630403) (lf 1630403)) (lf 16846315699) (lf 963877533110681628)) (node (node (lf 121508719730829) (lf 105012755988492) (lf 121508719730829) (lf 121508719730829)) (node (lf 113813078204559) (lf 882803388063301668) (lf 113813078204559) (lf 113813078204559)) (lf 2105535) (lf 927848738104918074)) (node (node (lf 57727112241189) (lf 14966734898) (lf 57727112241189) (lf 57727112241189)) (node (lf 53332287348821) (lf 118759872987196) (lf 53332287348821) (lf 53332287348821)) (lf 3424565) (lf 79170474704912)))) (node (node (node (node (lf 1597587) (lf 8265069165716397735952) (lf 1597587) (lf 1597587)) (node (lf 1351112876580225036) (lf 1004406082942500914) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 9224371956933029675210) (lf 14764703824) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3227973)) (node (node (lf 9887652990688889487364) (lf 1116985074618597416) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103916399648923) (lf 9002677715489687502856) (lf 103916399648923) (lf 103916399648923)) (lf 16040927463) (lf 107214866432035)) (node (node (lf 1777815) (lf 9150548944137946316878) (lf 1777815) (lf 1777815)) (node (lf 15637995717) (lf 6936777493816350752788) (lf 15637995717) (lf 15637995717)) (lf 16577781943) (lf 1116985077504344104)) (node (node (lf 1826971) (lf 1004411578487455764) (lf 1826971) (lf 1826971)) (node (lf 1089990970954113218) (lf 990907372917112868) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 2105537) (lf 981897979403911246))) (node (node (node (lf 882786900221427845) (lf 9150341751067296202780) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 3959873587) (lf 122608163618876) (lf 3959873587) (lf 3959873587)) (node (lf 15101304989) (lf 9002893911361545863218) (lf 15101304989) (lf 15101304989)) (lf 3162451)) (node (node (lf 11745222791) (lf 136347495596076) (lf 11745222791) (lf 11745222791)) (node (lf 4362575901) (lf 9002893888271801679880) (lf 4362575901) (lf 4362575901)) (lf 16712016041) (lf 864780748316999696)) (node (node (lf 14698127515) (lf 1008926170815397978) (lf 14698127515) (lf 14698127515)) (node (lf 12175256455500754599946) (lf 945837291111841812) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 9445854497302812360920) (lf 878301994572759086)) (node (node (lf 1319057) (lf 111063492804644) (lf 1319057) (lf 1319057)) (node (lf 64327672078421) (lf 9002812839971183280166) (lf 64327672078421) (lf 64327672078421)) (lf 3326221) (lf 117658683834454))) (node (node (node (lf 1188959098322862084) (lf 927827290783072284) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7852236837) (lf 122608834707526) (lf 7852236837) (lf 7852236837)) (node (lf 106390194929471084095537232) (lf 8117540273311982485564) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3473761)) (node (node (lf 5570207763) (lf 8265105215404137693238) (lf 5570207763) (lf 5570207763)) (node (lf 1581121) (lf 9395896332) (lf 1581121) (lf 1581121)) (lf 13577380161132323209296) (lf 89620667007004)) (node (node (lf 85837127663781805736280076) (lf 14966390792) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1810573) (lf 11945787428) (lf 1810573) (lf 1810573)) (lf 2007261) (lf 927841589735833654)) (node (node (lf 30239724199943) (lf 122606687223846) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834326425623) (lf 8117513241818613563434) (lf 47834326425623) (lf 47834326425623)) (lf 3195173) (lf 8043483056850111528976))) (node (node (node (lf 2885787659) (lf 864783493069537320) (lf 2885787659) (lf 2885787659)) (node (lf 16711688375) (lf 122610311200848) (lf 16711688375) (lf 16711688375)) (node (lf 1892547) (lf 9003002015344788996178) (lf 1892547) (lf 1892547)) (lf 3309941)) (node (node (lf 10537312389) (lf 1008911876090396736) (lf 10537312389) (lf 10537312389)) (node (lf 1459221260487139394) (lf 1044916484390027284) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 66528306045013) (lf 1008913529384468508)) (node (node (lf 8117414157133615939724) (lf 14966423564) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 999912930287337614) (lf 972875381952888868) (lf 999912930287337614) (lf 999912930287337614)) (lf 2023663) (lf 1008908582051905594)) (node (node (lf 11342766217) (lf 13154902084) (lf 11342766217) (lf 11342766217)) (node (lf 1549304248486510676) (lf 13153992772) (lf 1549304248486510676) (lf 1549304248486510676)) (lf 3506487) (lf 1116971880478507024))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264979093723850162192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 25841543503883) (lf 14966931530) (lf 25841543503883) (lf 25841543503883)) (node (lf 1843417) (lf 134153572876356) (lf 1843417) (lf 1843417)) (lf 3522875)) (node (node (lf 11476770955) (lf 8265069178910537269288) (lf 11476770955) (lf 11476770955)) (node (lf 16711688361) (lf 1004423677678944344) (lf 16711688361) (lf 16711688361)) (lf 7852597349) (lf 3506553)) (node (node (lf 5838921751) (lf 9150566950839874437184) (lf 5838921751) (lf 5838921751)) (node (lf 1630279) (lf 9002758786880050085908) (lf 1630279) (lf 1630279)) (lf 2023543) (lf 783718705078321192)) (node (node (lf 221207) (lf 1004421473555382284) (lf 221207) (lf 221207)) (node (lf 53331750412305) (lf 972880879511109668) (lf 53331750412305) (lf 53331750412305)) (lf 1827007) (lf 107215269298240))) (node (node (node (lf 4630585349) (lf 79172354080784) (lf 4630585349) (lf 4630585349)) (node (lf 11142328850567594819598) (lf 1004413779524010034) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1810525) (lf 134154512400466) (lf 1810525) (lf 1810525)) (lf 3211591)) (node (node (lf 702640716170477700) (lf 105558753935404) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7010609527555859234970) (lf 97865662087176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 16040911015) (lf 878287698908119056)) (node (node (lf 1319049) (lf 1117005965339525198) (lf 1319049) (lf 1319049)) (node (lf 14564237449) (lf 846758099175309332) (lf 14564237449) (lf 14564237449)) (lf 113643749955258445950943320) (lf 113260637044780)) (node (node (lf 8191210140627507527822) (lf 1099000914557960212) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 51133264076883) (lf 93469628776486) (lf 51133264076883) (lf 51133264076883)) (lf 3195139) (lf 113262784806990))) (node (node (node (lf 4764803079) (lf 927827290380140572) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376620322978) (lf 1044940129527726140) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 778331) (lf 8117513246216660074546) (lf 778331) (lf 778331)) (lf 3490135)) (node (node (lf 44531361882121) (lf 119854284357676) (lf 44531361882121) (lf 44531361882121)) (node (lf 12685107357) (lf 81373255860236) (lf 12685107357) (lf 12685107357)) (lf 7584211023) (lf 107212048072720)) (node (node (lf 14698373275) (lf 122606687084582) (lf 14698373275) (lf 14698373275)) (node (lf 14698504331) (lf 8117540251321749930004) (lf 14698504331) (lf 14698504331)) (lf 2056379) (lf 927848737299611694)) (node (node (lf 15101075617) (lf 122610042732580) (lf 15101075617) (lf 15101075617)) (node (lf 64327672045637) (lf 103365502009386) (lf 64327672045637) (lf 64327672045637)) (lf 3522833) (lf 119859854573658))) (node (node (node (lf 11342520455) (lf 981870486714220572) (lf 11342520455) (lf 11342520455)) (node (lf 30239992635415) (lf 1099000917913403462) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564942040) (lf 7969939303522319876164) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3309923)) (node (node (lf 10403094675) (lf 8265069188806141919290) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151776) (lf 7969840193544191967244) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16577896691) (lf 837759151358033948)) (node (node (lf 88521223348365) (lf 1004411577682149384) (lf 88521223348365) (lf 88521223348365)) (node (lf 44535523139599) (lf 655396) (lf 44535523139599) (lf 44535523139599)) (lf 1056891) (lf 1008906383028650038)) (node (node (lf 6715398561535624495238) (lf 12819185706) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 135804250415315) (lf 118759201898546) (lf 135804250415315) (lf 135804250415315)) (lf 3211559) (lf 756683907872915472)))) (node (node (node (node (lf 1138823) (lf 8043645186436697161744) (lf 1138823) (lf 1138823)) (node (lf 95668988559498) (lf 14497079384) (lf 95668988559498) (lf 95668988559498)) (node (lf 51133398278219) (lf 134153707094086) (lf 51133398278219) (lf 51133398278219)) (lf 3440961)) (node (node (lf 13624500363) (lf 1008898681950863400) (lf 13624500363) (lf 13624500363)) (node (lf 1531963) (lf 5460866824533992112136) (lf 1531963) (lf 1531963)) (lf 7852564517) (lf 3416479)) (node (node (lf 1761431) (lf 963883575726997582) (lf 1761431) (lf 1761431)) (node (lf 12027736550504384708614) (lf 107762072190996) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16712130803) (lf 878307491728326696)) (node (node (lf 1319063) (lf 1004393986301149204) (lf 1319063) (lf 1319063)) (node (lf 1728595) (lf 972885277557686308) (lf 1728595) (lf 1728595)) (lf 8658034785) (lf 1008911880586788928))) (node (node (node (lf 2483200005) (lf 9150548910053085855760) (lf 2483200005) (lf 2483200005)) (node (lf 131403384938639) (lf 1004423675128807474) (lf 131403384938639) (lf 131403384938639)) (node (lf 53332555767837) (lf 127558113624156) (lf 53332555767837) (lf 53332555767837)) (lf 3195211)) (node (node (lf 5301985295) (lf 981897974504865836) (lf 5301985295) (lf 5301985295)) (node (lf 9224227823600260169882) (lf 118756383326216) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1908841) (lf 107212047745040)) (node (node (lf 1269787) (lf 119854284357716) (lf 1269787) (lf 1269787)) (node (lf 127556637982856) (lf 882786896194338836) (lf 127556637982856) (lf 127556637982856)) (lf 16712130805) (lf 119857706909740)) (node (node (lf 4362346513) (lf 1826852) (lf 4362346513) (lf 4362346513)) (node (lf 51132995625029) (lf 108862791794726) (lf 51132995625029) (lf 51132995625029)) (lf 3178761) (lf 119859854393428))) (node (node (node (lf 11208351879) (lf 1008892084880769052) (lf 11208351879) (lf 11208351879)) (node (lf 4094058533) (lf 1004418178778546244) (lf 4094058533) (lf 4094058533)) (node (lf 1827035) (lf 7305793462074738245692) (lf 1827035) (lf 1827035)) (lf 3178845)) (node (node (lf 720655664502898824) (lf 981880382318870574) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516155) (lf 91268860657676) (lf 516155) (lf 516155)) (lf 16040911023) (lf 1008913528579162128)) (node (node (lf 33537050976269) (lf 1004379691844468744) (lf 33537050976269) (lf 33537050976269)) (node (lf 13624713357) (lf 11140382756) (lf 13624713357) (lf 13624713357)) (lf 16846332125) (lf 981891932828155950)) (node (node (lf 1368227) (lf 134155384815652) (lf 1368227) (lf 1368227)) (node (lf 102762974726248130400632900) (lf 118758665027626) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3490077) (lf 1117015863829921888))) (node (node (node (lf 1122437) (lf 8265123215508996046876) (lf 1122437) (lf 1122437)) (node (lf 12282388647) (lf 1004421477716131914) (lf 12282388647) (lf 12282388647)) (node (lf 1153045214564909216) (lf 9002983993249698086980) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3375473)) (node (node (lf 14161436819) (lf 1116994970223247418) (lf 14161436819) (lf 14161436819)) (node (lf 614467) (lf 801722100888141844) (lf 614467) (lf 614467)) (lf 16577880275) (lf 927831143905607708)) (node (node (lf 103914386137229) (lf 1004421473286946824) (lf 103914386137229) (lf 103914386137229)) (node (lf 100949364644900102929432590) (lf 15570108452) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2105591) (lf 1116992774085738550)) (node (node (lf 8486322024707295297670) (lf 891817740988891178) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798002144061472918) (lf 107764756545596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3359023) (lf 756683909751963664)))) (node (node (node (node (lf 1335435) (lf 927820693713305616) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 16376127604) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398212635) (lf 134153975529546) (lf 51133398212635) (lf 51133398212635)) (lf 3547567)) (node (node (lf 24740152582149) (lf 9150548923247225389096) (lf 24740152582149) (lf 24740152582149)) (node (lf 94905178124558541550665754) (lf 81372987424776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 7047274567) (lf 3506559)) (node (node (lf 14429905047) (lf 1117005965339295822) (lf 14429905047) (lf 14429905047)) (node (lf 15503909063) (lf 120956211920916) (lf 15503909063) (lf 15503909063)) (lf 16577880279) (lf 1008913530189774888)) (node (node (lf 1269911) (lf 1004400583371014164) (lf 1269911) (lf 1269911)) (node (lf 102158438002440724053245970) (lf 972888576092618788) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 8657838145) (lf 1116999922857476160))) (node (node (node (lf 13221568645) (lf 1116971880479064080) (lf 13221568645) (lf 13221568645)) (node (lf 1071961176664227982) (lf 882810542942093372) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832853149) (lf 846774591849726002) (lf 14832853149) (lf 14832853149)) (lf 3457359)) (node (node (lf 13892722831) (lf 119852807913516) (lf 13892722831) (lf 13892722831)) (node (lf 4094124077) (lf 7969795155348894924808) (lf 4094124077) (lf 4094124077)) (lf 13282196222757368004648) (lf 878301992559493136)) (node (node (lf 10537361555) (lf 8265123247394833252438) (lf 10537361555) (lf 10537361555)) (node (lf 1663051) (lf 9002893894868871446548) (lf 1663051) (lf 1663051)) (lf 16712114393) (lf 10939662380)) (node (node (lf 10805813393) (lf 107764957872164) (lf 10805813393) (lf 10805813393)) (node (lf 46734814781461) (lf 120957419880486) (lf 46734814781461) (lf 46734814781461)) (lf 3178765) (lf 136352529055828))) (node (node (node (lf 13356032135) (lf 7084387479601361141788) (lf 13356032135) (lf 13356032135)) (node (lf 7852154917) (lf 1099000917779185732) (lf 7852154917) (lf 7852154917)) (node (lf 53332555800657) (lf 972880879511273532) (lf 53332555800657) (lf 53332555800657)) (lf 3375457)) (node (node (lf 87970662170760) (lf 8265006136212335362102) (lf 87970662170760) (lf 87970662170760)) (node (lf 1564859) (lf 97865930522636) (lf 1564859) (lf 1564859)) (lf 1657395039200723048) (lf 1116999919636250640)) (node (node (lf 85835946946058649289785356) (lf 1004393985495842824) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1810629) (lf 93463857414180) (lf 1810629) (lf 1810629)) (lf 17248985309) (lf 107214061568046)) (node (node (lf 88255274378863047984037892) (lf 1004406082137194534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 65426915254343) (lf 7969840210036866383914) (lf 65426915254343) (lf 65426915254343)) (lf 3490079) (lf 702640709660016656))) (node (node (node (lf 1384585) (lf 92366493286440) (lf 1384585) (lf 1384585)) (node (lf 9076653868811560468630) (lf 122609640030288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 942187) (lf 972892974139195472) (lf 942187) (lf 942187)) (lf 3506545)) (node (node (lf 5704491029) (lf 927847083871420480) (lf 5704491029) (lf 5704491029)) (node (lf 1663171) (lf 945837291111481364) (lf 1663171) (lf 1663171)) (lf 16309182643) (lf 981874339434151964)) (node (node (lf 6936696433977169445004) (lf 122604942032908) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 131405532717199) (lf 891810587452260388) (lf 131405532717199) (lf 131405532717199)) (lf 2056439) (lf 107214866645050)) (node (node (lf 57727112241161) (lf 12819333180) (lf 57727112241161) (lf 57727112241161)) (node (lf 66526426882133) (lf 120958896275516) (lf 66526426882133) (lf 66526426882133)) (lf 3359031) (lf 981863889644126224)))) (node (node (node (node (lf 7158066364012550996100) (lf 9150512881256066826256) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433647) (lf 882810542271004722) (lf 1433647) (lf 1433647)) (node (lf 8191345281055680184474) (lf 15570108496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3260741)) (node (node (lf 9887652997285959254020) (lf 100061195714604) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 138001394393267) (lf 9127100424) (lf 138001394393267) (lf 138001394393267)) (lf 16577798375) (lf 107215269134371)) (node (node (lf 1319061) (lf 8265123242996786741326) (lf 1319061) (lf 1319061)) (node (lf 13356277897) (lf 801722102901522452) (lf 13356277897) (lf 13356277897)) (lf 16577650871) (lf 95668450738220)) (node (node (lf 1237135) (lf 1004413777510744084) (lf 1237135) (lf 1237135)) (node (lf 981902380672499858) (lf 1098993765584617508) (lf 981902380672499858) (lf 981902380672499858)) (lf 17249018081) (lf 981897981551394894))) (node (node (node (lf 1105927) (lf 783712100156801052) (lf 1105927) (lf 1105927)) (node (lf 3691405331) (lf 1004418178241675324) (lf 3691405331) (lf 3691405331)) (node (lf 15101304989) (lf 8117459203021131530290) (lf 15101304989) (lf 15101304989)) (lf 3277139)) (node (node (lf 13892706439) (lf 981902372551442476) (lf 13892706439) (lf 13892706439)) (node (lf 35738221912093) (lf 945830694042075144) (lf 35738221912093) (lf 35738221912093)) (lf 136355080093864) (lf 878307490117713936)) (node (node (lf 12550627475) (lf 9150593986731289870426) (lf 12550627475) (lf 12550627475)) (node (lf 12175328513094792527882) (lf 1098959680724140052) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 8255332443) (lf 837765199141748782)) (node (node (lf 1581217) (lf 122609103093796) (lf 1581217) (lf 1581217)) (node (lf 51133264076821) (lf 7748515307749944885286) (lf 51133264076821) (lf 51133264076821)) (lf 3375377) (lf 117660831318102))) (node (node (node (lf 9740061023700435124228) (lf 8043708243428550230044) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7852236821) (lf 1004418178912763974) (lf 7852236821) (lf 7852236821)) (node (lf 106389051217826615441096736) (lf 9002902928456405270596) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3490145)) (node (node (lf 5570224147) (lf 864793388674187322) (lf 5570224147) (lf 5570224147)) (node (lf 1441187619047702560) (lf 118756651761676) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1657395039200673872) (lf 85766403620892)) (node (node (lf 86322065875085) (lf 860285394489851912) (lf 86322065875085) (lf 86322065875085)) (node (lf 120959836651660) (lf 12616957988) (lf 120959836651660) (lf 120959836651660)) (lf 2007229) (lf 927848737836482614)) (node (node (lf 88859811120682653817520134) (lf 1004418176765280294) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215151174) (lf 103366038880306) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260709) (lf 8264843985735028801552))) (node (node (node (lf 5033271307) (lf 8043645199630836695080) (lf 5033271307) (lf 5033271307)) (node (lf 1499305) (lf 134155384815696) (lf 1499305) (lf 1499305)) (node (lf 1892515) (lf 9003002018643323879512) (lf 1892515) (lf 1892515)) (lf 3252619)) (node (node (lf 85771907383428) (lf 1116998268757901376) (lf 85771907383428) (lf 85771907383428)) (node (lf 1459212463387459588) (lf 1098959680723779604) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8121131093) (lf 89620667564060)) (node (node (lf 8117414155484147122316) (lf 1004410478438940684) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1071978770998050958) (lf 1044932977064558628) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 2023647) (lf 1008913531397734458)) (node (node (lf 15637749927) (lf 14966882372) (lf 15637749927) (lf 15637749927)) (node (lf 16711885015) (lf 115461874925636) (lf 16711885015) (lf 16711885015)) (lf 3522871) (lf 9150368766067990708240))))) (node (node (node (node (node (lf 1106053) (lf 9150422809263519252496) (lf 1106053) (lf 1106053)) (node (lf 58827026571307) (lf 1564752) (lf 58827026571307) (lf 58827026571307)) (node (lf 16711950553) (lf 13288210502) (lf 16711950553) (lf 16711950553)) (lf 3350935)) (node (node (lf 13624254603) (lf 927833889731887144) (lf 13624254603) (lf 13624254603)) (node (lf 2040001) (lf 1099000919121363032) (lf 2040001) (lf 2040001)) (lf 7047258181) (lf 3539321)) (node (node (lf 1237139) (lf 1008911877164236864) (lf 1237139) (lf 1237139)) (node (lf 47834057990151) (lf 93468420816916) (lf 47834057990151) (lf 47834057990151)) (lf 8121147479) (lf 819747502097350696)) (node (node (lf 221199) (lf 1004423672578670604) (lf 221199) (lf 221199)) (node (lf 62127843434513) (lf 990895278289027108) (lf 62127843434513) (lf 62127843434513)) (lf 9445859000902036996286) (lf 963875884313002048))) (node (node (node (lf 1409392645) (lf 1116971880478834704) (lf 1409392645) (lf 1409392645)) (node (lf 96218744414351) (lf 945860937054306354) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555817045) (lf 120960775323736) (lf 53332555817045) (lf 53332555817045)) (lf 3227975)) (node (node (lf 1171471) (lf 981890277923356716) (lf 1171471) (lf 1171471)) (node (lf 9224227824150620029098) (lf 103363220307976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16577781959) (lf 756694357259911184)) (node (node (lf 1777825) (lf 981902372551442516) (lf 1777825) (lf 1777825)) (node (lf 15637979273) (lf 7748479269057321205780) (lf 15637979273) (lf 15637979273)) (lf 13872528070710259515480) (lf 113262784528428)) (node (node (lf 2214830097) (lf 122606686879780) (lf 2214830097) (lf 2214830097)) (node (lf 48933972369477) (lf 97867675353126) (lf 48933972369477) (lf 48933972369477)) (lf 3219847) (lf 1117005970372755534))) (node (node (node (lf 4765048839) (lf 85767544471580) (lf 4765048839) (lf 4765048839)) (node (lf 1089971177395601554) (lf 1099000917242314812) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778327) (lf 8117540267814424346674) (lf 778327) (lf 778327)) (lf 3277145)) (node (node (lf 10035172900632860393480) (lf 123152819290156) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12953559197) (lf 9395535884) (lf 12953559197) (lf 12953559197)) (lf 7584210991) (lf 963877532305375248)) (node (node (lf 8043618171440365453450) (lf 1826879) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 981897982089117834) (lf 9002983966861419020308) (lf 981897982089117834) (lf 981897982089117834)) (lf 16846315707) (lf 107214061338670)) (node (node (lf 303139) (lf 120959097602084) (lf 303139) (lf 303139)) (node (lf 51132995510293) (lf 108863060230186) (lf 51132995510293) (lf 51132995510293)) (lf 3326229) (lf 1117012567442522202))) (node (node (node (lf 1122439) (lf 1008892084881096732) (lf 1122439) (lf 1122439)) (node (lf 65424633258023) (lf 111063492853834) (lf 65424633258023) (lf 65424633258023)) (node (lf 1013431976714764448) (lf 8117513256112264724548) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3178857)) (node (node (lf 12013707411) (lf 981886979388637242) (lf 12013707411) (lf 12013707411)) (node (lf 1597507) (lf 8117414146134136815628) (lf 1597507) (lf 1597507)) (lf 16846332147) (lf 878304192388087836)) (node (node (lf 103914654638229) (lf 1004413776705437704) (lf 103914654638229) (lf 103914654638229)) (node (lf 61028331806791) (lf 14093533220) (lf 61028331806791) (lf 61028331806791)) (lf 1056879) (lf 1008913531129298998)) (node (node (lf 8486322024707362447522) (lf 14966669354) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 9076798002144061571270) (lf 120958225186866) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457321) (lf 7895963147455695224848)))) (node (node (node (node (lf 1204359) (lf 8265006115321614434320) (lf 1204359) (lf 1204359)) (node (lf 102266058326154) (lf 14967079004) (lf 102266058326154) (lf 102266058326154)) (node (lf 67626206978131) (lf 13556645962) (lf 67626206978131) (lf 67626206978131)) (lf 3473729)) (node (node (lf 7453250302387237781643) (lf 92366493614120) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33539064487979) (lf 630578717038575624) (lf 33539064487979) (lf 33539064487979)) (lf 6778560549) (lf 3359103)) (node (node (lf 12282159251) (lf 981897974504915022) (lf 12282159251) (lf 12282159251)) (node (lf 14430101703) (lf 9932767252) (lf 14430101703) (lf 14430101703)) (lf 16712130791) (lf 107213658685480)) (node (node (lf 1319055) (lf 12819005460) (lf 1319055) (lf 1319055)) (node (lf 50033618231379) (lf 990899676335603748) (lf 50033618231379) (lf 50033618231379)) (lf 8658034753) (lf 1008913531800387648))) (node (node (node (lf 4630683653) (lf 8265123208911926280208) (lf 4630683653) (lf 4630683653)) (node (lf 855780147877691534) (lf 1044940128856637490) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1567303803656110108) (lf 134155183489116) (lf 1567303803656110108) (lf 1567303803656110108)) (lf 3244363)) (node (node (lf 9731956875) (lf 1008919572671741996) (lf 9731956875) (lf 9731956875)) (node (lf 1548349) (lf 120955406614536) (lf 1548349) (lf 1548349)) (lf 66528037642343) (lf 783715955024183312)) (node (node (lf 3959660571) (lf 1117012562409111636) (lf 3959660571) (lf 3959660571)) (node (lf 1044953874094915720) (lf 7748515297854340235284) (lf 1044953874094915720) (lf 1044953874094915720)) (lf 16712130793) (lf 119859854393388)) (node (node (lf 6509830161) (lf 122607492284452) (lf 6509830161) (lf 6509830161)) (node (lf 64327672045651) (lf 111061815083046) (lf 64327672045651) (lf 64327672045651)) (lf 3211529) (lf 123158389325908))) (node (node (node (lf 13355835527) (lf 85769423519772) (lf 13355835527) (lf 13355835527)) (node (lf 4094058517) (lf 1004421477313478724) (lf 4094058517) (lf 4094058517)) (node (lf 1827031) (lf 7748515319844572790844) (lf 1827031) (lf 1827031)) (lf 3244381)) (node (node (lf 720655664502898824) (lf 9150593962542034059310) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 516151) (lf 93467883945996) (lf 516151) (lf 516151)) (lf 16040714415) (lf 89619862257680)) (node (node (lf 51129237020685) (lf 860268901815189512) (lf 51129237020685) (lf 51129237020685)) (node (lf 1810635) (lf 801731996492808228) (lf 1810635) (lf 1810635)) (lf 2056413) (lf 1008901984982138926)) (node (node (lf 1400995) (lf 12819152934) (lf 1400995) (lf 1400995)) (node (lf 102762974726248130400632852) (lf 120957688315946) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3522845) (lf 1117015865977405536))) (node (node (node (lf 11342520453) (lf 1008892085954936860) (lf 11342520453) (lf 11342520453)) (node (lf 16577388723) (lf 1004423676739420234) (lf 16577388723) (lf 16577388723)) (node (lf 843877) (lf 9003002007648207601732) (lf 843877) (lf 843877)) (lf 3441009)) (node (node (lf 7748434236364146507923) (lf 927847081992372288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 680003) (lf 846758097832935444) (lf 680003) (lf 680003)) (lf 16577880243) (lf 927848736091652124)) (node (node (lf 121506572181645) (lf 1004423672310235144) (lf 121506572181645) (lf 121506572181645)) (node (lf 100949364644899552838074382) (lf 16375513124) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 2105583) (lf 864793393975787578)) (node (node (lf 1384489) (lf 105014769614890) (lf 1384489) (lf 1384489)) (node (lf 9076798001593970114710) (lf 111063291478076) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3408175) (lf 9150341744470226436112)))) (node (node (node (node (lf 1597579) (lf 7896134284241535614992) (lf 1597579) (lf 1597579)) (node (lf 33538124898317) (lf 16376389748) (lf 33538124898317) (lf 33538124898317)) (node (lf 104575551798932480008470554) (lf 14093533264) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 3178821)) (node (node (lf 24740957921293) (lf 1008898683024703528) (lf 24740957921293) (lf 24740957921293)) (node (lf 94905178124558541550600218) (lf 7231790284410349322248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7047274535) (lf 3539327)) (node (node (lf 1237141) (lf 8043744299713359953998) (lf 1237141) (lf 1237141)) (node (lf 8486466157489704943750) (lf 127553281785876) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16577880247) (lf 92369916395560)) (node (node (lf 1269903) (lf 860290892853379092) (lf 1269903) (lf 1269903)) (node (lf 102158438020455122562727954) (lf 134148203872292) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 2105593) (lf 113262784577614))) (node (node (node (lf 10000375941) (lf 756690502258327580) (lf 10000375941) (lf 10000375941)) (node (lf 8781505959233624260750) (lf 1004410481660166204) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832853149) (lf 7969840214434912895026) (lf 14832853149) (lf 14832853149)) (lf 3490127)) (node (node (lf 11745222795) (lf 123151745450028) (lf 11745222795) (lf 11745222795)) (node (lf 4094124061) (lf 7969840191345168711688) (lf 4094124061) (lf 4094124061)) (lf 16712016103) (lf 837759150552727568)) (node (node (lf 10537361547) (lf 9150566962934502342742) (lf 10537361547) (lf 10537361547)) (node (lf 50033081278475) (lf 8117459186528457113620) (lf 50033081278475) (lf 50033081278475)) (lf 17249018089) (lf 13087146028)) (node (node (lf 12953329821) (lf 122608700391460) (lf 12953329821) (lf 12953329821)) (node (lf 64327135158293) (lf 127554489745446) (lf 64327135158293) (lf 64327135158293)) (lf 3244301) (lf 981902379597906006))) (node (node (node (lf 7305658333200028598407) (lf 837755298235498524) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7852154901) (lf 1004413780866187334) (lf 7852154901) (lf 7852154901)) (node (lf 70925010313297) (lf 1098981670956695612) (lf 70925010313297) (lf 70925010313297)) (lf 3408225)) (node (node (lf 87970662154376) (lf 963870381587464246) (lf 87970662154376) (lf 87970662154376)) (node (lf 1564855) (lf 103363488743436) (lf 1564855) (lf 1564855)) (lf 1657386792662138960) (lf 878294296783290396)) (node (node (lf 85837127537679366701088780) (lf 860280996443275272) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14832672909) (lf 972870983906312228) (lf 14832672909) (lf 14832672909)) (lf 2105565) (lf 1116999921649516590)) (node (node (lf 1368103) (lf 1004410480183771174) (lf 1368103) (lf 1368103)) (node (lf 48934106488855) (lf 8117414162626811232298) (lf 48934106488855) (lf 48934106488855)) (lf 3522847) (lf 7600761199080276983824))) (node (node (node (lf 1138699) (lf 1116985074618040360) (lf 1138699) (lf 1138699)) (node (lf 12953510057) (lf 122610042732624) (lf 12953510057) (lf 12953510057)) (node (lf 106994141370981130044981282) (lf 8117540285406610391122) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3539313)) (node (node (lf 10182981046450943836164) (lf 963875879145603136) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1728707) (lf 972858889278357524) (lf 1728707) (lf 1728707)) (lf 9224480056519836713138) (lf 981891931620196380)) (node (node (lf 8117288054694580748428) (lf 860280996711710732) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 131405532684431) (lf 97861903990820) (lf 131405532684431) (lf 131405532684431)) (lf 2056431) (lf 963877535123947578)) (node (node (lf 57727112224777) (lf 12617244732) (lf 57727112224777) (lf 57727112224777)) (node (lf 66526963769431) (lf 127555966140476) (lf 66526963769431) (lf 66526963769431)) (lf 3424567) (lf 1008885487811002384)))) (node (node (node (node (lf 872488965) (lf 963849490866536464) (lf 872488965) (lf 872488965)) (node (lf 25841409253391) (lf 1004410480989077554) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029675162) (lf 16375513168) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293509)) (node (node (lf 10537246859) (lf 102260219002924) (lf 10537246859) (lf 10537246859)) (node (lf 103916399583387) (lf 972852292208590856) (lf 103916399583387) (lf 103916399583387)) (lf 15638257863) (lf 13086916643)) (node (node (lf 1220745) (lf 981897975981359182) (lf 1220745) (lf 1220745)) (node (lf 15638143175) (lf 7969795161945964691476) (lf 15638143175) (lf 15638143175)) (lf 2039929) (lf 100066497314860)) (node (node (lf 1826967) (lf 105013293219860) (lf 1826967) (lf 1826967)) (node (lf 1089988771729391762) (lf 990910671452045348) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 17248821441) (lf 1008919577168183374))) (node (node (node (lf 1006706695) (lf 819740897712635932) (lf 1006706695) (lf 1006706695)) (node (lf 133603213631667) (lf 972882535489667132) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810589) (lf 7969903264829696196658) (lf 1810589) (lf 1810589)) (lf 3424597)) (node (node (lf 13892968591) (lf 1008923970718318636) (lf 13892968591) (lf 13892968591)) (node (lf 4094009373) (lf 8117513223126915891208) (lf 4094009373) (lf 4094009373)) (lf 8255266891) (lf 927831143100301328)) (node (node (lf 14698111123) (lf 1117012562409291866) (lf 14698111123) (lf 14698111123)) (node (lf 12175328519691862294538) (lf 7969939277134040809492) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 8255135803) (lf 864786796906020910)) (node (node (lf 1843361) (lf 14965932068) (lf 1843361) (lf 1843361)) (node (lf 64327403610181) (lf 9002893904764476096550) (lf 64327403610181) (lf 64327403610181)) (lf 3408145) (lf 1117010368419266646))) (node (node (node (lf 1188972292462395396) (lf 8265069172313467502620) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7852040213) (lf 1004421477447696454) (lf 7852040213) (lf 7852040213)) (node (lf 106390194929471084095537184) (lf 9002920942854914785348) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3514795)) (node (node (lf 5570256915) (lf 8043645209526441345082) (lf 5570256915) (lf 5570256915)) (node (lf 1441222253865320508) (lf 120955675049996) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1990771) (lf 783715955829489692)) (node (node (lf 103914386186389) (lf 860290892048072712) (lf 103914386186389) (lf 103914386186389)) (node (lf 1695823) (lf 13153894436) (lf 1695823) (lf 1695823)) (lf 16443482301) (lf 100066497560630)) (node (node (lf 88859811120685952352403462) (lf 1004421475300212774) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215151126) (lf 107764085456946) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3309861) (lf 702640714223419408))) (node (node (node (lf 5033517067) (lf 8265006128515753967656) (lf 5033517067) (lf 5033517067)) (node (lf 16711606441) (lf 1004421478253002834) (lf 16711606441) (lf 16711606441)) (lf 1990851) (lf 3375481)) (node (node (lf 1237015) (lf 8043744292016778559552) (lf 1237015) (lf 1237015)) (node (lf 1459221259480481796) (lf 91269397528596) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13724918087124272316500) (lf 107212853608476)) (node (node (lf 8117414157133615890572) (lf 1004413776973873164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1071978770998018190) (lf 1098976173398310948) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 2023615) (lf 102265521045562)) (node (node (lf 15637749897) (lf 13289119814) (lf 15637749897) (lf 15637749897)) (node (lf 1777879) (lf 118760409858116) (lf 1777879) (lf 1777879)) (lf 3359035) (lf 8264961079325340647440))))))
set_option maxRecDepth 524288 in
private def p18947 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16a634885a88c931a4432446338d2218ca2ffc6910bfd17d634885f48cd719ac33c46518cd61942323c66b0c8d193e33e864e8c5f19f431745b78cfa16da23bc68908ed168634485a08c771a2431d45698d2615a2332c6970ad1198e34a85688baf1a3c2b444778cc611da2eac66508ed06262ea81888ba7175c0c445d18ba606222d4c5d1031100162d480048b4b169400245a18b42001214ac2cd05290a5e16682968833111420c43dd888e0f721efc44707bd0f8e22383e287c3111c1f0436f88920dba1b6c44906d90cee176833a867f0bb419f433985da0ce21cbc2ef072d117e221845e88b7110c22d445d88861172547c3c1151d2fd60d88bf4971f0b545c74c97889a325a67cc1cd19f133862278ce099e70b546794ced814633b267ec2f719f932fe2558cbe999b06bc6664d1b8b2a329a1d1c4f5074532961668ca4861b0bac1864c8d886e3232118c2d9046108de16c8236870311441c0420d839e0832105c1cf0415106e226841a868f0bd41a3437b88a20dea1bcc45106f10dfe228837e84eb0b5c13a439b85ee0e6a156c2d505590a9e16a82a6854b0b5415241eb839a07aa0f3c1cd03cd07b60e681ec841f073c107424383a2090a123c1d1048d0e7617b839c83cb07340f243ef889e0fba1f6c44f07d90fae22783ea84970744125424583a20912124c1d1049108460e78210862f0bcc18b43a185ee0e821f3c44f07cd0fa622783e888d3112c2344423889a108a20fc44d083d1076226841c8843113421044678896119a232c44b08c911ae225846a99ef0bcc68d4ce785ee33da668c1cf19cd06de0db8cd09937113c64d417f83a205fa119c1e503d612941194d2381d2038c6708cc09a4317ec322c65f0c8917de34185f6960b06ec06a467b8c3e19ea580cb011609347e0db82e49a3b06f4172422d8b0e08b40d24d1b80aa12ac18b4c65817602dc00e430185d20c025fac4430b2a117a56fcb1517ea053456f4b0396060ea41e183bf165d2c0e58183b707662cc2581cb3f079631921cfc2f7073d2c065808b0307962ef2580c3b707662c0268cc2bd085a341268bc3b718cd19062c684471a2a0e3c324864b0d221a3432a864119ae06041ef45cf8b1a0fe42168d0d02b306ac33081590c2a173a682c1b11a093456099853f071e10625c7c545054d2be657c8b8b15e20ec45c744638886118a449c3f907ea224a689c1ab085a3446221858d19ae1494687c6590d031a0c3404d0d888606ac216845e9a17128425e4c6f966a31b41d58c6897872d2463783b518f50e7e27a839e960b2c145e183b5177d34264d28a83076a2952683cc0516320ed4612439f81da0e7a682c4430b2a117c65582e09a0704c41c784169a03112c20281bf0b3211a2154c2d5055133fe1d0839b02220ffc1f64cfd81d20e8267dccfb075a0e945c64cfb97320ee45c54cf9809207aa67bc44d089e0e6a67ac4a9094a161a679c54505512be66798af5075a2be2679c3c7076a2e6a678c2f7073d18b60e684a103cd17b631685ec99df02a41124ced836a0b1421f8ce885570b541554ceb85aa15141554ce9827205ea673c08d041d08d616c823499cb121c25a4ce3899a120a1fdc3d107f50bf617482fc99c304341f54cdf85aa139c27582a68c3f194c30f4cdd8c42171e30385c691bf12ac46f4cdb81ea056266cc4a11969335e1fc845e99ab167c0e282e499a7131c16880a9044533461638ccf8b360b92666c4430b220e242304ccb996a165c2c3446d85e61144227831681af167c23640d181ae063c068446d889607142364cc9837602d40674cc796be07c45d543a381da0e8a135c2cf04d5331601282ff00b616be2d78618994f0b2c6534cc3804a0bfa660c2f3009e02fc18b4cbf84da237a65ec60919771a442f64cb98cae172634685c8996f18b43194cb58a82120a659c0b301a932c65b28bb103e22aaa0f4c1cd03d1237e0e688de995f14cc25e4cad898e136a1bec451017e0df2655c6110cbb197c32e4ca9859e329e0d882e2994b14fc099829482ff13d4076824682fb05f40c5817e861b1264023830c994707c4345c1d500ba176c2d7c68b0b5d328601b816d01f9327e0fb81d4993b0a7c0d2462b8c561a2430b4c9b8a3a04541f54c998356062422f85d10d22195264bc543083d021604280a4992b112c2364c93823a324608b81a481c7039407181a486fb133c1be4c8f85b208ca644c451099e0e02334c1d1191118f6228837c8c5b1a4433646238d1218aa2d1c5a30c4517962f2862c8b5716ac31e45a78b4e19a2312c4b508e613fa2f2c5a70c49178e34585e4845f0b6411745c18d12178a089c0e901f9043e33985c08213044c087801c820f0424083801c85cb0b4c1724c8d8a8604ec20f48df80aa07aa170c2cb05c1228e1dd83a91735228646f82b9056222844518427113d237e46e88df056a229c21388a891bf238421388de91bb229415a88dc9917209c41183f7103d322607384eb048d321e0c6819502f532160e6801108f607b2641c18f032e05ea0eac1c703a932060e68479047e07b263fc5730ad604e41544ac396ba09545ee4937809a01440d24935926e0fe41fa8934926f24f41f98936952700dc07e4a8f874e0ee45a04a8d951e2a3400f802315852a365478a9300522a32547c021004e00b45474069890211fc034806f0039) (ReplayFast.packedGroup 6 0xc023e6c50709da1a1432e864508c606041ef45eb822a0fba276c5070a4d04de0bd8ce9026e083a111c2d50272069210dc139055504d648a8385104d01ce4908385106101a60348072812b028c068407399de01cc037c06f128220d41c2892480df01bc1c48387124501be4198383103901a667781b71a6601a421f8d6b00de02541b982230ff6086c09a8813106620c4696880684370dcc10d422386e633bc4858941106a24fc0d7822286e7133c05f837e844733bc4a088d1119e23b410dc2c51b0e320c106808d06f50256677806f1ad602441a9809f06fa08346c380951216088c41a40958ff604d4409821b100d01a6677806900df17ac46540699b2233bc6b582f3036e0c443fe8c81041601bc24181351216088c04a80c500d104d61c4890911d624f415981331b7101be3e683890fa101a60488567062610fc179845109be15046a7855d0ab234f41ae83711b8a0dcc034806f026a13b26e2cab3155e2aa41e28dc389160bfc33dc67b09fd13b62408091003a13b46cbc9e5042a26aa276c5871b2e13bc2768dc29a7b0c7455182151539159e09b80b91a79088e0d682230712234447680a90acd353e15c8ca796ba2b5c10a8bc499030c44189843f05e60b1409c8cf31b0e0744106808d0906027c1ae8c8110030c7418d82008ffb0c441878d6b05e606dc67786d3102620cc41a87fd106220b42418593194e183430485f70bfe353c40382c5027233cc11c823f1002368e0828da29a9f0acc1018d4e9b2310fc1a2837d058a04e41a98d909b8705dc0c680ee9b2f059c0714d2d8362233e10182b30a7e04cc69682970c17180430547fb919e0e243fe45eb91920e243fd45e99b2e0bfa111c9091282232446788eb0437131c1598203043617a42f58cbb0c1e088c0c18d34997b32f41114d87858a361a6e0c1b11a5935ae2198d6a8acf080c159821b0bd217ac65d860f0446159c1704dbf827233ca6dec4eb0a0536ee098842b19b536e647588c9119e367e29f8d9e9b07175c6c14d8b8b2206bc6c545fb820a142c0c485fb04d536de02181dc9b4b133c6d24db5845e067413a4db384aa2aca6d8c36b0c6a196a6d7c23b1949369e0828da69b5b039c1214dab822a0fb26d4c10d07d9369e22382cd0a1608ec13585fd0cc9107617b82f50839369605f82349b3f080c6698d9f052d368e285826a868b0df46688d1282870d140a184209b4304142858cd69b3f18042f74085806e02126cec037014932a60868ca89b3704c420c4d99832e1082689c0bf1a25365e25a85a70c3136560cb80d49b270c4c1bd4d2b836234aa6c8c1b302f5192e32586569b1f17343084d8d815603226c5c4c5015633126c4c135026e0072667c1c1199d361e09c8cea9b0b131c3198d838cda13626c0c4c70cb619c426c4d7f84062f126bec5150b0d35ee264836a9af313bc2c34d778992088a6bac5a70bb535ce308865d08c535c605480c89adf166c68e4cad8cb619c40878655197602a42638cad0cbe07d40654c97992e05fc6794073814601ca6b6c0fb01f20072677c59919dd35ae2a1834182760d02692cd2509b1358604b8d609aa7164c6a94d6983ae08026b3c5990872070a6b2c20f045d34fe21c85991a7d358e2f086209ac302a410180c919a632e665d85bc88471524211418783560e2404b8ccd1972196c0c3810f0191357e285810507c135761c48d2a9a5313146944d5b85c234c40644d578a8e355a6acc0b101a9355e09e8241055935562638d539a6e354633b84d880e701cc0684d4f826614fc14b4d4d82b6172c0644d4b831e06740954d4980e22c126a3c04903d1351625081e89a8710e42354d41827610821a0c341084133260388cc8997306ac65c4d3f838a11aa699c0a3036a34ca69ec343011d34ee05180d299df06e46774d39828a152421044dd8af60fb226bc4dd0ace135a69bc1a91a6b164c1704d33816a034a698c5c30c2134be0598c8e9a5b16541704cb9999a32e40ad4d2b8b2a0b8465584609a5302ac1b54d278ce2136a33bc6130ced070e0e1846a9a4b34542314d2388c2345632e86749a27133c6474d11955a2aa41df8ab28b8b032c2e284da8b97043c2e54d0383ea2db267fc405037e3252677c43b08d5175617f861f0ba933662eb865499af06243314cc58192330e26c85c58b8a19da654c30f07d9328e05580ca99332d7c2458b6e98df0ecc586469781da13d41244695800e003c07e469385b2348a116c2d904591a4617b8cfe8c4b110c64c4485890a1892119c1cd0465190628386408d1f0fe468842e985d23312346c02319451a261fc8d128d072c0c637467d888a340a33cc58d19ad19ce2228d148cbf0b446774653839a336231bc2e9198518562ca8ca885c70b2c171422385a2088a230c44308c107760e481dc83bf07240ef422585a2089219ec2ed06790b7e16582de85bb0b2c16e42ff85d20bfa17dc2e905f50e56177839486130bac184430b85d60c2a20bc445082d0dae224836a8ba718542e946138c2a184a302c6150c0917f630a85fc8b8b18542e241898cbe06222e6c65f0b99181e32f86368b87197c2e145e18c0e17822ddc6070b7516ce30385b28b73194c2dc46718ce619c231ac6730c6917ae33985ea8bcf19cc2f3463f8d0618fa2f9c6830be5190e34186428c971a3432546018d1a18022ebc6910bad)) (q (ReplayFast.packedGroup 6 0x66c2268451123a10ac522885e86770244225844d08a210341ec83a514ee0cec062896d063a297c1b0891d0712247a19dca7700fa02440d1844b0326113422883db019e0c7452f89c506c200a448e833b085a18c42dd809887b7112c22687db085a20ba1ecc40d0346112c0c9844d08a2243c49583d908aa0d841c28a5f137620821ecc44b089a24ac22789271426114453b83d107ee296c4978cf7063a276c4b4828903ea222a1b4c0910346112c227819314d629b45378a69074a115449483d114ae0c740678a3512cd0d9e048894f0346112c2278193088211441928319019e21b44a58a6b14de29a44b38a5710960314208840f1472208c40a881f08ae11641b3836907b20f6c66b4a398896113c1c78427105521b604881a303260c940678319129e11444368a8114f625bc51c8a6090db02440d18193064a033c18c894f08961144425840d14ea25ac52e80c506c22054213881a909702440c9819b089a21b4529855d02f6212a529c44d116a112c226842d118521b604881a303260c94067844b089a21b404b882f085a2082436c0910346064c19280cf0896066c22684510fb615740bd885d10da0e144df821914751f6e0c9819b089a1f6c522c55d02f5138e20684e29487039c1244a3f84da19a251cc0c506c2205c40a4a35818a208a518c3d108aa24a2517c3d106c22432515c04709320c2a2d5c44d08a20d84206885c800b16ac0024a27889e11341ce8ce7001e11e42364817889e11342288817071e20622e8c6430ba1012e025846c9407185c17d49ef870624b24f6c0910326066c22680f1029e05dc20683b110c9273e08f833293971134228808d068d271e07384eb0491270606287d893770c7406749b5889e113446649b183e20bf2056c0ad1aed26a60d5899308c1268e66e80f6933f113c228890d070a207a264c0ad099232f24cbc593098a06b41c3897392e60b8a4c9cd1509b5262602182e892ef164c16f49739a4e183a4abc44f089a239a4a7c4e919cd239e074839c919b0bdc1d1443d8b3210f40dc47d186c22052343c5430835037e6ba81d480f30bbc06f80790b4118b6093811b034917ae24a8045061500d624a80348bc709b40f545a58bc61692205c51d0bd50cfe205833e8bbf00c43e840778bbe26ac03b855d0c5a264c12f8a308c5b157412a82531345138e07084e3072d177e4d580770bbe286412989968bbf26ac03b85de8c3f123c01882fe8bbf093412c89928b73163c293819985c605ce309868681db163c171407780ee25cc07682d505ae0b641218dad048a004c2758211135206644e089b513120ed416a858505b20b4c1648173191a271c1a989bb081a239c4668203116906664e5898904ba26c204dc2d505ae33f2047c2d505ae36b203bc2d505ae36b44c782d505ae097c12284eb142900d60228a2a8043187c1ac89790342187c1a58355129e00844d58a270912273c6b182d705b232140e6819900ee248c024803503de07542ec85df0c4616e4698808f003a279403d8ce501362964533899f098203a419f8a730679026e03d89cf1ac627fc3168a0280ef253c01089ab144e122416a82d912b207dc6bc81d50bbe16e46e2809b12ae01dc1084957929e00844d58a270912273c6b1897713da255c4f7804503ee0314345494f8c3e0be44a7497192f234c46cb462d89820d8419e461f939e26ac51384890c5a187a4a7c94f135500864d5862d139e358c4b8802102460cc24b8c971139d28ae1b0830a944f18b45084a2186c213042da8623067928762f2833c8c5b273c16b82d903fa18b24a7cd3113f627941ac821512f100860168021129d2546018802512a127a601283010b5e01724afcc8103a925062fb85d0927b24842f6865e8c3f371c30f89b5143a372c1268a530aba28d230fc9ab1b9e187c1268253128224f40188d630aba156c51c89971486048c51f83b9060236e44af897183f6248a49ec9410062358c53189a3127a07ec4b8804512bb364417f494183de248c4a08a8b03ee25c24a0c9410aba29124a0c1f712b1187e6e38d6314622884517861f03de07dc491895c8c3f2504018861f03a9250669889e90426157450c461f8bbe176c30f85a70602250428f850309d2156c51383ad145524f616b82d31279373e6e38dcd84aa27c26e5c9b504aa28726e4c04500bd371e16a82d705b209141218479001e07b2510c2d505ae288467e8a629b8b01ec04d4db9804636c60228d918c4236362d9805e9af719143314a7989820cf2010c02300422622539c36114f21034539499f94f2053c4cf4d79818a281a6b5c449015a06226b1c2d705b2356e255805503d9350e03e8d429a9f01fc260833e9a87177c2dc809c9a7b0c8c09540ed85aa0b5c07684f5049534c616a82d9041534b60b682c899fb13ac1224ce580f60272640c5df0c3e0bfa0b7c16f1525250624a8ce4927b24f4145493f89d233f249ec5730afe2496091853a92470b5c16c804903c9248626384d8922b164c485c1ad1ab5242601882fb1ac60752476c1cf039a08c21ccc39907dd23ae2798d7891a302b46bd48cf835e02ac6d884629197028c0da817a85fb010c012805f0b5e0bf241ac1450a92107a057c0af01620072413c59d037120760df88138b32350a403cd3105c51ff628d8274837306e423447fb835e0e146c647d1891e) (q (ReplayFast.packedGroup 6 0x3c4049894f01c2064c0cd81f714160ce44b18961069a0d5c4b3896912de05e40a885aa86730c944fe4233867207dc119832504b228da19cc193033603c40ba81a3136e26cc4ba8325029a254c06789c1137d0bae2af82ea8127024c22c8123132200bc243833b060218842e3839301b60ce42af8123132204a407b886d05d725d40a789c8846709644b04093872e274429a8123132209641298093046615744b04093872e00c424380e10246264419d83010c4217840ea86170726036c0e3833905d601144f485a1012625ea1cbc33912ea038424384ad0242009c19d83010c4216cc0948dc912a50ce61c9884b005e0384243833b0602185c31d862301b6194419c835b13910ce61a989bd081a0e5c23a833906c226fa328c3530ca200bc243833b0602185c31d89d110da0d6c5028a0f09c614d4119c23313e5194601780e1090e0cec18086190b4e187432889d1007e12d428f83530aba16142ad891304b236c41198960922726f44e48825081a10ba22cc123132200bc243833b060218842d985350ae2064c172858501c227441368233051607bc22c4825939205444d945858b0a26bc12c8a1a8b0b094c12789b28923244c4988385104911666e4895a87c3115443342338ae2064c02481fb04da178c1458479048a0b941368585034608ca1d1c5850346097c12c82530746278c5238a33009207ec13685e308f20f821d1c12904a6096422c849113ae28dc50f81fb09d60e8a248c355129e038412c833b09220f442ae8a3c8923112c22789290922278422a89da8923113c0fd888903a622ca1d1c581034601241d1445984a609642c081a313be290451481fb009213ac1d1c26d03ca091414c8c8e86770cec22c83a304b212444a783c7076a2a042af8a3c8923253c5268a370762157c52843a388b20cec1d1825f14a90e8e22c833b01e2113c22683cb1a120bdc1d1849088b30cec22c89b70796273222cc45908e7253c4e1445986760ed44db433b86760c941aa8458867703841aa847306760ec44e1896b14ea07dc011804500be16b42d185eb06c20d2c535447385e2113c22683a3129e11cc1e48493939a12461298a3288e7272454482551459116622c894f08e62a241e18a8488e70f241de8a8688b31164237c3bd076229fa22cca8107562a1219dc1a3032625bc54083590696261c5378a7b019e0cea207c44f08a2103a22bc19f032604aa208c0e701f903860708a0087c30914119c29904650386228844f19ee2742025c16d1b3900fe2488497092a00fc492804b01c2047c4c840e1892e125401f89250922276422b825312ca038201fc03f07e201640cf819306d203c40954369895a207a01fc495092e11644258495092e00fc4a4841081c3113c2288954807f125424b845902460da44b680e1004a2514249846f08e611044a7894b076a036c18086170c4218ec2e385b3072a0e5c07b8131007e07dc22b403f80c2017c0d38041007e17441f0496d90960c6424a84971292104429a850309d6288c12984569293097c22b4945889e11444a48cf7128925960fd80490bc525565118cf713a5252e227845113ba33dc52e4925889e11444b28cf712a9247e0f981f712a9115e227845108ad21b60fb895a903f207c4c889cf1097048c4c8481f82420d644bd4121824226b240bc26d03c91a36021868c8c63272c4f341218242272c318821513cd18c60148a13091218c431082ff102d18c60148a130bc218c440f8990902f04841a589fc8243048440b89ac903f047c4ad48178ac227e412d855b142d1f9e1b08a2a8fb70c744dc46318912327a2dbc48903a9115e24b8495081f269c67b89b887b306c42ca82e319562fd2090c12113210d9e1b3899486d3113c2288497092a263467b899a86cf09544c5433b86c2031440b41218676283c1b3812106d2048c4ab85710afa113429d83d9081e10341d2892e881f112c54183bb1266115453a43d9889a2a1c53f83af081d0da6507833b06ce04844ab81230896113c2268369150e2a0c1d2845686d30244509852114fe0ebc1ec4121942629c41b481210a42048c53643698ae215f4492412194e2255c53583af0122068c225819308a20da4536893314d20484067813486d3255c1f8836881c3113c2288497092a275c67b8a48800b0bb427180e1000916c620a841319ad1166227845113be33dc52f4457881a24ac1fb89268823113c22889e319ee2992207c40d125d0cee4c8833b06cd0f6e0fb812912c50e4e4a78a0a86cf02441ae433b929e284c225844f08a20d9c1b4833b150a2a0453d839307b6103c18e8a6107a20d8448c440f94f602440d1844b089e064c22680cf12de0314417838f10550f6e53d8a850122284c0d1844f032611441f983f907b6298467b831d13c2033c4b781f5018a1f9c144882c87b70c1408f8330872729ec03e82ed089e11441ed8393145e29821c9ca7b0122068c2278193089a114467b831d13c2033c4b781c9008607d44cf801f018a017441085ad072616821edca7b0122068c225844f032624a41e88a61063a033c51a896e8677253c0488a130346112c0c98451067629fc53a845507b624441b08a5d063a033c51a896a87b729d403e80910346113c0c98451081e0d8452e8cf7063a2774067896b008607d400f80c500ba0f6c2d8842b0b6e0262207c44b0326) (ReplayFast.packedGroup 6 0x10da1ccc4ab0b5d0446088839895f70b146df45b1888a16c257ac4a309052bce53d83bf07822c62578c68316060f041d38b42950b2da461481f31765193e47d8859085223e230dc64f0c3529ce5398a8515f929ce1d983cb15e9295e5398a571a0d2b3657081f315992aee55d8bf695cb2b9458c83c516192b961e483c718092b065b28c1d03e62ec255dcb5d03e62ea255bc5911a461362558cab114c117ee25285fa956b34d4558c67714b129e603f8a78955b0eac1de8c7a95430f0c1dd83a916812a7e147884095372b945c2821517a92a6645c88b7070622aa54bc4a503d12a2e64c848d091e3012544ca89152e2a641d98a9a95132a241e583b515812a2655d83b715712a161da8b9c950330ac1e58b1294f730145ff83c3161929be53d8ab114de2a7253dca7b1a062d3253dc1f703e22eda539cd07076e0f2c5fe4a6f83ee07cc550462b8c560cf231bcb8b15e20edc5c845a583522942030c637004a018206dc0db0b49299e02280431759298e5a083b3166529862c982e291b7141c46d4a5b97fe257c5b44a598b26136252bcc6f1621294e2c88d2489ab164c26a4a518b26135433b8d3493b32e3c4ec8cf2927b141c1ee460585e60bc419745fd85e60bc419545ab8b1a0fdc49e833a89db0b34284823b0cca17f430285ab03bb061414a4047808e07720b9c17309d9292603a8200948f06c42314a4587fe32a24afc48f12bd290623e84d09477128c18b4a3989d6091a4ebc0b506f5241e2c6858f120d258e2c789628d17008c345418d831a275a51acda304762382519c0e71525236e28488da93bf06a415d89df1b1e0552500c5830aee16042b78a008107020c04081a4929b160c2c0822904562532517c5830b02082c4cd8c9c853703ac14d8242945b08ec6d14a29865a0ccc1ff83169447022c0d24a1b87fe36a2500ccf503d918961fb81050c4927f6124827493e7062c6ca49ed832e0ab24f4c0ff04e92516221894507b5189621481310c49279e2bb856f06b6158a4f1c1cf039a07446da49e1857636ea4efc1a905760b824eec47909a1276e15d82b11081072e15381cb055127660a0820c93af067406a49d3825e0adc66d449b893612f2265c4cb090527462b78cfe939f074417b84f509051cce3988733090524960e781cd124927262748502938309f40f649bb818206924d9c4330841267e07a83ce87430fb41d083e6933702241064437886e35024cac58d08c525be08a8274929701c44a5495b820a0f7a0acc15908c11fc61c483830fe1117622e896f132a2e8a22fc45f172e256c579499584ae097c5be43a182220e820cac19504e904fe210841b027e33c24c6c2b91291261e2c8846292df117457d494d929a06924b6c2bb1a09257e018895e8b9f03d42e747ed99ee330411747e38fda1f8c4b5c3830fd525a602881ea92cf04640d249658d2e09d22d7c05503d101862d7806084e3014413848f591ea0e14483496385c205cc294494d832e2534117405d8b5a01724adc25716ed255612b8b4e84e309c40f54949836225224a6c29f011635924a5c0b5160925262ca8d731b8117a624b85e8928b14fc66c48b1870a22c249ecd0f08c52496059822e8bf708a4268400580fa00120e5c08b041900160e580048bd3121c2f44447888e17ea3e6c3f70f991a46673869086d3109c1b44909891e2422467c385119d244e263893c91130e1c6c548818b263552320c3f70c81199e1df866690db126c24143db83560f6a0adc42902b500ae015830090970b446b54825835e357233ec42b0cf919e62218678886b0af469b43998a2a0e621a0c435068119ce2268c8c8ccf122c180465181c603f2325c34301720dea2f5c51d1b55178624d849d0b0d16ae284826a883f04ec20f459f832a06340bb404f809e0692259cc19155a031456e447588ea2c7c1268af688eb09641278b7a88bf117c129825f1881117e59e82551639117622e8c4b04be2c8222ec25504a62d2a22cc02103e2256222bc8eb04910f86082850b04760f7c6908da287b710a422f433b87ee0cea1d1ca9f156a093455b439781560e1c262836c838b07142cf84688727165c29d415b8262056a1b4c3f30ce6192c22e415b8356056a19dc58d09d90ce633086131a3508ce12f8257135d00fe01f8233129e0ce419d898514fe0d542568121150a27b41a58a6c867712b419d80f1103d0cee1198355132200fc119833b05f2115c1d189c88677038419c84ad06760e941e884250896113c0c9819b06d2218c0bb80f1024224a422a898086d30e941e8844b089e0da421489288677109419c894f0896064c0cd84ad130604840a780f1067605dc1f08a7486d3113c22683d1074a249a19cc35904670384182803f095a0ca2049c88907ee223201fc09313fa0da419c8325046600fc4df82590aba28ea01fc33b01c2068c0c98359019e00fc1b0834b140900fe01f844b08a217ac48888150b4603141c4866712ea1224259434d8812140a19cc325095a0ce4090835912990ce64a7832512d60d641aa834b129a25bc4f6896685d722044468383111d08ce04981a30326066c42580f1067608cc19c89fd064a033c43682eb12ea26fc4a980c50abe05dc3ec433981260d641ed89b68467024c4a780e10326066c078833b04660ce44db89c3069a0d5c4de89bf139205e441285aa8673)))) (q (q (ReplayFast.packedGroup 6 0x33bc3c74187828e1e3c21c8962828f051c35e80b30f26061c0d78741098e109455b41478f261a1c3c58c89028d06d61f88af0830f0e243c9414781661d0426386bd035e0e2455b40b3836a061c1c88c41199e0b0c00b820f1a5e16040598d6503820b6400d847b028e069413881fb01a90e4668781b50dd60e443c78429035631fc3c185cb8f2613141c18ab68723359c0c341b5830e06d40598d3a830f0e4465c81870b9606dc36b42c185822dea37fcb1b16451b5e23f82630036091c008847b050607ac37f86d7050e1c0464c84b114de35bc2af86e3823e11722e5c1870b960e42302c27303d5173e13c87668b9706dc13c86e2897712ec3024187872232e42e7843918fe166c68e8425055e0b0c4d4843317ce061c39b87c50f4a025c3fd85cb02b5061e0d381870e4e131455b49a9834e11fc23d87330f421df43e5809701560e1c0978d4c8da31d9c20587b88b9f173c366856119a9173e2e786d08d6b0b0c6b745cf8b9e0a1c36a46ad8d6a102c36345cf8b9e1ae41668591084a10fc35281ab18fe1b041c184610cba131422489a90d5209dc35a85090cc610cc29f86c88b9f10fc35285cf0d5926a625889a88b9f0bdc17a84230d9204c415f85cf0d8933162c6845b07ee33343634cb9872206dc65c4cc399861f3c2c887d29987162c2c687ca9973005c00580a512c52f9e1c283890f491e56371840b0de51e265f38c2f04aa2daa386cae315aa0954563468785ea0bdc34345a18b4216b402f469d821a0fa21c8ccc50f2631fc3c186bd1972330c02c870d072212ec204860487231e3c2c881af098a0e1c34e82e70f2a33343c4850707ee118c46786590caa196c3218633021e0e5c3fd804500fa007c02f85ad0f0a040e2d0810307220f7a666c2f305ee04341ff83e89987016420285fc99731e4c65c85910b161e3c590879499731af43c98c7f0f0613141c380ab19721e3c6668cc3019532e6620878b070e02ac65c4cc5998a07bc6764d0f98821e2a676c2f105e617f41968409193133360d38cef0dd533163c986bd18fe1e0c1c380ab00b2331440e878e998b31043c58cb9835e032c087865b199a3226213878498830bd417b8543188131fe26782f305ea02fc1c04c6b85e20bdc63b8c6b076631f261bc203186d107609d841c98931bc41d1c3a312c530de3fd8cb901590e8e1d1819701461b142c48cef0f5e06bc04882f305ea1ecc2c8838906f61e5c2628cc48b130bcc17a80a9015616225bdcc7f1a3d258e17882f506b916663b0840b0f5516263cb8c890e8d11a667787ae874711fc17982f508d2140c1d185450ac616242b7859b0b321ca43d987850f5e0ae467683791b821b142e28796874711fc23485030f6a006c17982f70eea09240d981790246047c08b843d07d21ebc3d5850707ee0e8c4b187610476312461b825b16f5258e13c827d0f0a1c3c15881b112c607dc5c24469883a1eb423f801b05021d841238afb0eea14fc2344b7f8c163292234c23b05ee0a1c0d984010f0a11a43d582b10f5e142c0ee8dc095fb140c22f4aed95da096c5914aed96fe2bf41288aec96ff093c12e8b7e9377155c2a7858682b306ac21481589163020c4dd489786fa30e23fcc7f91162231a443c887070a225a5c6cb8d17320ed457b4d098a02120a44ac3f907e62252683c51107d5340e107820b011208d267ecc1f18320efc5fd4401821a144420083ea932b06bc4ca496f8a3a25ba647cbeb04a62c6261ccc8f19ed2c6e12a825b04be2c6a591cb2304a6096461c4b23965609345914ce787ea14a266ec2d505a634b22e2c60f0ce2171266dc44f1af9092e475824a99b30e1c55a4cbd877a0eec58c491581562452655c2bf030d18962c686249447095c5b749cd931608cc4e64211842202245114993898e16445cb8389132532a62c88b970712360264fc1a71ac132761a3835c993311ec25e4c9588fa12f211bc1cf046d323e64d88de960b009c0a6809c95af2c14562815115ad323619381208c5718ac30f4c85972e32ac5304c818856366a266c2d9099a161a273c4e919c1107e27384e9083d31ee0d0837e837f06fc2cc8c9498df0de41bd857b033a0fba625c37906f615dc6cc4423828a108a620c433083530a624e8515090516762ce846497ab1404265451385ae144c2c34937837e119a0f6c93703d92e8e28c83ec89e323ac12242e38a2a161c27883ee82e706b42c7817305c52e762a282ac87370aa407785490a8e0e6a403c50f0a1a120a2e2c4c5070e1362135c1ad04d50ff60d680ab0b2613141c385c484d7201c065423d847a09aa1d0c4b719690c562a185410aea0ff41d0831519692e5e2c88b96833316340cc833a972f06bc1c48462971714041c9461b8c3610ba201c59d080611925becc2b185e0ee460244a7894e161a234c59d080e11a211bc1cd046d2dde0d68ab495e706b41704a8189d20e6a46ec8dd05720ac444f4a7b95e62a0453d4ae595ca300461783cb162925961e38bfc922b0e1c48a45eb9802308c1da8b1483bb183430485f70bfe07741354115822a17ac64d839912c92d3e0ec8ba89697042c13a48d1815a234430385f0807f00fc5094b21837e101c2ce8c94963f164c6a882de935316444d44b05829e054c5854af585e62bd2483cae1042a2f42320c4270c81199e2c589068b5f009433344378a86) (ReplayFast.packedGroup 6 0xfbe16582d10dd50ed6202874686d3310421c849906d21ecc3e587c50c8233343de4369998605641b487ad0f820ed43ce8c7f03821d3465486c8876b05641da86f7035610b468686570b92274a1dac383098a0ed40ac81b114a50da666182cd0932056417982f7088a14fc1b486870f5e1c042eb86630c1219141f7876708161ee41c783df0302173c530814687df1114661870109321a1c33186450f5e05641d183d9999a1ee21d1c38f12b50da6661815906d20fbc0e083a3098a131c3cb8745084e0f6405943a399860da41f7849905e60bdc2348383083a0e8c28385090b310e8e29f8445059a05642eb89450caa1bc4523843f07460b1c0a3441d99860da41f784690706070429f8445059a12640ac842708b6195432b85d70b92160420e81ab13a511a60e082cd093205643cb86410b3a14244a285810ddd0fbe29f8445059a126417982f505ee1b1432084270d8e11d428483ef0bae1954662838318de1b021f7c4c5098e1b0463f86b086d304cc29f8445059a12640ac81af07122e5c32a83ef0a0e0da423443ef87de1262234c5d7098a131c39b879687df05645cb8655088a0fbc23485090bae1314263879918fe1d22234c159172e196c33883890daa13621f7c159172e198432a81af05e60bdc36886d50bae14141f780ff0ba602a405584688dab131426384698b3a31fc23446d182b22e5c32a81af0a12175c26284c70da2321405946d185e60bd417b8c6f0e89126636886d50cb619c43e984990872330c26c46d18fa610e43e783890da11b5621c87cf0f6a31043e3842719861f4c0ac8b9708b61b4636a838303821e9a35ec38909b11ab659e83b3165910e621c82f105ea0d7400b800b19de359c05243398672291a1e0c47f00360b0c1e089d887b716341ed468785e60bdc28385090da110ee05580a90875167617982f70eba102c3cc447585e60bdc356446985e60bdc39d840b0e91107617982f70a0e14243ca415987e211d40ac43b5836e051a0acc3b507e2056435e859d0f5e107437d801b00161a1c3e0842b08d11af636b86bd07ea0ed40ac83f1126e1eba36bc6bd0f0a1ed21dac6bd07e60fdc3da86bd07e6107437883b508521af420e847f0036002c07e870f0e821b5a387c15905e60bdc38783d11682094c5cd470f966e094c5c946d782b20bcc17b8c4507a230f21dac6bd07e605641da46bd8f5605641f886bd126e1ee235ec41d0de6006c005842d08d303f40ac82f105ee1c3a20ec15907e20bc417b841d08d2209c36b87b70f561ee421386bd0e1f2a3c59983ab8756319a35ec3f10d791b5e1f88159104e1074387872905021b5a394c3f107e61f041c784bb05021c540ac801108f60bdc0f5872917362f0408f81f1157d1ca61f882f105ee0ee467d8bbd023e07c455c470f87e20564413841d05e20bdc14086d707e62a3c3e0838f165e0ef463346d787e205640a4847f003631243b084bb0e1e0b143ba82490e5208ec0e986d688d311a43c1478f898a33623c2c78502b21e3a234c78502b211a43c7c3f51a021f3a3c1c78319de1ee23c5c3a5165d1e161f983f70f691e0e3d583f90f7d12ee03a84ba8eaf0efc5fe475185960b4405987508b13029c2c4472f8b26136a380c4c5098e10ee3d08c7f0ea105663978159087610fc379443b82b210ec38083f3087e1bc2380c43f0df510ee21d83f50ead10ee590843b0e011d5e21d86f082b3056428f83f10e8f0bc41798329065601d464c41598872056239bcc7f0e8d0f0613c824682b305243978561084a006c00582f702b21cdc3c1875707820e9c07e8b268eaf0fc417882f30f6a1ebc1438147065601c43d988250d891cde3ab87370f691d5e1f987cf0e6f0a1c15d814682b310943d587bf0f720a1c0a382bb050e051c2ca87570f320f0462087b702621cdc0ac43c185e20bdc1d583c1189d1e0e17882f305ee313c1e88c4c8eaf0bcc17a875713ae1b1a3abc8250f791cde1c187bc8e5f0fc423a44238eee108c3db46d785e60bdc5bc83d116e911d617982f70d3910de5b48bcd042a2b720b8c171049a094c12a8475086e157c2fe811f168d10de0b882530d7a0bc417a82f716622ce459f843716891af608f85fc88eb1cdc2fe4171847217f40b88b85023e11d20b8c5fd02e2157c5d082570dad05c60b88b9f0d7a0ed2375c0b30e8d10de20683ad076b1a1c3d64391876a0abc23f847b05ea0e4421e82c7086e1ccc39781471a0a109c39443918016006c07e86eb07221ca2375c55d076b1bac3ab82f718b20bc4628801b001603f459483b50e511d5e17b8c5905e231440a4843f18b60eb46244737823e2ca2375c6eb16d2096412d847f00361cdc23a8b470a061d0614082468e6f006c00580fc8e4f0bd417b8c471886103461f46eb96d217f417a87270dd6096408f8b388e4f17f417b8259023e2cfa375cb69087e1074375840d0e5d1bae2fe8259023e2d1236bc11f15ed05c600d82f100160bdc67d8b8d01fa05c45cf46bd85ea0bdc5ca840d1731172e12a8c2a8933131c26287a718fe1d5a023c499008d0e4617882f7160631b40c3cb47076a31e20a3c1870f1e051c0e085810dd606ac1c845819882005c178843f014632721c8c147038231043c58783030e1e3c3c284270b950ba655e82e918c1070617982f513ad061e6b38147802e002c0c380a5028e)) (q (ReplayFast.packedGroup 6 0x70c0ad82df0d961afc00886ba85ef070c0ad82df05ee0bce17986ca85ef070c0ad82df05eb0e241c3879e85e70e0c35f42a789aa19dc4bb42a58e6a1e44159877e846f07440e782a5054e065c2bb823685bf02fc26782368387056c0e681cf045e063c409415b8e3a0b7c39f81c30dbe1d4c21a860f0ce2056c40e874f05ea1d0c66486af012e0e2456d41c399de1d3c3a982f705e60b7c39f81c305ba183c33886090bfe074457d873d02b61c742a882f50e860d04699874b0d5e14fc0998389052e2b6c10a8b6485eb13141c18a5883870b7c39f81b103521d3c67786de82b70bdc0e8855d0ea6056c36f816d05ea117a0adc71d05be1cfc3a982f70ab20d6c04882f3002a00240a48435014a18440e185cd0e9e056c3a5801705910556129815485ef0bcc38e82f7060f073c65342f785e60b7c39f81d1039e02443a9859313b22fc45e28bdd16ba1cf414882f50dbe094c4ef42f5814633bc35783890e9d0bce38e82df05721cfa178c48106990b7e16f873d04f20a0c39c870504760bc40e9871c85e307445ad42df83a2073c1618b8e802f051400b41f98b2a09aa008c1b10706131400841c18596163c2838d7b1279024e4498092836b125c24481f309690666247848716d905660178158830f2c4c65e8b14830b307c587817184be2d920acc9a30601051e5818683036a061a059cac317f1006e56b8ade802f07440e78549055900462c989728017002c3308613030a004400b8287028e164c15c82de8017005c0cc801b001602cc0a481f91642056407e87af01ea07020accc41033202cc0fc801716421f040ac847f003605c417887410e4d0bc60c280b3057e06640ac856118a907e600881590356261a059c199030a005c0ac81f905e21b84059898d16421bea178c01703320614008815905e20a1c0a3898d05721c0458f41f98332061400884c703f2051c15c8b1e85e3101c21e41f9850e005a0ccc2f5030a004400b8159033212ec178838903f21aa2178c01705ea2c8425d818502b21c540fcc1d316d1070600b82f105ee2cec29a86ac830b056417a839080230704179876b00220bcc23d81eb0e32056400b8409060e2c843e584ad199a1ef40b881851b4617e42fa85e70c1207e40ec87550c2a02ca183c1591509061600b805903090bfe2ca833885eb102400b42f38502005a174c50b07450b9e21689d28383005c20484ba8333005c0388185881217f20abc5770ac5005e1da847f05e211ec1798017038216040ab81990df601c40c281a9065a12b43e587010e660af4528419982ae005c0e08581188205640c281990f5a1bc4214896c8333005c0ab8185036233340e0858118820ed41b4815905fe2fd432b85c9033210744f086f283330ed462080170382160417f8157030a06c417982f100e20cb425684990a0e105c347418581660f040a34157802e07042c080c318820ed41b4849902b20bc417982f70eea1df43738779079a1dcc2c68d0d199a01c432c86550eee0cb432186490a0e12b41ee867d0d120c1c1b084fb05d1005e62083b506d212640ac801705e60bd417b8157087e0f3c0cc869b0efa1de435c83cd041e163421381af199a31cc6388bdb0cf21ddc26086590caa141c321864907be061420c853d05cd06660ab843f079e0ed424c8159002e361c10680b303321b341ed83d88333055c21f819902720b141e7815908fe06cc0bc8503024631aa0ccc157087e005c6c3820d016606c41e783690932109c666841d09fa06621e7c14906d21dd41628c4882af31041da815705fe1eb437884290f5d0bfe17f8427085a1bda17fc6fb08561f020abcc41076a12640ac815705fe0f3c3a886870d9a1bec3e0843b07b204c40d3844507de1d9c1d181050ba10fbe1da86cd0932056413c814707b713f40b943cf82b2163433c8d0d035e1a9217fc3b5093205643d686f107b61eba0abcc41076a12640ac815705fe0fbc3d686c50de21ebc2c486250ec209e44b6814685ff055c17f8499071e13f424c83b518821f0432c86810675055e1b48ccd083a1eac66686c70de604c407a83b507b206bc32b85c902ae025c39543cd98820da43ba8779071e33343bb42e789fa1a0431f849902b20b9c1e642ff89320bfc32c8ccd0f561bcc27e840b0f550bfe32a86490cb21a0431f864318820ed424c815905ce141c1ee82ff0f5e1a8437d87c10cfa320425f85650a7a108c1e6c525079e0f3424a8487005e1752211c3b50f5e105e27e849885ff126462082ff0f5a1bdc27e8c410f5a1964205c63f02b2267a17fc2ff081619640ac86430932141c1ef81850caa192420b8419097e108c2c683dd0d0211a421c8ce688d3056400b800b05ee31d45cc8361014a18ac03e8ae888b700944ae443985e20bcc25681290659108e17b82f117f9102e32a864902b2196432184990a0e0f7c0c284190a7a105c25f83dd0d020bc417b86c5081631841c487b288171a7c24c858d0a0e0564173848b05f6185c23b84950a510bfe32a864902b2196432184990a0e0f7c0c284190a7a105c25f858d07ba1a041738525092a0bfc34f8423090e102a211c47f05e20bdc2818c6885ff056424c85070cb21a042c6864307ba149424a86550c920f7c0c284190a7a105c25f863f05ce0f3c1e6802f090e0bfc30b847701ea1a6220ec2f505ee108a205c4771405) (q (ReplayFast.packedGroup 6 0x8745208017055e120400c815b05a60b1c161859b0df21bb436d86e5089604cc10186f511a2150c21883350b0e071420d83e519e1056e097815502b600442638017055e2ddc3c6415b802204bc0aa8015098e005c1578cef16ee1ba2097c0150d4633bc365401582aa00540ad86bf0d6e1aac0978011098e005c1578203015a17bc65d86010cda0a5c2b284d882b7055400a82f3034e004405482f5019216f465d8cd302b61c8c101876e82b70524008840704061dec0ad818a880f34fc39842f5812e1cc469f872285e700440548017055e164c57984070b8a1c920c5c48103a22c8457e412d96322c2412a8aea814b3254167401583a2073c00a8731173a062c409401582aa0bcc0d38011012e35c42df85c9002a052400480a5002e0abc0e881cf02590bce00b82af00220b0c44086ba82ab055417986fd0f461f2400b82af00220b1c16287910efe1cd46e0820309910bce36781550f921e8c00b82af05e61e44695842d0f610bce00b801105861cd43bf8097186d05563678cef0dfa069c3d18017055e004439a80971ae216f40878cbb0c1e02b4101877f05860b743c8412d973a04b4563815515a9041e17a82f280a7041c095404f80a6013a205c4b705b5101e04b890a828b051464b43fd878205da1f7c08d04190f7e5c4825716e10f7605e801c87b70e1c4b543d99b1a18a21e7c4a3094d002e0058d08879b002c61443c1801636221d0c00b07410c560058314876b002c40343a380162f521c8c00b09950dae005886c815f002c0574369801635b21a6c00b19c50d060058652860f002c66542f7801632d2084c00b0211041e0058106803b002c00e42db8016120a167c1cd14de0b3c16d811f15d50b7e12a8bb8859f03c416f81d1059e11740f982e794462d6a16fc1cd14de005c008855f023e04a454282db16d62d3457581d9077a120428182810ebd0b6e0e68a6f023e0b7c16d81d103e6094c5f442df83a207345d38b4d04a62bfa16dcaeb03e62c5a167c1d1039a0b3c5a8825317750b3e0e881cd04be255215bc3f712910ace0d582e68563131c39742a5855e2bb211ec1b119090406080823c85272534517429188b226aa135c543136509962868b8a846f002c10e801118c908861678446843f16343e6420787862ab2102cd130fd9005e102821f002e08dc110826504d6081c391871f05221cc46e086090bfe232c09d8daf0e590a466b3823684d710fc00b426584fa0994103821f039a11f4381871f15760a0425e4265840e087c00881cd169e1c0a11bc017036e08da099c1331b3d08de10f8237040e081400882d103a207340e786ab0e6a1c8c05484c7035a164c69a8bc5175227dc3048291052616a413285d701fe09ac38f4207840a087c00881cf1afd081610f81d1039e2e3c00882a50d6e1c843bf82210ede2d741838bc5035a0d641a98207040a1e3c5f6862b17dd0a960e881cf171e1c8400b80a3043e0c1a146cacf04262b1a10fc017036e087a110c1b7002d087e10f81d1039e2e3c11082b90e410886158821f83a2073c5c7876f056a1c8a0adc019001203f200bc81d051a07440e78b8f0022073415287210db61cc409781ab002e08dc5d482930442087c11d871f02b635bc391401783a2073c5c7801682b7110c00882d103a207342ca8dc10c2218240c4815b0bad0a9614681d1039e2e3c00882030ef607440e78b8f0022080c1028207002e073c0e88b8f060e2d741a9835917de2fb43bf8bf1070618aa146c1d1039e2e3c00b828c851f131c2c88cd30bda1af2146c1cf1789099e1348188846f07445ee41c38c5e29e20adc50513d104160f88aa6802f005c39082bf0dc9005e15a82b70db500460ad81c30022249417b8237070a1b3a008c1c30022056c00b81d1039a073c49288ed045e1a9c26185770d9e065c15682830d6e1aec0d886ab05662ad200bc01102b607440e681cf11da08bc2bd8577032e278c15680170e120414383401782b6005c476857b13c6099c141875884cf056c47681cd039e005c14181d10aee08bc0cb82ad0ede041611d8be2802f070c221815b05be07340e78595002e04141468dc10b8a23b4117857b0986029c4f182670eb50a3600b81d1039e2f8c1478bca820b0a3416d8237054a02ac0d781cd039e23b4117857b098615dc0cb819d13c61da42ca82cb1b8234ac4a48611084a0fc4303836d06d60c1419a83ed08421eec3e1850b020a16c200bc15b0386005c0e881cd039e23b4117857713da1dfa11bc2df0f45005e2ca82df03a208dc6958dc10b8a1dc400b879b08522bec376423785be0abc11b87710e4222240e7821704322d520e1c1c302b60b7c3cf80110e261f24262844903a207340e7892511da08bc36582f70af615dc053819713c60ab43b2877b04ce0a0c3c64267859e07440e681cf0b2606b45f18bcb17620a44132c29304ca099c66b4339973a0b22135c50504e900460ad82df124a0ce400882f70d9e0e143d14011839a07bc5608c95050e0ce40ad81cf039a08bc053892500221b3c3c88595196201641354011867216440e68ac1095a07440ad88ed0aee073c1178197055a15ec4f180a70986249465884db00b20c843378a1b002209ac2fb87870ede28b43ac433982b624940f781c305be07343cf87c90d960bdc6588b6517622b0402c81f3192a0a1c1fe878c8023) (ReplayFast.packedGroup 6 0xef41e484250336064c0c181770146062c01882af089e11342288203122e0b1c0e988f1110625240b9828900e5080e212819b0326060c0bb809100620abc05583850406109c0ee83b10792062c227844d03a609fc47f887d043e0a24482427f858e00c2110c4250336064c0c1817701460244018844b089a0884158892a84430774212819b0326060c0bb80a30122062c018844b08a2104c20a829505660b1c227845111ee23bc405825f04a6074c0d780ab070a088443d85ab11a609fc47e42b3855e094c6e086110c12170c2ff8ca505661fec162880285670b144714295855e208c12982c5058e23a447d8295035a182c16e42b1855e1134228890f104202ac1c282c711f2080e2ca890a83bb060c4c841d9884a066c0c9818302ee26441e483c706b229520c1c03102da080c0ee8031058e062c0c1895702da0abc22684510562243c47c82a703b224b2158ca0b135a25ec20682150c622812101c4250405060e227844b056224a4226892b08a224444ab803101e2062c1578441058a0b1c47488fb059a14fc49884c50b26369c46c82b3141610341e883d30bae15a4304863505c2060c1b742b3889609f444681d304ad0ac64ab803102da03c40ee812113060e94091898483bb00c40ee83a5075e0eb415883230aba2952158c55d150d07764ab8031056229fc1dd81dc8563255c1918a4d078a07762ae8a8283630f14526418b831606c401882af084a112c0c9819b08a205dc04880a30fee22bc16388a9122a231a0c5c1b112ae062c50541b1836200c422684270562077416388a68563113c22688bc83bb06c41f9842700620abc2268451115a25241c188c48363113445a844b006222dc15784250326066c22882c7115622942ca81b102ee024405187f3070a02ac48541b180620abc16388a5089622dc162889f01e2113c45985950a7e06c40ee889d1b82183430486810bfe329414088bb07ee0cec12a8256852f0a04499418b8896113c22688bf11860e3c45b4031884a064c0cd817912ae05ec465814906a60d64018818b051f048c527418b884a064c0cd817902f60d640a488cb12ae0d4c018809103160a5c14783ad054e048c11942a7889a11444f7890e852f11342288a69149629d420683ad121e24b444488208317066c212819302f60d641a9817912ae112c226818b14d2292c53a840d075a24aa0c5c14903361094465819302f2255c0bd835306b200c41478297149e0eb40c54297884a064c0cd812302f10a3e4ab8269824629fa018c42507e200c422a818b074a0ee4526418b8ae2112c228893103160e1c488403194d2292c53a89bf091e00c41dc840d0c360c020eec50b047607741704267937a10344e14257938a048c4c5423394da103453f4225889e11344ab89b515022732101c193033605dc4bd80f10241076e541825f138507160e2836713490766262812e838b08cc24941b989ee0b6a0c5c82303721f620adc50b12b504ce045812512cd041e1c28387126102b62b080ad0ab62ee2056cba904b62d32052c66b0b4e121200ccb4b0515005613386648013056c00486cf002a1b4c00c86a7192a062a00cc1cd149200243678017055e0a0c35d8011098e12b415340158012056c00882810d6602b40ec82890d4d00260998009002a1db413e80a50e35005600a813303a2073400c896f021609d413e856d192a0b3c67f8017055e1c2c3888713020e0ada0c5c1d1039a12c43718a6e803300540ad80ad001204cc00b82af002207343ac8769051606b416e81ef0c1e01d4338818b0402010c0e284ad05610056004815b04f21da469f87650712076a004c0150266056c00881d1015a0764141871b192a00245b78b5b16da148412b8b6902462baa004c283002202b40ec81d10032002410182550476323c38482c101f9080e5f58be90a42097c5f281231611076e0e881a797c6307c12a8b64802b056c09982630516004405681db03b200541af81d1039a01d40c58201038a069c5b241c5818a056c056801506be005c0e88019034e2dbc5ad8ac704ae328457541a78046017c2d685b30b461884515861f034e09545f0831b17bd069e606831b180904ce144815b050e02b41408011034e2c8408381d902661da20d3c011038a07643ac81a70ed10716008870b0e2e069e0d684c7156102b60e881cd0159062e0e880fe82b7157400b4155968a2a3c599414b835e0322099c3890ec9041e38b86a707121c4a07fca9d1b662a92056cba705be2d3200ac0ff015a00543d18385103a1f2207fc6cf015b005440e8106802b005c157801102aa131c00a80ad02662ddc07f41338b22361207fc155015a052c00a81af0022164422184c71a520e5c0998ab714a6104c20a83f1060a004426382d103a2073448984d91b0619d428283d5109603fc134827507da1d8a099c0ad02aa00540088591026619d4490414b802e00443c082c705861c943768c9f0ee104ce0d780110152005c2e180c902661e041638725012e1bb2099c1af0152170c06485910cba11845cb844305a234a41cb813307ae0fcc0c4814b085e19343118d4f051d04ce05484c7124219b465d8cd3044a353c2f2830c815b005400b80110d7e04cc35d82c705861a8c35586b7040602b42f885cd05661b0a099c015002205542638017055e04be0d88ab4802b00440978155002a))))) (q (q (q (ReplayFast.packedGroup 6 0x34e06989f8819f254c4ba800f141e068c0c9845106920c6c4df80cf137a26e406287d081a726b412a800f141e157c50b40a3823e254a039c895113101a64e183d1081d010624f8316807f09b46d6402d87a20c3200ac44d089e071446681db1341003e020800f002a00fc0348d69005901a60398a1280830054007803f142601a40f989ac806312e416d400f802a14cc020802d03fa36f401881ff001e15e42b8844b0326066c226855d05ca0aa4450896113aa0bf451b404183de00542998503002a11e4657400f833e01040c9800f025600541938a13007e028c0f9806980ea00b6018802d0896113403440a3802a0104018894f0896113c4e189bf0fb628c44e24091820e2442007c11f0072010400a8031129e00b4225844f089a114407e8013001e02441a382330146031e433886307ee21aa051c041002a253c0078451089a00b401c80fd002602442818347046611e4018844b085204c449980a3195e12b401884510896244401681a3089e11341418d490c9e24c44cb8c8a814700c400a80f1005a112c2268a13007e0484291807313be2234141864e812300c400a802d089614cc1448a13007e01cc41c8429111901ce0eb891f03ea254a007c02d0072005402080fd001e004c0788031089611344958865035601cc299881e80e71134228890f089e249c225892b09f2140c497847907ee16ac236834714be0d84536404182460102034c839111a10a44454041881200544c88dbd0b0a157400a4031805a01cc00a894f0062010452683590696260c5358a7506c2297418d8121063211ba020c015129e00c41e383b904d22682018c02d00e60ec41d283ad0062264414783590082048418d832314da29dc1b08a5e80832614191881e806300542ae802d0af2066c4e5835306960aac4f58a37133225f44e3821702a62a7c50f4015889e11342288015068e0d2c009839d0062010454183ad14a901061d781b0806300542288353066a068c2258193089a0104495890f125a00c40698820808300b400a833508a20d4c02081a30896064c2148911116e024408380688123068c22581931302025c034c0d3104501060d1844b03261144433885b10d200c406987d8802b00b400a804100d20244039c0730856028a034ca71075e01a2051c44b089a114442e842d123902461b08091075e0e941d68a65150e0c6452a406994d6255c034409181220eec1e2806912ae29fc52e8319149902465418a2714c901ce225844d08a2217c213885c8083010453a895714fa01a61e4899080830ebc53e4015805a10942bc8571089611342288563055e010400a886710b62194434841307061314097864f0586215c166845110b6131422588670706164422788630882360c283850b10d609ec42940158af215c4212802d0ac60abc225844d08a2005421481ab121e0a9c49684c5156a193c2c8844d089e249c03486750cba118c1fb8287125d01a62268451121e13142c884d8802b15e42b884250ac60abc225844d08a2244449589310826131400a836100d2354c47d4069889622dc49885790ae210940488562802b00b42bc8571084a158c2258931089a24ac20984511222131420682af002a169432782c311d201a4228844b12221314220828504ee24cc46c858b09d901a622588b7111a074c11289c2802b15e42b884250ac6112c49888b7089a24ac2098415081a0abc07080a3128e01a447d81a9002901a626980e103ae11442258911098a113c494844100e601a433181810c8a0f8a051c451089624440168931098a22dc2bc8571084a158c157844d1aa6193c048c2c301220b34474409180e611442258911098a11046c1858b12660a1444681d3135901ce227844b1252141c285893304f62362034c4ad08a2112c48884c5089e24a40cf84410afa11341b284d31b42236413a88cd03b6207a00ac45108962444262844f1252110416584350b262ad430886090c260d942eb80150a0e0a5c46c4041805a29c4039897f0896010443388b7012e01a44114073937a097c12a899d14662892034c4250346064c4bf835d019e053c6464041808210a41538a68808300b4228886910b60e0c5344031898a0e0c2c88d29196e1af2016c02d0062010453881dd04be26f2020c4250336064c0c1835302ed00c62ae8030805b00b41128041005a01a419a84250336064c0c18177014611342288267121e20841c289be808300b403481dd08961134495840d008208940ed406983ba0ec423981d8808300b419a894f04cd00b60ee8221077a10940cd8193030605dc0518091031600c4039802d055e112c227844d058a0b1c47089031202094c0e98ca510fe180c32182e904fa2352016c3bd0762112c227802d008220ac16281d3100a1fac1f0827d0ffd010615781ad008202ac064810f0c1e0b72020c2af089611342288040805b0abc225844d08a201a40d6802d00832474162825311ca2dfc16e402d8896113448a893b01560bb42208415066e06b4165802d038e074c07982dd0c22170c0c480c700821682034c3bd0762112c2278441089a1144415882f1036074c209836106c61fac0e0828900d101ce0ee8221077a0ec4212819b0326060c0bb80a3031600c4157844f089a114421380731052206416381d3101a37043f489490c1a0d843218289127a20c2039c42703ba) (ReplayFast.packedGroup 6 0x13a0c9c99b0325021e54e8aa3042a2a42040c081010d0e1664583e510560fd44194135870a04d41fc83f312350f961fc83f3105904d609a838507ee24320f4c10103d1060e086828f030615ec2738af487c736740098a9287c32d944af8bfa87572e845cf83af173109261248330850b0a141cc4301860233da0acc0d902b103ce29580f28413326c46f83e707d212a44b4415587220de209eca8f027a0ef43c5413d951e0eac0aa4109802e082400e810902790f7e61a825316490f6e5398636854b2f6462f8bbf00fe3172111c4b704450946128825b049a30ea128cb9104a22dca0e0c2a503810f5e2678a3a82d70df467b416382d6058c05143d582fe04b21e9c87b07860bfc4464249912e0e620c0c24913ba060212ecb0f04ba307a14fcb0f17e209645b241b5836a2baa14bcc0d17722f4c03f8c1483630a5c0d883c9053d0f4612c83d083bf125c0ef43d184a62f721e7c3670a050f2e2ae8501002e102c1c88190878f21a43ec838910cd0f16657859b0a9604c21e1c88d111e0e243f243b384da04b20dac25d16dd037e0da848901bd0e7652b839f025907760ee8b6c831306241388106872b15341ca439b96d2172c5f2438f961e097c60f42cd871e1fca0eec2cd162d04b60ee812c830713740c143978b2e158a153c2d7054d0d963f2888f111a32a443c408d802e02341b28cd0872b15d42b5853a871f22dc1c488b8870315ec2bb84f707210dbe43987e1071221d21b3c47909790d8e5be836317fe0f146134365827a00720c8c59703210d8e1df83bb18010d5e65e8187078630ba1a4c9710496095a1a3cbb5185a07cc5b5433b8676300a1a2c8610fbe0e1443740698fc6221c3f183db00d10d0e1c8837e867b2b845b6821917ed0cee5d581f316bd0cde1cc84ab04090cd65b48add04322fca186cbf3185609745894309821627f2183c2b913b50a76279829c844b07f4112410183ae040209ec13d0735045628e811486030df41cc42f595d62c1c10a8ac485e730245e68c19182201fc5d942ed96c22d8c5a68b6500fe2d4a173cc0516be097c586429f87620a7c63442ad863e30e214bcbc3052e345c0d8428f851e033a0eec0f103b904165ae8105175102be05781d105590b2e1da82ca83230ed40c8854b019d0a7614e824483d301440f442e395d607cc57f41d983b22e0a16fc39906590b7616e82df11920fd445f42df85be0fcc46042dd91760b7445b42e183ae079c080c02102010b7e1fc82dd87ee22ca10bcacb042e2d62109c21904262b4a0a3c39f028d0b465eb8ae7042a2e1a167ca9b059e2b441098ac8859f085c10c8b56859b097c61842cb82520e4a163c00d062d060e0c18ba305b50b0e5718b6f042a2f4a160cacd158d073e5af8c0504aa2f7a045ccc7155101fe260807f06c228743f34057839e045c06980390146015c045801c856f2d745fb81f7154d0ace5ae8bf904be2c2a146c9e5042626aa12bcca7051a086410b8b528097020c02540af85b6355c05741a1826232ba031c0631ab1021e04383808327095c0c94191876a14ea066c3430c79024e0c881a1019901ce049807283cb01440f242b18402356c196426f84de033a0b9c10102e50a9e00880ce83d704040f5429f878e06c214bc1b107962f0a14ac54705b50a3e66d851905b50a161a28cf684ff0b640d58cc084f720541c188228023146c28b82da8017165c10e80110a5a062400542778a5a14c406742319a0608c2134c29f04cf022c1074257853e028a125c5510ab2033a119c19103420352060c089018108b6254860482f3065c0c78178844b14dc68541d983b2315a111c3b501e5088613e8d5a843f0834099c089026508464ee836a84070f0405141f581ce00720eec1dd05cd07b65b28adb04322fc20eec25f191d076e56d8b65042a2f2a0ecc25f164904be0978246838f06b43ee41c584b2096c58c40ef81de02ba0e0c6ff07be2bba028c051009a028a0d8c1b103822d0c1e28b2e83830eb41d78b348363298c5a4404f8116028a007c00f009d06ae00783ce8267003c09941a5801e13c20d1c00f1161067e00789ba8337003c3164193801e08420c5c00f0495062600784cc8307003c1714181801e115a041c00f010505ce00781ec82df003c2894153801e1942098c00f0bc104be00788ea8257003c1114121801e1a4a083c00f045904060078cf481e7003c18340e3801e324a06ec00f1921034e00780e2819f003c2c340a3801e0692039c073112101e6238833c80d30e24442405b8656127c25e401588f2140a007c015001e15845074015802a003c2ad8a0e802b285c4fc80f309c2096c12e898b019e26dc24583b3002a284c12b811f0a42254c33d85ae802b03cc12d80cf136e09744c580d3135e095c03486170b46016c4d381fd094209b467c801480d316bc051405b84b6097412b80f3002a0c8401689b8802b096c4a980f304b6033c4db8025076609744c580d3135e039c4a184e1002a003c507844b089e11040b7897504ae16bc30b86210c3a168c31d85b30c8e041c20789a700d201141fd826d0f52235c1ca8309125201e402d850901ba040405581af1281041e021805b018a26fa067c25b04ba262c0078a0f06ae25d408f825702420ea406740f3802a270c541825b147900561c6894f12ae0052070c013041d034e069824d1359)) (q (ReplayFast.packedGroup 6 0xbec30e866b0c8e13fc6068c2b07f63092056c01900ee12dc29985390a3e002416d84df015a27ec5068a1512a205a2056c01900ee14e428f85330a5e14dc00483a1096e0b6c19584df1642033c056836301a6024416683c306e210640e9808b153a10c45b740d3983e2fec2188aaa815b006403b8537001214e4299852f0742033c08484b706562c842b0843f06b610cc1408117023a237c056819f1a2233f40ca830f06ee239c06980a303720ea412182a103e206220cac06905a20654151419f84b60b341e183c7032b0afc082418b86ba0f9c1b882c68213006403b85331516002429c84b70a3e29ec16d8b2109be0b9c17d81850c3a0b341e1866b03a613fc5b740778032147c00481090a6a14c42a582650316047c19481d9004227ec03b8a11131e111401385e883170064084853504ca152c2ae853100120cbc0ec809b13ea27c412689aa8213006420482650726143c23f40198032154c2a5810902620f1416b828a821300642a9854b0aba04240048d6f0252019c194828b05ae0a9c0c18af507ae13ac1cc841a821300640048dbd0212342c1e2841a82130cb400c805b1b7a046c1ff81230aba35bc281828b0212139413a402f87be2d9200cc019005e0c84004849b097a12740ca8367031506562ac855108f2092a0c5c11f025229ec0df80091ade0a2c16b819f024e0dcc0aa83530901049e048818a805f00640948329037e047c036806714f6049c017830f02e900be09481bf023e00bc6a383d7032900be53d8185059a0f0c17381dd025a2a140e9839f15d62dbc5b3802f0a4213846e14195823e0464491841d0bc608b4180824b0119049e53d8329062205d200cc05b07e200642b785770b0604c419684a3080a048c1ff8127023606542b0827105262b94537820506c9065602d83ff0246101400c85830ade15dc098832d0012055c6b789e7087e0d3c145818515ea11bc1808195099e082c537818984ae0dba0bac0910309006602d83f1080a048c1ff8189097a342c1b3831f093a00642b0824b15ca0b4c14883d2803300246b78019073e295c1e98cb102ea02441a981548313016c09383ff024610141f8832d066e15642b08551031229bc13f8ae506c909fe13f8234831304041cc8055083a08b41348188866f0cb402d83ff024610141f880091ade0a2c00882d70212067c537844284e309c4149833684f7076c1f04175801202441a1815502ea0d3c13d448381f603e40af80a3001e0f740204285853604b2084c26d073201541808337050a04241a9803a890305f410f83630036095c423447f80120b6a23ec29902590f1616983c488f722944a488b6844f0d14113832c888b1114010405380ce014a23cc2a708ef0b4c1454227840a0ac2060c227018111d605e8d9288e7027c2b341f583a207d202bc11f00ad02be0cb80ae843f34c410f446f85a20244151806f09fa0afc07a8b2a862718f4168427b80360f1a048c491012209ea066c3130199086610c8b5e88930cd452d440b9a72150c0a1820e868b12e419684ab04010c4e189844885a31fe43f887f7070e22ba10bc35d06320de2109c213042e0b42151c34505460e241a2840b054508c611a8231032e33ca0dcc54f037102461c4809084332fb410c8ad888db0f040bd42b5857e0c1c15a885488d305f4572801b078e08f4433898d10b108f6421884d109e08f43ea446193b2082a0fdc1fd03f60cca070c0e1019d117e6d2899b06f50aae5b78bf904322b8a05fc0bf0335091622c8bb881d7091c12280eb19d508ae115899a8427084c168425d8ada097214ac29505550ea65b483a916dd10f61bc837b0ade10f21abc25f1539061e1ab818718560f24613445d83fa07ec13e837d0442117220cc37d0732106222ec37906f60134500445995fe097c5a6445795462b3c0628bca876f308c58a83b7185d11465a28c7d076e31da227c51519c100165558b65180e306c5f18c0f15b6305c01180450009113601089ff005a282220dc41b0515112e004801d026608ba224c3dd06fd111e16a8242888b28440f989aa819b00741ee80cc87070e0c40843a987521d5a221cae507a51106596825f18c510f60c7846a879b0f346d4443b92be2a7221cc2ed12be0b9a1c1c383101d10d64fd895f135506862a58553034110c60128dc284b72fc411fcc1f04b62d920cac011047e0654679442f93f60a4448489aa87bf0f7c12c824d163908be11b822e8853156c6804423818a01821eaccc104690f461ea8a5682d705ac19643ad8762259209ec13d0bd630841d68bfe849f093c1e88b5a884306cc1b48052883b0cdc10289c084430884100441b8022006220cc37b06f202f454b4175832e063c0ba441594b610541dc83a517f9105e5b28c1d03ee2aaa20acb6b12be3002209cb6b185a07dc557410d99c215fc086440f97522a9c17e8bec87070e0c1c48808881b0e1c47943dd81720f720abc56f02ad102e1c187d682d30efc6e1416182d20584051405b80b60cca098c1310979101e5c08c3304aa314a1f4c1b307d10a3e2008c9b0515043608683eb0ada0a3a1f6c4b109ad0bfe44682ff10f50a3e2ba857b051d0fa60be8ce914850f9e1ae837119390f960bf81c085470d143ee838710bd09762ba857b0afe0a3a0a3c147038107660d582da831709740ec40e1854603840c5404f8112) (q (ReplayFast.packedGroup 6 0xa46a1808480bf095c00d884700be2074426405f806e1f5402f8389109d017e04583f907e6214442484010a22017c36d8597062a05bc067817f107e0b4c16a884310820c1c164823b1431022e427803708a608f4141808b10a200dc3ea81af130e196c33883ed106d022e01b8453050e08f202fc84f0ade017c67f884c80bf022c02f8845006e1f541c380ab035e028404e80c880bf15ec522805e8117213c42884c3006e1f541438843035a274442683891561017e424835f099e213c4e8884d013e02a402f808a8153022c428884f0b2220f40d78289106e32b423183f3108d017e42284cf107a02a42bd89d1109a017c0a58a45021e212432d83f71329017e42284cf107a02a4427858b098615ec0d78a4510920fdc4ca89930cb2195432d8cad095e190c65d810f106e197c0658043003e017c13e85ad107e168c1858d5e813b02b40d780a1194602ac2c684c3132a233c32a863306da0c1402289950cb2190c03e801f0af61b7436c8a1b1092211c283809d020616d2056c3f9108d028605584c30af616f408786330cb60db44ca830507ee286c424409f8712022e01b87d4810b00a40ea4083887e05f203bc27303cd018e5638a9103ee2b8202dc3550109012e00b83b50725010617780da8077057c06e403780e20254038823300e2034c01d8077065606ec06880d5031a252c0318d4b00822a4c0748d0700b606ec01d80d101aa352c01b807700c60cac4a58041031a2a4c0748d07089e140c04181f503de030c025407780e200ec069833280c3099c12b403b80e210240dd80d5016a048c01d808b00c20c8c20283ff06ce140c03b8a99030901de1b38503073901860dd803b011632cc06180d300620b7c03b8a6f00c210ea045c1bb01aa02d44f98cb30466048c01d80c3013e09e40f280ad06460d9c20285031516022c05040ad93e606ec659803b0466027c13c81e501aa02d40588a6f01a6101413c812314520054050c3d105d600ba04fc12300760fc404f8323080a0ffc0dd8cb301aa0d9c0588d45016a030c2818a8b0142022e045824503a6262454e40a1873a02b204fc0d106b2101401d828b0376035405a80b10236048c1f883ff065a28a467b87fd002a29bc1cf8a570159012e54581cf00c203fa01dc3f1050606ec06a80b501a20384191812303fa32cc05f84050076049c1ff89f3023607bc050809f037632cc06a899b13e6030c057839f07b62a2458081b112be010c1a8844100960a92057c339038100ee07080d10646048c13e828303fa06ec06a84b913e6046c050803b013f140c1788dbd09d203ba01dc1bb01aa32cc4cd80a106b627cc0dd80d515ca02bc01d809f056902be19c82c9053a02ba093ca9908f6229415d884681c306ec659827d0562034e1ac80d0817f0c7c11040ad85d60bfa02ac1cd00aa007204fc017052902362a1813e810b005c17b839680ef2d7c554868d1755012e246868a80770414207403183322d7c2448c028033241c5b6400f803201d4007402f96ca048c1c7402588c2095a007c019051200c4012800f0a061394273400f8032009419984b90062156c2a9846503f60cac2a5855d03de002414185031b7a1394274827d005e105409e811d007619cc0078d31051a27d2007c0fb019e062c0ae809f001e108201dc6950082369423083e304ad00be272840f005e237416a8cdf15f60514067808503150096018842907fe0064141811b0246009418f80310aa6140c272801904fa157401d40258062152c28184e91b7a15742ad801903de0cb40fe802f0bd62be41d68a95161a299c012848f12b900be20788dd03963694048802e8063012c0df803080971014018c01900ee0cac0fd808d0ac200c41878363012200f65558bfb176226c45b24031803209f404685610ab205a403b8333097207ec19581ef001202fc08b811d06c62a2c018803d1b4a012c2bf85831a6210bc66e834880970d8c00484830096064c164835d04f6355c1b882cd015a10dc07f870d018a0e1201ec317012200f4555845b17f502fe2b0836305ce091417e8a9506ae2aca046c1690012006403b833309720bdc0fd81ef00620234069825d19c2273c0708157046227641b180be81c30d6c545825b03121c3421180fe81a70cac00480d302ae0f541b1840f11ba08fc0e5824101220b3406682bf01f60f1a069c43f06b6112416e821905560efc0b5408d803209f40b4800900ee0ccc25c82f703f60cac6a5808d061e0382046c1ef011a055c1868363024e103c1ea82dd0c7a23741f7821b02d5023621f830d05ba051c0b54077803207bc004808d0ab215442b0827d024601dc18f81fd15ca05d41b9864b041a0b9c096812f053613bc069858303360dd4176838f052e116412f82fd1529034e63d824a80ef0ffc00c827d011a0cb41a28201044e358c1348076811b05a41f8801903de09f41ff812301a60c7c0fe808d01c20de422f89e704ae10e2070c12707ca295a069c01904fa034c046c353069e11a201dc32d0562034c100822705b20d4c02a822901c200ec046418984a2101a0b5c0c7057e103a0b4c283003104be01882db02020802084c38311ea0e2420640d3856205ac10040bf91ba103a056c447025d01de1008055062e02fc110401980ee00640568321096e14cc29c851f0012047c16d84df151629ec09682e709ea) (ReplayFast.packedGroup 6 0x15742ad803e805700442ae855b013a05f46438c83002e06cc0154021984e22845f940038402046408f817900060802008c033013a0084008827d087e027a019c09d01060086010803b06aa0d641a58033009600fe0d98136806700440f7807119de0524019804b02ae095c189403b80420d540088071001233bc1ac834b19060b142ac855100c200ec23980bd06d100ee0308355032e063c01c81ef029209f407c81231b5a08dc051880100660a5c17980a9012100ce0ed8c1f16ca2b6c607848d01090086038800e802301c40568071001e00cc21f8c830ab20b14010801100e233bc01c80f9001208dc1ee80b705a2069a019c021007605740b280328077008408f801100e206dc67781b301f203ec08b812300760354015812b02ae04ec01f80670966309c03680e0807f047c46e8871016600fc0824067801203341688c1b0776307a030c089041d005e0ae813900c100460108071001206dc67780110af615bc2bb8017058a05b40b3815f00ce0674115807b01f203ec09183dd045e10dc108839300020a2c08a807280f7041c06740678042012e0b3803a802f004421f8156802300840388009024601ec00880b10095004603880210366045c03d81b7051600442ab809d026e095a008c0fb01f206cc00482a7002210fc2a0854505ee0c240f184ab03c2005c1b483c10102019a03dc0af00e200240db807b076a0a2a03dc0af00e20024008406d884e1fd2010c43f013a06cc01080710b3e003c020c3271a7900860458559004201fc04582c50366042c027820e8043038c04e807f00da022c00c8561008206cc0bb819700410106045806d05ea0b0c13182c5151a04b41d9825f08b21a5c5638b53153a072424b8b6700f6010c0208db681c701fc1d9800080ff06dc03f857b004e0a2a04fc1b3050a05da03fc08b058a01fc096406d80da33bc04f88b680db022c162806d0d2e04b2036c43f00d9027e0db88a501160abc6e086090bfe04b4162889f055e08e434b8ca50ce622d204ec071015901ae2a9809f05b5014e4e384eb08220b1404e4007800e0034029406591460eaa001c037001201ac0328002812b01d4198407180e20252028c0510141038606884b3066a1fda036c3b700da2c441d78b18818303840608aa116310386060845116320ebc59f406d876e0ec41e48c2480430084036404f8042013a01dc02100750376010813081b300840d040d580420582067c02103d1031e01080f2817f00841e540b780420602058c021044502be010824a80af008402b40a780420642051c02102e5028601081ea80a30084028409f804206aa03fc0210349019e01081a280b300840a9403380420372018c021019d00ae01080a2804f009c2048392804f0a0401b80090a02009c2bb834d0056082c1068013028228e42ae82a880570a04280802b0aba03ac5c7402b80420a1c01b82890502165c01385770a0200241a682e100020e8c29a855b0aba2c840c18069001e0d2c5f88c1b027e2282013c0210a9609da005c021041e082c13380b701c5000e01081b304050006000800317a22edc537800b18060c746058ac100fe0d2c609400b806e0be40074003812602bc16080a106aa0d1c0a78a6f063a0004001807b004e2b041a582ed042a07cc6728bad14422eba001cba503e62d4a000c00114de047c058808a800329bc10f80010016008400080bf04ee08d45378129072a029c5378287157602840948a85023e00dc02c8347080605e40a883bd10ce21643ec845503f100060108001017e07bc01b8009000613ac1a68d6f0aaa1534137828a800702fc0f78037001235bc20d4001817e00041ac80bf000229bc0948a8501420d1c1de8abb02a20cec01881590066019c04f400194de04a454280a1068e0ef455d8151043a0b0401380c7067600c401586170c4217042e385bb01ee000c12c80d50002036419e8b4d09d6091c13181de818f29bc08f817d02522a140508347077a2aec0a88125063a272434e8467018d002e2bb800a817f1574058ca6f023e11f40108a6f0266083a050ca6f023e0b8c58b409f804200dc225409d87d2104204dc37307de0282049c037001d023e038831d001d008604d8021011e2852010c9ab016202bc4b8809d12f200a40498a110b6e17642d180e10042075c16b82d3024627241458a0d10021132047c9ab011e373204ec0210126284405789790a3e027a049c0af12f2038401080930a662854246832712b2281c02180be8127027404981ff12b1024e057897901c20c8c50680af012615cc2bf831b143633fc6bc838481c3038404dc98f01d2026c50a825f135503a64f882531355038605880af12e210d2049c0710125037e1bf82a2818b0f741bd40c1818a081c1e483b118f101760d480ec808b011402e404d809a030202bc11d00ad030e061813481b710cc20540d5855e093a00bc017036611b2069c0390225032e6988192819306cc1fe40c5840e1142001c027160a053400180f680bb01f400f80c500f2017205fc0c50d15017e0be805e80f3188c2d1804506c201e418540b587d60a3c2b68d1c8163047c14840af806e02b61ac800e80db06cc01b800900da019c08c816307f902ae00480cd00d102a61dd878881430de4115837a813f00a40f980de80ef15d42b6810100ed027616b847681170acc0e281b4810b)))) (q (q (ReplayFast.packedGroup 5 0x34c12480290585007601b800901220ed405f801706360e4a00ac037070a030c00a8918801f003c00bc009069611d41bd8379013605540c7819d017215ec2b7830306aa11ac00e8111000a000c0168297002e01040188027064a00a60008201005213f41e1403185e6352c1658001012a01ca00bc0d3002d00be00083c2800f00dc0048006805b117420c40298052207444c402990ee000c41d8029085a2242014c89b000620ec01b8cab0fdd009653780ab0009008e168841900020dba00bc379018a039c1c04015870e24e2002c025005e30640028c1d004600b401c80170a3e148460f8503139206fc001844f002a03f200bc02d06b200b40188be30076307c0028023002e307401e8b6515b600a4016803b000a008c60e85b704b6076c14c800a807b177405285da80770d5401c835900a500c6016835518360014011801716ca30742448255183e0d641a58adb181e01f401885d90bb6188c31d85a709c612d460b8471067e24fa018cb65005a0d6456d8029000a008c60e85b70aba07b200ac50300e60054272807504020cc408e827d0242356a016cbfb002e2d94002802f0bbe18642d3861d0cd6008c60e8c19005a307c2908484805b2d940168be3049a00fa016c01716ca2fec00280230bbe185c2e081d109d628fc3348bb104c6011c603854b00d5008e08f8416802f00bc60c801717f633f41dc83a7183600ec60b4017802e012c60b4017805e30641d28016800b00bc60c8051182e00141d383a5002e2fea002c005023e0144017832b007a00bc0fd8209055a32fc18083710062069a002c005002f0d5460d4005812610940288c1716ca00bc60c8005064e2aac0118017176232c4021831b180e0f640164017894207340fe82251a160d041da82db00b613dc136811d002d001601c805106b20c9c1a5831b00a60012028c0930097000c069403f8aba2fc201dc433127d00be01d802e804b0094587403b8076048c5874025804a00ee078855d053d00960b88c1e80430024010803b02a900861b9803f013615742ad850109d213ac66f803b087a312c63780ad004a017c16e8123004100fe2ae855305ca063c1bd803b8696003a01ac4a509a100ce15182d1057a0422018c4a1039a031c1e7402b806a0d840e18626802f0a7414d805080230ae4130400380e202b40d980110aba156c00181b719de05f4643817b19d204ec00b893f0aba156c09180b500420b742968533004d000e04e8011000613941448502800700442ae855b02fa00cc6c3802b036e33bc00184e90a02107c0918ce105ba0082001c0110a96154c018855d0ab601c400482db06d6129400140338022) (ReplayFast.packedGroup 4 0x84c167842b126900060018019006e024c004835906060d2c1aa801b0046095c10f820d08c20034009881700020094034839109d6055a00dc019006e006c034800100ee00d4057401b806e024c1aa834b0606106400083c30036157400b831906ee061c08e80588037006401b809306961064000802306aa0d64004821706f218f4187818f033a032c21b80a700e5006601b809300120d2c1be835900d20c0c1aa800101220064094811f009203240c382a30aba006a00cc03701260d2c1be8091003a01a4000835506060d6401180630826000c1518033085a10ac04b814f056e20bc2a880db04d6050c00c82f501ca015200ec03701260d641a5837d004601a41aa800700020244192831900c6104c00c804d0bf6000c06d80df085a10ac04b882e8033021c00c801d16c62d840158b52803b021c10a80d108ae024c0028215003e0d541a58bcf179201f40138bd106362f1c1b08079008a16d431c81f101320e2c5d28453085a342c191801c804f08540fb8045178e0c6421b81bf08aa1faa005c66709fa236c29386850cfe19142fa800b11aa24040ad82e9146a0e3441a8902801716e40d481c6800f0a1c01b859b0006035c049834b06b20d5414186b51ade09e40de855d0aa2001406e800b000e061c050802e80170014011811f0016)) (q (ReplayFast.packedGroup 3 0x882005c093063200dc40e80010016003c144809100de048c27e8b1901ea000c151400b81260c641f88009006e2074000853506aa000c010828304fa01bc16880910546042468c800a80130ffc006803700120432006c0010512024c01b881d13920034048835507fe024c0258186801b0c3c0074001903a001401b809300020c8c18d834b06aa036400b8003001a126c0ab809105a201a400483cd050e0b240c381d31a72239c0328b6e801b00dc00080930636036400b832306b20d5400182a301220b44181834b001202c425e8d0b06ce127405783cd011a1a44060811d022e003402b804f133602ec0fa8230801b) (q (ReplayFast.packedGroup 1 0x1bc00784fd000e000c08482a300ba03d430685f3002208e41cd855d0669003e1fa8014801b00dc049800d0042005a006c09306960df4000831b011e) (ReplayFast.packedGroup 0 0x28001051200dc056800b0012207400682d10122))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18947 : (runProg 6 (evenMask 217) (s18947,get4 s18947 0) p18947).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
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
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5898 := (m.poolC false [23] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h26 h76 h82 h88 h90 h92 h100 h102 h104 h106 h118 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u28 := (R u92 Z1394 92)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u117 := (R u126 (R u118 (R u102 Z2787 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2793 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2796 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2799 102) 118) 126)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s18947 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4836,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z6368 u24 24) u88 88),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u76 Z2278 76),(R (R Z7527 u24 24) u88 88),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3591⟩,⟨⟨(R u65 Z221 65),(R Z5285 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u92 (R u76 Z1430 76) 92),Z6660,(R u92 (R u76 Z1430 76) 92),(R u92 (R u76 Z1430 76) 92)⟩,(R u113 Z2538 113),Z3860⟩,⟨⟨(R u15 Z524 15),Z5739,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1736 u36 36),Z7058,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u126 Z2992 126),Z4184⟩,⟨⟨(R u15 Z727 15),(R Z6076 u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2029,(R Z7238 u82 82),Z2029,Z2029⟩,(R u127 Z3260 127),Z4522⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4884 u106 106),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z6414,Z1142,Z1142⟩,⟨Z2345,(R (R Z7552 u24 24) u88 88),Z2345,Z2345⟩,Z3641⟩,⟨⟨(R u102 Z286 102),(R Z5358 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1490,(R (R Z6765 u24 24) u88 88),Z1490,Z1490⟩,(R u113 Z2624 113),Z3958⟩,⟨⟨(R u76 Z606 76),Z5830,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u100 Z1854 100),Z7104,(R u100 Z1854 100),(R u100 Z1854 100)⟩,Z3085,(R Z4266 u86 86)⟩,⟨⟨(R u79 Z754 79),Z6148,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z2134 u106 106),(R Z7286 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,Z3317,Z4636⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5076 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1280,Z6516,Z1280,Z1280⟩,⟨Z2401,(R Z7617 u104 104),Z2401,Z2401⟩,Z3718⟩,⟨⟨Z349,(R Z5406 u86 86),Z349,Z349⟩,⟨Z1529,Z6873,Z1529,Z1529⟩,(R u49 Z2719 49),Z4020⟩,⟨⟨(R u79 Z658 79),(R Z5869 u120 120),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z1899 102),Z7159,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 (R u126 Z3151 126) 127),Z4328⟩,⟨⟨(R u79 Z792 79),(R Z6210 u82 82),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2151,Z7384,Z2151,Z2151⟩,Z3395,Z4696⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R Z5169 u120 120),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R u26 Z1311 26) u28 28),Z6588,(R (R u26 Z1311 26) u28 28),(R (R u26 Z1311 26) u28 28)⟩,⟨Z2478,(R Z7748 u104 104),Z2478,Z2478⟩,Z3764⟩,⟨⟨(R u1 Z426 1),Z5659,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1630 u24 24),(R (R Z6956 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u49 Z2920 49),Z4132⟩,⟨⟨Z704,Z5988,Z704,Z704⟩,⟨Z1978,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1978,Z1978⟩,(R u126 (R u118 Z3223 118) 126),(R Z4444 u106 106)⟩,⟨⟨Z961,Z6280,Z961,Z961⟩,⟨Z2214,(R (R Z7492 u24 24) u88 88),Z2214,Z2214⟩,Z3496,(R Z4768 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4851,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1063,(R (R Z6378 u24 24) u88 88),Z1063,Z1063⟩,⟨(R u100 (R u76 Z2288 76) 100),(R (R Z7534 u24 24) u88 88),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3614⟩,⟨⟨(R u65 Z232 65),(R Z5292 u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u92 (R u76 Z1440 76) 92),Z6700,(R u92 (R u76 Z1440 76) 92),(R u92 (R u76 Z1440 76) 92)⟩,(R u49 Z2545 49),Z3866⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5748,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1787 u36 36),(R (R Z7082 u24 24) u88 88),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u63 Z3025 63),Z4206⟩,⟨⟨(R u15 Z741 15),(R Z6102 u82 82),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2050,(R Z7247 u82 82),Z2050,Z2050⟩,Z3264,Z4532⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4889,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1168,Z6432,Z1168,Z1168⟩,⟨Z2352,(R (R Z7558 u24 24) u88 88),Z2352,Z2352⟩,Z3651⟩,⟨⟨(R u15 Z308 15),(R Z5369 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1496,(R (R Z6796 u24 24) u88 88),Z1496,Z1496⟩,(R u113 Z2635 113),Z3984⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(R Z5839 u106 106),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨(R (R u100 Z1865 100) u104 104),Z7123,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,(R Z3096 u28 28),(R (R Z4288 u86 86) u106 106)⟩,⟨⟨(R u15 Z761 15),(R Z6174 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2139,(R (R Z7309 u24 24) u88 88),Z2139,Z2139⟩,Z3323,(R Z4649 u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5082 u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1286 u90 90),Z6536,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7626,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3733⟩,⟨⟨(R Z377 u24 24),(R Z5413 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z6912 u82 82),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u63 Z2826 63),Z4032⟩,⟨⟨Z671,Z5918,Z671,Z671⟩,⟨(R u102 Z1955 102),Z7169,(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u127 Z3166 127),Z4348⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6220 u82 82),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2155,(R (R Z7403 u24 24) u88 88),Z2155,Z2155⟩,Z3452,(R Z4710 u120 120)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z5175 u106 106) u120 120),(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1361,(R Z6604 u104 104),Z1361,Z1361⟩,⟨Z2503,Z7758,Z2503,Z2503⟩,Z3794⟩,⟨⟨(R u65 Z441 65),(R Z5689 u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z7022,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2946 113),Z4146⟩,⟨⟨Z710,(R Z6004 u104 104),Z710,Z710⟩,⟨Z1984,(R (R (R Z7210 u24 24) u82 82) u88 88),Z1984,Z1984⟩,(R u63 Z3247 63),(R Z4458 u120 120)⟩,⟨⟨Z966,Z6298,Z966,Z966⟩,⟨Z2237,(R (R Z7498 u24 24) u88 88),Z2237,Z2237⟩,Z3527,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4856 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1075 u117 117),(R (R Z6390 u24 24) u88 88),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2302,(R (R Z7541 u24 24) u88 88),Z2302,Z2302⟩,Z3618⟩,⟨⟨Z247,(R Z5296 u106 106),Z247,Z247⟩,⟨Z1464,(R (R Z6717 u24 24) u88 88),Z1464,Z1464⟩,Z2594,Z3881⟩,⟨⟨(R u79 Z551 79),(R Z5819 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u100 Z1797 100),(R (R Z7089 u24 24) u88 88),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u127 Z3050 127),Z4230⟩,⟨⟨(R u79 Z745 79),(R (R Z6116 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2087,(R Z7256 u82 82),Z2087,Z2087⟩,(R u63 Z3272 63),(R Z4542 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4896,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1177 u88 88),Z6446,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u126 Z2377 126),(R (R Z7565 u24 24) u88 88),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3670⟩,⟨⟨(R u79 Z331 79),(R (R Z5394 u86 86) u120 120),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u26 Z1501 26),(R (R Z6803 u24 24) u88 88),(R u26 Z1501 26),(R u26 Z1501 26)⟩,Z2665,Z3992⟩,⟨⟨(R u15 Z622 15),(R (R Z5847 u106 106) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R u100 Z1869 100) u104 104),Z7132,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,(R u92 Z3110 92),(R Z4298 u86 86)⟩,⟨⟨(R u15 Z768 15),(R Z6190 u82 82),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2143,(R (R (R Z7313 u24 24) u88 88) u104 104),Z2143,Z2143⟩,Z3353,(R (R Z4662 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5086 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u26 Z1295 26),Z6556,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7692,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3746⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z5506 u120 120),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6941,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R Z2855 u117 117) u120 120),(R Z4040 u120 120)⟩,⟨⟨Z690,(R Z5962 u82 82),Z690,Z690⟩,⟨(R u102 Z1959 102),(R Z7187 u82 82),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R u126 (R u118 Z3212 118) 126),Z4356⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z6240 u24 24) u88 88),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2191,(R (R Z7408 u24 24) u88 88),Z2191,Z2191⟩,Z3460,(R Z4722 u120 120)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R (R Z5201 u86 86) u106 106),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u92 Z1375 92),Z6628,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2514 49),Z7783,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3829⟩,⟨⟨Z459,Z5727,Z459,Z459⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7043 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2955 113),(R Z4164 u106 106)⟩,⟨⟨Z716,Z6026,Z716,Z716⟩,⟨Z2015,(R Z7216 u82 82),Z2015,Z2015⟩,(R u127 Z3251 127),Z4482⟩,⟨⟨Z973,(R (R Z6350 u24 24) u88 88),Z973,Z973⟩,⟨Z2242,(R (R (R Z7515 u24 24) u88 88) u104 104),Z2242,Z2242⟩,Z3542,(R Z4791 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,Z6406,Z1093,Z1093⟩,⟨Z2318,(R (R (R Z7547 u24 24) u88 88) u104 104),Z2318,Z2318⟩,Z3633⟩,⟨⟨(R Z269 u38 38),Z5308,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1478,Z6742,Z1478,Z1478⟩,(R u49 Z2610 49),Z3902⟩,⟨⟨(R u92 (R u76 Z599 76) 92),Z5824,(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨(R u100 Z1846 100),(R (R Z7094 u24 24) u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u127 Z3061 127),(R Z4244 u120 120)⟩,⟨⟨(R u79 Z749 79),Z6132,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2125,(R Z7278 u82 82),Z2125,Z2125⟩,(R u127 (R u126 Z3293 126) 127),Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5066 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,Z6498,Z1235,Z1235⟩,⟨(R u126 (R u102 Z2388 102) 126),Z7587,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3689⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5400 u86 86) u106 106) u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u26 Z1511 26),Z6842,(R u26 Z1511 26),(R u26 Z1511 26)⟩,(R u100 Z2683 100),Z4004⟩,⟨⟨(R u79 Z647 79),(R Z5857 u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1892 u38 38),Z7147,(R Z1892 u38 38),(R Z1892 u38 38)⟩,(R u92 Z3117 92),Z4318⟩,⟨⟨(R u79 Z788 79),(R Z6200 u82 82),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2147,(R (R Z7319 u24 24) u88 88),Z2147,Z2147⟩,Z3378,Z4680⟩⟩,⟨⟨⟨Z141,(R Z5141 u106 106),Z141,Z141⟩,⟨(R u26 Z1305 26),(R Z6574 u104 104),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2469,Z7718,Z2469,Z2469⟩,Z3760⟩,⟨⟨Z406,(R Z5634 u106 106),Z406,Z406⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z6949 u24 24) u88 88),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R (R Z2883 u24 24) u54 54),(R Z4125 u86 86)⟩,⟨⟨Z694,(R (R Z5974 u24 24) u88 88),Z694,Z694⟩,⟨(R u118 (R u102 Z1969 102) 118),(R Z7198 u82 82),(R u118 (R u102 Z1969 102) 118),(R u118 (R u102 Z1969 102) 118)⟩,(R u126 (R u118 Z3218 118) 126),Z4426⟩,⟨⟨Z922,Z6260,Z922,Z922⟩,⟨Z2203,Z7452,Z2203,Z2203⟩,Z3488,(R Z4761 u106 106)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z5215 u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u92 (R u76 Z1426 76) 92),(R Z6638 u104 104),(R u92 (R u76 Z1426 76) 92),(R u92 (R u76 Z1426 76) 92)⟩,⟨(R u113 Z2531 113),Z7836,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3847⟩,⟨⟨(R u76 Z486 76),(R Z5733 u106 106),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1712,(R Z7049 u82 82),Z1712,Z1712⟩,Z2965,Z4174⟩,⟨⟨Z720,(R (R Z6046 u24 24) u88 88),Z720,Z720⟩,⟨(R Z2024 u104 104),(R Z7221 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u127 Z3255 127),Z4496⟩,⟨⟨(R (R Z995 u24 24) u28 28),(R (R Z6360 u24 24) u88 88),(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨Z2254,(R (R Z7521 u24 24) u88 88),Z2254,Z2254⟩,Z3577,(R (R Z4796 u86 86) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4842 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1025,(R (R Z6370 u24 24) u88 88),Z1025,Z1025⟩,⟨(R u100 Z2285 100),(R (R Z7528 u24 24) u88 88),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3593⟩,⟨⟨(R u65 Z225 65),Z5287,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 (R u76 Z1437 76) 92),Z6672,(R u92 (R u76 Z1437 76) 92),(R u92 (R u76 Z1437 76) 92)⟩,(R (R (R u113 Z2540 113) u114 114) u117 117),Z3861⟩,⟨⟨(R u15 Z525 15),Z5743,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z7062,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,(R (R (R Z3015 u90 90) u106 106) u114 114),(R Z4190 u86 86)⟩,⟨⟨(R u15 Z728 15),Z6080,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2038,(R (R Z7241 u82 82) u104 104),Z2038,Z2038⟩,(R u127 Z3261 127),Z4524⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4885 u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1153 u24 24),Z6416,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2347,(R (R Z7553 u24 24) u88 88),Z2347,Z2347⟩,Z3642⟩,⟨⟨(R u102 Z288 102),(R Z5359 u86 86),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1491,(R (R Z6779 u24 24) u88 88),Z1491,Z1491⟩,(R u113 Z2632 113),Z3978⟩,⟨⟨(R u92 (R u76 Z607 76) 92),Z5833,(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨(R u100 Z1858 100),Z7106,(R u100 Z1858 100),(R u100 Z1858 100)⟩,Z3088,(R Z4270 u86 86)⟩,⟨⟨(R u79 Z755 79),Z6166,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2135,(R Z7291 u82 82),Z2135,Z2135⟩,Z3318,(R Z4638 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5077 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1282 u90 90),Z6518,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7618,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3719⟩,⟨⟨Z353,(R Z5408 u86 86),Z353,Z353⟩,⟨(R u126 Z1530 126),(R Z6884 u82 82),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2806,(R Z4022 u106 106)⟩,⟨⟨(R u79 Z659 79),(R Z5886 u82 82),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1901 102),Z7162,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 (R u126 Z3153 126) 127),Z4338⟩,⟨⟨(R u79 Z793 79),(R Z6212 u82 82),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2152,Z7387,Z2152,Z2152⟩,Z3397,(R Z4698 u120 120)⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z5172 u106 106),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1341,Z6598,Z1341,Z1341⟩,⟨Z2479,(R Z7753 u104 104),Z2479,Z2479⟩,Z3765⟩,⟨⟨(R u65 Z434 65),(R Z5680 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z6958 u24 24) u88 88),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u49 Z2932 49),Z4140⟩,⟨⟨Z707,Z5992,Z707,Z707⟩,⟨Z1980,(R (R (R Z7207 u24 24) u82 82) u88 88),Z1980,Z1980⟩,(R u126 Z3226 126),Z4446⟩,⟨⟨Z963,Z6292,Z963,Z963⟩,⟨Z2215,(R (R (R Z7494 u24 24) u88 88) u104 104),Z2215,Z2215⟩,Z3498,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4852 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1071 u86 86) u117 117),(R (R Z6380 u24 24) u88 88),(R (R Z1071 u86 86) u117 117),(R (R Z1071 u86 86) u117 117)⟩,⟨Z2295,(R (R Z7536 u24 24) u88 88),Z2295,Z2295⟩,Z3615⟩,⟨⟨(R u65 Z237 65),(R Z5293 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 (R Z1442 u90 90) 92),Z6706,(R u92 (R Z1442 u90 90) 92),(R u92 (R Z1442 u90 90) 92)⟩,(R u49 Z2549 49),Z3868⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5750 u120 120),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1788 u36 36),(R (R Z7084 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u63 Z3037 63),Z4210⟩,⟨⟨(R u79 Z742 79),(R Z6104 u82 82),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z7251 u82 82),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u63 Z3269 63),Z4536⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4890,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1171,Z6434,Z1171,Z1171⟩,⟨Z2355,(R (R Z7560 u24 24) u88 88),Z2355,Z2355⟩,Z3661⟩,⟨⟨(R u15 Z309 15),(R (R Z5390 u86 86) u106 106),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1497,(R (R (R Z6799 u24 24) u88 88) u104 104),Z1497,Z1497⟩,(R u113 Z2636 113),(R Z3986 u86 86)⟩,⟨⟨(R u76 Z613 76),(R Z5843 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R (R u100 Z1866 100) u104 104),Z7127,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,Z3099,(R Z4292 u86 86)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2140,(R (R Z7310 u24 24) u88 88),Z2140,Z2140⟩,Z3324,(R Z4652 u106 106)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5083 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,(R Z6544 u104 104),Z1287,Z1287⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7631,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3735⟩,⟨⟨(R Z378 u24 24),(R (R Z5415 u86 86) u120 120),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6913 u82 82),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2849 127),Z4034⟩,⟨⟨Z680,Z5922,Z680,Z680⟩,⟨(R u118 (R u102 Z1956 102) 118),Z7171,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,(R u126 (R u118 Z3208 118) 126),Z4350⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6230 u82 82),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2156,(R (R (R Z7404 u24 24) u88 88) u104 104),Z2156,Z2156⟩,Z3455,(R Z4712 u120 120)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z5176 u106 106),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R Z1364 u28 28),Z6608,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2504 u104 104),Z7759,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3823⟩,⟨⟨(R u65 Z449 65),Z5703,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2947 113),Z4148⟩,⟨⟨Z713,Z6008,Z713,Z713⟩,⟨Z2001,(R (R (R Z7211 u24 24) u82 82) u88 88),Z2001,Z2001⟩,(R u127 Z3248 127),(R Z4460 u120 120)⟩,⟨⟨Z967,Z6312,Z967,Z967⟩,⟨Z2238,(R (R Z7500 u24 24) u88 88),Z2238,Z2238⟩,Z3531,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4857,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1081,(R (R Z6392 u24 24) u88 88),Z1081,Z1081⟩,⟨Z2303,(R (R Z7543 u24 24) u88 88),Z2303,Z2303⟩,Z3619⟩,⟨⟨Z250,Z5299,Z250,Z250⟩,⟨Z1465,(R Z6731 u82 82),Z1465,Z1465⟩,(R u49 Z2596 49),Z3884⟩,⟨⟨(R u79 Z555 79),(R (R Z5820 u106 106) u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u100 Z1798 100),(R (R Z7090 u24 24) u88 88),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u127 Z3051 127),Z4238⟩,⟨⟨(R u79 Z746 79),Z6118,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2096,(R Z7261 u82 82),Z2096,Z2096⟩,(R u63 Z3273 63),(R Z4544 u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4899,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1179 u88 88),Z6448,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z7578,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3680⟩,⟨⟨(R u79 Z334 79),(R (R Z5397 u86 86) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1502,(R (R Z6805 u24 24) u88 88),Z1502,Z1502⟩,(R Z2670 u36 36),Z3998⟩,⟨⟨(R u15 Z634 15),(R Z5848 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R u100 Z1870 100) u104 104),Z7133,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,(R u92 Z3112 92),(R Z4300 u86 86)⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z6192 u82 82),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2144,(R (R Z7315 u24 24) u88 88),Z2144,Z2144⟩,Z3359,(R (R Z4664 u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5120 u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u26 Z1296 26),Z6566,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2454,Z7696,Z2454,Z2454⟩,Z3756⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z5601 u106 106),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6942,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2876,Z4042⟩,⟨⟨Z691,(R Z5964 u82 82),Z691,Z691⟩,⟨(R u118 (R u102 Z1960 102) 118),(R (R (R Z7188 u24 24) u82 82) u88 88),(R u118 (R u102 Z1960 102) 118),(R u118 (R u102 Z1960 102) 118)⟩,(R u126 (R u118 Z3214 118) 126),(R Z4358 u120 120)⟩,⟨⟨(R u26 Z875 26),Z6244,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z2192,(R (R Z7410 u24 24) u88 88),Z2192,Z2192⟩,Z3463,(R Z4724 u120 120)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5204 u86 86),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u92 Z1376 92),(R Z6630 u104 104),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u49 Z2515 49),Z7804,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3830⟩,⟨⟨(R u26 Z469 26),Z5728,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7046 u82 82) u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2956 113),Z4168⟩,⟨⟨Z717,(R Z6034 u82 82),Z717,Z717⟩,⟨Z2016,(R Z7217 u82 82),Z2016,Z2016⟩,(R u127 Z3252 127),Z4484⟩,⟨⟨Z974,(R (R Z6352 u24 24) u88 88),Z974,Z974⟩,⟨Z2243,(R (R Z7517 u24 24) u88 88),Z2243,Z2243⟩,Z3566,(R (R Z4792 u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1100 u24 24) u54 54),Z6408,(R (R Z1100 u24 24) u54 54),(R (R Z1100 u24 24) u54 54)⟩,⟨Z2342,(R (R (R Z7548 u24 24) u88 88) u104 104),Z2342,Z2342⟩,Z3635⟩,⟨⟨(R Z270 u38 38),(R Z5310 u120 120),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1479,Z6747,Z1479,Z1479⟩,(R u113 Z2621 113),Z3926⟩,⟨⟨(R u92 (R u76 Z601 76) 92),Z5826,(R u92 (R u76 Z601 76) 92),(R u92 (R u76 Z601 76) 92)⟩,⟨(R u100 Z1847 100),Z7096,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u127 Z3062 127),Z4246⟩,⟨⟨(R u79 Z750 79),Z6136,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z2130 u106 106),(R Z7279 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 (R u126 Z3294 126) 127),Z4630⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5071,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u26 Z1236 26),(R Z6508 u104 104),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R u102 Z2389 102),Z7596,(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3697⟩,⟨⟨(R u79 Z343 79),(R (R Z5401 u86 86) u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u26 Z1512 26),Z6847,(R u26 Z1512 26),(R u26 Z1512 26)⟩,(R u100 Z2693 100),Z4006⟩,⟨⟨(R u79 Z648 79),(R Z5863 u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1893 u38 38),(R Z7152 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z3118,Z4320⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z6202 u82 82),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2148,Z7331,Z2148,Z2148⟩,Z3380,(R Z4682 u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z5165 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u26 Z1306 26),(R Z6576 u104 104),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2475,Z7723,Z2475,Z2475⟩,Z3761⟩,⟨⟨(R u1 Z415 1),Z5639,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1606,(R (R (R Z6952 u24 24) u88 88) u104 104),Z1606,Z1606⟩,(R Z2884 u24 24),(R Z4126 u86 86)⟩,⟨⟨Z695,(R (R Z5976 u24 24) u88 88),Z695,Z695⟩,⟨(R u118 (R u102 Z1970 102) 118),(R (R (R Z7202 u24 24) u82 82) u88 88),(R u118 (R u102 Z1970 102) 118),(R u118 (R u102 Z1970 102) 118)⟩,(R u126 (R u118 Z3220 118) 126),Z4438⟩,⟨⟨Z934,(R Z6268 u104 104),Z934,Z934⟩,⟨Z2204,Z7475,Z2204,Z2204⟩,Z3489,Z4763⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5261 u106 106),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u92 Z1427 92),(R Z6640 u104 104),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2532 113),Z7839,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3848⟩,⟨⟨(R u76 Z496 76),(R Z5734 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z7050 u82 82),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,Z2979,Z4176⟩,⟨⟨Z721,(R (R Z6048 u24 24) u88 88),Z721,Z721⟩,⟨(R Z2025 u104 104),(R Z7222 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u127 Z3257 127),Z4498⟩,⟨⟨(R u92 Z1004 92),(R (R Z6362 u24 24) u88 88),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R (R Z7524 u24 24) u88 88) u104 104),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,Z3578,(R Z4797 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4845,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1026,(R (R Z6372 u24 24) u88 88),Z1026,Z1026⟩,⟨(R u100 (R u76 Z2286 76) 100),(R (R Z7530 u24 24) u88 88),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3596⟩,⟨⟨(R u65 Z226 65),Z5288,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1438 92),Z6676,(R u92 Z1438 92),(R u92 Z1438 92)⟩,(R u49 Z2543 49),Z3863⟩,⟨⟨(R u15 Z531 15),Z5745,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1765,Z7067,Z1765,Z1765⟩,Z3018,Z4194⟩,⟨⟨(R u15 Z731 15),Z6084,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2039,(R Z7243 u82 82),Z2039,Z2039⟩,(R u127 Z3262 127),(R Z4528 u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4886 u106 106) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1154 u24 24),Z6420,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2348,(R (R Z7556 u24 24) u88 88),Z2348,Z2348⟩,Z3644⟩,⟨⟨(R Z294 u86 86),(R (R Z5366 u86 86) u106 106),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1494,(R (R Z6793 u24 24) u88 88),Z1494,Z1494⟩,(R u113 Z2633 113),Z3980⟩,⟨⟨(R u92 (R u76 Z608 76) 92),(R Z5835 u120 120),(R u92 (R u76 Z608 76) 92),(R u92 (R u76 Z608 76) 92)⟩,⟨(R u100 Z1859 100),(R Z7121 u104 104),(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3092,(R Z4282 u86 86)⟩,⟨⟨(R u79 Z757 79),Z6168,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2137,(R (R Z7293 u24 24) u88 88),Z2137,Z2137⟩,Z3319,(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5080 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1283 u90 90),Z6522,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7619,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3722⟩,⟨⟨Z366,(R (R Z5409 u86 86) u120 120),Z366,Z366⟩,⟨(R u126 Z1536 126),(R (R Z6887 u24 24) u88 88),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u63 Z2814 63),(R Z4024 u106 106)⟩,⟨⟨(R u79 Z660 79),Z5890,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1906 102),Z7163,(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 (R u126 Z3154 126) 127),Z4340⟩,⟨⟨(R u79 Z794 79),(R Z6216 u82 82),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2153,(R (R Z7400 u24 24) u88 88),Z2153,Z2153⟩,Z3399,(R Z4700 u120 120)⟩⟩,⟨⟨⟨(R u76 Z175 76),(R Z5173 u106 106),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1355,Z6600,Z1355,Z1355⟩,⟨(R Z2501 u104 104),Z7754,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3773⟩,⟨⟨(R u65 Z437 65),Z5683,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1656 u88 88),Z6987,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2940 113),Z4142⟩,⟨⟨Z708,Z5996,Z708,Z708⟩,⟨Z1981,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z1981,Z1981⟩,(R u63 Z3232 63),Z4454⟩,⟨⟨Z964,(R (R Z6294 u24 24) u88 88),Z964,Z964⟩,⟨Z2218,(R (R Z7496 u24 24) u88 88),Z2218,Z2218⟩,Z3500,(R Z4777 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4854,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1072 u86 86) u117 117),(R (R Z6382 u24 24) u88 88),(R (R Z1072 u86 86) u117 117),(R (R Z1072 u86 86) u117 117)⟩,⟨Z2300,(R (R Z7538 u24 24) u88 88),Z2300,Z2300⟩,Z3616⟩,⟨⟨(R u65 Z239 65),(R Z5294 u106 106),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1447,Z6713,Z1447,Z1447⟩,(R u49 Z2550 49),Z3875⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5817 u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1789 u36 36),(R (R Z7085 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u127 Z3045 127),Z4212⟩,⟨⟨(R u79 Z743 79),Z6108,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2083,(R Z7252 u82 82),Z2083,Z2083⟩,(R u63 Z3270 63),Z4538⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4892,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1174,Z6436,Z1174,Z1174⟩,⟨Z2361,(R (R Z7561 u24 24) u88 88),Z2361,Z2361⟩,Z3663⟩,⟨⟨(R u15 Z320 15),(R Z5392 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1499,(R (R Z6801 u24 24) u88 88),Z1499,Z1499⟩,Z2647,(R Z3988 u86 86)⟩,⟨⟨Z618,(R (R Z5844 u106 106) u120 120),Z618,Z618⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z7130 u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R u92 Z3101 92),(R Z4294 u86 86)⟩,⟨⟨(R u15 Z766 15),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2141,(R (R Z7311 u24 24) u88 88),Z2141,Z2141⟩,Z3351,(R Z4656 u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5084 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u26 Z1293 26),Z6548,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7688,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3742⟩,⟨⟨(R Z400 u88 88),(R Z5489 u106 106),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z6918 u24 24) u88 88),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2850 127),Z4036⟩,⟨⟨Z688,Z5956,Z688,Z688⟩,⟨(R u102 Z1957 102),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3209 126),Z4352⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z6232 u82 82),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2157,(R (R Z7406 u24 24) u88 88),Z2157,Z2157⟩,Z3456,Z4714⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5183,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u92 Z1369 92),Z6612,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R Z2505 u104 104),Z7762,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3826⟩,⟨⟨(R u65 Z452 65),(R Z5705 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z7040 u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2952 113),Z4158⟩,⟨⟨Z714,Z6012,Z714,Z714⟩,⟨Z2002,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2002,Z2002⟩,(R u127 Z3249 127),Z4462⟩,⟨⟨Z969,Z6314,Z969,Z969⟩,⟨Z2240,(R (R Z7512 u24 24) u88 88),Z2240,Z2240⟩,Z3536,(R Z4781 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4876 u106 106),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R (R Z6398 u24 24) u88 88),Z1082,Z1082⟩,⟨Z2304,(R (R Z7545 u24 24) u88 88),Z2304,Z2304⟩,Z3620⟩,⟨⟨Z259,Z5301,Z259,Z259⟩,⟨Z1470,(R (R Z6734 u24 24) u88 88),Z1470,Z1470⟩,(R u49 Z2597 49),Z3885⟩,⟨⟨(R u79 Z557 79),(R Z5821 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u100 Z1799 100),(R (R Z7091 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u127 Z3056 127),Z4240⟩,⟨⟨(R u79 Z747 79),Z6120,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2107,(R Z7267 u82 82),Z2107,Z2107⟩,(R u63 Z3274 63),Z4548⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4901 u120 120),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1180 u88 88),Z6494,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u102 Z2383 102),(R Z7581 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3684⟩,⟨⟨(R u79 Z335 79),(R (R Z5398 u86 86) u106 106),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u26 Z1505 26),Z6813,(R u26 Z1505 26),(R u26 Z1505 26)⟩,(R Z2671 u36 36),Z4000⟩,⟨⟨(R u79 Z645 79),Z5853,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1871,Z7136,Z1871,Z1871⟩,(R u92 Z3113 92),(R (R Z4302 u86 86) u120 120)⟩,⟨⟨(R u79 Z786 79),(R Z6194 u82 82),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2145,(R (R Z7316 u24 24) u88 88),Z2145,Z2145⟩,Z3372,(R Z4668 u106 106)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5127,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u26 Z1297 26),Z6568,(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2465,(R Z7713 u104 104),Z2465,Z2465⟩,Z3758⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5604,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z6946 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R (R Z2881 u24 24) u54 54),Z4044⟩,⟨⟨Z692,Z5968,Z692,Z692⟩,⟨(R u118 (R u102 Z1967 102) 118),(R (R Z7195 u82 82) u104 104),(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,(R u126 Z3215 126),(R Z4360 u120 120)⟩,⟨⟨Z887,Z6252,Z887,Z887⟩,⟨Z2197,Z7439,Z2197,Z2197⟩,Z3465,(R Z4752 u86 86)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R (R Z5205 u86 86) u120 120),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1393,(R Z6632 u104 104),Z1393,Z1393⟩,⟨(R u49 Z2518 49),(R Z7818 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3831⟩,⟨⟨(R u26 Z478 26),(R Z5729 u120 120),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7047 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2958 113),Z4170⟩,⟨⟨Z718,(R Z6036 u82 82),Z718,Z718⟩,⟨Z2019,(R Z7218 u82 82),Z2019,Z2019⟩,(R u127 Z3253 127),(R Z4488 u106 106)⟩,⟨⟨Z980,(R (R Z6358 u24 24) u88 88),Z980,Z980⟩,⟨Z2245,(R (R Z7518 u24 24) u88 88),Z2245,Z2245⟩,Z3572,(R Z4794 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4881,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1129,Z6410,Z1129,Z1129⟩,⟨Z2343,(R (R (R Z7549 u24 24) u88 88) u104 104),Z2343,Z2343⟩,Z3637⟩,⟨⟨(R Z272 u38 38),(R (R Z5345 u86 86) u106 106),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1480,(R (R (R Z6750 u24 24) u82 82) u88 88),Z1480,Z1480⟩,(R u113 Z2622 113),Z3930⟩,⟨⟨(R u92 (R u76 Z603 76) 92),Z5828,(R u92 (R u76 Z603 76) 92),(R u92 (R u76 Z603 76) 92)⟩,⟨(R u100 Z1848 100),(R Z7100 u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u127 Z3063 127),(R Z4254 u86 86)⟩,⟨⟨(R u79 Z751 79),Z6140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z2131 u106 106),(R Z7282 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3296 127),Z4632⟩⟩,⟨⟨⟨Z88,(R Z5073 u86 86),Z88,Z88⟩,⟨(R u26 Z1238 26),Z6512,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨(R u126 Z2390 126),Z7601,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3703⟩,⟨⟨(R u79 Z344 79),(R Z5403 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1514,(R Z6863 u104 104),Z1514,Z1514⟩,(R (R Z2695 u114 114) u120 120),Z4008⟩,⟨⟨(R u79 Z656 79),Z5864,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1894 u38 38),(R Z7157 u104 104),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z3136 63),Z4322⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z6204 u82 82),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2149,Z7356,Z2149,Z2149⟩,Z3392,(R Z4684 u120 120)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5167,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u26 Z1307 26),Z6580,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2476,Z7740,Z2476,Z2476⟩,Z3762⟩,⟨⟨(R u1 Z421 1),(R Z5656 u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R Z1627 u24 24) u28 28),(R (R Z6954 u24 24) u88 88),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R (R Z2885 u24 24) u54 54),(R Z4127 u86 86)⟩,⟨⟨Z702,Z5978,Z702,Z702⟩,⟨(R (R u102 Z1972 102) u104 104),(R (R (R Z7204 u24 24) u82 82) u88 88),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,(R u126 (R u118 Z3221 118) 126),Z4440⟩,⟨⟨Z941,Z6272,Z941,Z941⟩,⟨Z2210,(R (R Z7490 u24 24) u88 88),Z2210,Z2210⟩,Z3493,Z4764⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5263,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u92 (R u76 Z1428 76) 92),(R Z6652 u104 104),(R u92 (R u76 Z1428 76) 92),(R u92 (R u76 Z1428 76) 92)⟩,⟨(R u113 Z2533 113),Z7845,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3854⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z5736 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z7052 u82 82),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u26 Z2981 26),(R Z4178 u120 120)⟩,⟨⟨Z722,Z6064,Z722,Z722⟩,⟨(R Z2027 u104 104),(R Z7224 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u127 Z3258 127),Z4500⟩,⟨⟨(R u92 Z1005 92),(R (R Z6364 u24 24) u88 88),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨(R u100 Z2276 100),(R (R Z7525 u24 24) u88 88),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3579,Z4811⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4847,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1027,(R (R (R Z6374 u24 24) u88 88) u104 104),Z1027,Z1027⟩,⟨(R u76 Z2287 76),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3613⟩,⟨⟨(R u65 Z227 65),(R Z5289 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 (R u76 Z1439 76) 92),Z6688,(R u92 (R u76 Z1439 76) 92),(R u92 (R u76 Z1439 76) 92)⟩,(R u49 Z2544 49),Z3864⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5747 u120 120),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1783,(R (R Z7068 u24 24) u88 88),Z1783,Z1783⟩,(R u63 Z3024 63),Z4202⟩,⟨⟨(R u15 Z732 15),Z6088,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2040,(R Z7244 u82 82),Z2040,Z2040⟩,(R u127 Z3263 127),Z4530⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4887 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,Z6426,Z1167,Z1167⟩,⟨Z2349,(R (R Z7557 u24 24) u88 88),Z2349,Z2349⟩,Z3645⟩,⟨⟨Z300,(R Z5368 u86 86),Z300,Z300⟩,⟨Z1495,(R (R Z6795 u24 24) u88 88),Z1495,Z1495⟩,(R u113 Z2634 113),Z3982⟩,⟨⟨(R u92 (R u76 Z610 76) 92),(R Z5838 u106 106),(R u92 (R u76 Z610 76) 92),(R u92 (R u76 Z610 76) 92)⟩,⟨(R u100 Z1860 100),Z7122,(R u100 Z1860 100),(R u100 Z1860 100)⟩,(R Z3094 u28 28),(R Z4284 u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z6172 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2138,(R (R Z7307 u24 24) u88 88),Z2138,Z2138⟩,Z3320,Z4644⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5081 u86 86) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1285 u90 90),Z6532,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7623,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3729⟩,⟨⟨(R Z374 u24 24),(R (R Z5412 u86 86) u120 120),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u126 Z1542 126),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u63 Z2815 63),Z4028⟩,⟨⟨Z669,(R (R Z5898 u24 24) u88 88),Z669,Z669⟩,⟨(R Z1923 u117 117),Z7166,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u127 Z3163 127),(R Z4344 u106 106)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z6218 u82 82),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2154,(R (R Z7402 u24 24) u88 88),Z2154,Z2154⟩,Z3420,Z4704⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R Z5174 u106 106),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1356,(R Z6602 u104 104),Z1356,Z1356⟩,⟨(R Z2502 u104 104),Z7755,(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3793⟩,⟨⟨(R u65 Z440 65),(R Z5688 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1659,Z6988,Z1659,Z1659⟩,(R u113 Z2943 113),Z4144⟩,⟨⟨Z709,Z6000,Z709,Z709⟩,⟨Z1983,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1983,Z1983⟩,(R u63 Z3234 63),Z4456⟩,⟨⟨Z965,(R (R Z6296 u24 24) u88 88),Z965,Z965⟩,⟨Z2236,(R (R Z7497 u24 24) u88 88),Z2236,Z2236⟩,Z3512,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4855,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1074 u86 86) u117 117),(R (R Z6388 u24 24) u88 88),(R (R Z1074 u86 86) u117 117),(R (R Z1074 u86 86) u117 117)⟩,⟨Z2301,(R (R (R Z7539 u24 24) u88 88) u104 104),Z2301,Z2301⟩,Z3617⟩,⟨⟨Z244,(R (R Z5295 u106 106) u120 120),Z244,Z244⟩,⟨Z1452,(R Z6714 u82 82),Z1452,Z1452⟩,(R u49 Z2551 49),Z3880⟩,⟨⟨(R u79 Z550 79),(R Z5818 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u100 Z1796 100),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R u127 Z3049 127),(R Z4228 u106 106)⟩,⟨⟨(R u79 Z744 79),(R (R Z6114 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2084,(R Z7253 u82 82),Z2084,Z2084⟩,(R u63 Z3271 63),Z4540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4894,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1176 u88 88),Z6438,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R Z2373 u38 38) u62 62),(R (R Z7563 u24 24) u88 88),(R (R Z2373 u38 38) u62 62),(R (R Z2373 u38 38) u62 62)⟩,Z3665⟩,⟨⟨(R u79 Z328 79),(R Z5393 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1500,(R (R Z6802 u24 24) u88 88),Z1500,Z1500⟩,Z2652,Z3990⟩,⟨⟨(R u15 Z621 15),(R Z5845 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u100 Z1868 100),Z7131,(R u100 Z1868 100),(R u100 Z1868 100)⟩,(R u92 Z3106 92),(R Z4296 u86 86)⟩,⟨⟨(R u15 Z767 15),(R Z6184 u82 82),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2142,(R (R Z7312 u24 24) u88 88),Z2142,Z2142⟩,Z3352,(R Z4660 u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5085 u86 86) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u26 Z1294 26),Z6552,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7691,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3745⟩,⟨⟨(R Z401 u104 104),Z5504,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z6932 u24 24) u88 88),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2852 127),(R Z4038 u120 120)⟩,⟨⟨Z689,Z5958,Z689,Z689⟩,⟨(R u118 (R u102 Z1958 102) 118),(R Z7175 u82 82),(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,(R u126 (R u118 Z3211 118) 126),Z4354⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z6238 u24 24) u88 88),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2159,(R (R Z7407 u24 24) u88 88),Z2159,Z2159⟩,Z3458,Z4716⟩⟩,⟨⟨⟨(R u100 Z183 100),(R Z5187 u120 120),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u92 Z1371 92),Z6616,(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u49 Z2509 49),Z7765,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3828⟩,⟨⟨Z455,(R Z5725 u106 106),Z455,Z455⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7042 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2953 113),Z4160⟩,⟨⟨Z715,Z6016,Z715,Z715⟩,⟨Z2003,(R (R (R Z7214 u24 24) u82 82) u88 88),Z2003,Z2003⟩,(R u127 Z3250 127),Z4470⟩,⟨⟨Z970,(R Z6322 u104 104),Z970,Z970⟩,⟨Z2241,(R (R Z7514 u24 24) u88 88),Z2241,Z2241⟩,Z3538,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1084,(R (R Z6400 u24 24) u88 88),Z1084,Z1084⟩,⟨Z2317,(R (R (R Z7546 u24 24) u88 88) u104 104),Z2317,Z2317⟩,Z3632⟩,⟨⟨Z261,(R Z5307 u120 120),Z261,Z261⟩,⟨Z1471,Z6738,Z1471,Z1471⟩,(R u49 Z2598 49),Z3886⟩,⟨⟨(R u92 (R u76 Z594 76) 92),Z5823,(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1817,(R (R Z7092 u24 24) u88 88),Z1817,Z1817⟩,(R u127 Z3057 127),(R Z4242 u120 120)⟩,⟨⟨(R u79 Z748 79),Z6126,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2108,(R (R Z7277 u82 82) u104 104),Z2108,Z2108⟩,(R u127 (R u126 Z3291 126) 127),(R Z4624 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5057 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1181,Z6496,Z1181,Z1181⟩,⟨(R u126 Z2384 126),Z7583,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3686⟩,⟨⟨(R u79 Z340 79),(R (R Z5399 u86 86) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u26 Z1506 26),Z6834,(R u26 Z1506 26),(R u26 Z1506 26)⟩,(R u100 Z2681 100),Z4002⟩,⟨⟨(R u79 Z646 79),Z5855,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1886,Z7141,Z1886,Z1886⟩,(R u92 Z3115 92),(R (R Z4304 u86 86) u120 120)⟩,⟨⟨(R u79 Z787 79),(R Z6196 u82 82),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2146,(R (R Z7317 u24 24) u88 88),Z2146,Z2146⟩,Z3375,Z4676⟩⟩,⟨⟨⟨Z139,(R Z5131 u106 106),Z139,Z139⟩,⟨(R u26 Z1298 26),Z6572,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2468,(R Z7717 u104 104),Z2468,Z2468⟩,Z3759⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z5632 u106 106),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z6948 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R (R Z2882 u24 24) u54 54),Z4124⟩,⟨⟨Z693,Z5970,Z693,Z693⟩,⟨(R u102 Z1968 102),(R Z7197 u82 82),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u126 (R u118 Z3217 118) 126),Z4364⟩,⟨⟨Z917,Z6256,Z917,Z917⟩,⟨Z2198,Z7440,Z2198,Z2198⟩,Z3467,Z4760⟩⟩,⟨⟨⟨Z194,(R Z5206 u86 86),Z194,Z194⟩,⟨(R u92 Z1425 92),(R Z6636 u104 104),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨(R u49 Z2524 49),Z7833,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3832⟩,⟨⟨(R Z481 u12 12),(R Z5732 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7048 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2961,Z4172⟩,⟨⟨Z719,Z6042,Z719,Z719⟩,⟨Z2022,(R (R Z7220 u82 82) u104 104),Z2022,Z2022⟩,(R u127 Z3254 127),Z4492⟩,⟨⟨Z986,(R (R Z6359 u24 24) u88 88),Z986,Z986⟩,⟨Z2248,(R (R Z7519 u24 24) u88 88),Z2248,Z2248⟩,Z3575,(R Z4795 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4883 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1141,Z6412,Z1141,Z1141⟩,⟨Z2344,(R (R (R Z7551 u24 24) u88 88) u104 104),Z2344,Z2344⟩,Z3639⟩,⟨⟨(R u102 Z282 102),(R (R Z5356 u86 86) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1481,(R Z6759 u82 82),Z1481,Z1481⟩,(R u113 Z2623 113),(R Z3946 u106 106)⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(R Z5829 u120 120),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨(R u100 Z1852 100),Z7102,(R u100 Z1852 100),(R u100 Z1852 100)⟩,Z3071,(R Z4262 u86 86)⟩,⟨⟨(R u79 Z753 79),(R Z6142 u104 104),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2133 u106 106),(R Z7283 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3300 127),Z4634⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5075 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1274,Z6514,Z1274,Z1274⟩,⟨(R u126 (R u102 Z2394 102) 126),Z7607,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3710⟩,⟨⟨(R u79 Z346 79),(R Z5404 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u26 Z1517 26),Z6870,(R u26 Z1517 26),(R u26 Z1517 26)⟩,(R u49 Z2717 49),Z4018⟩,⟨⟨(R u79 Z657 79),(R Z5866 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1896 u38 38),Z7158,(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u63 Z3140 63),Z4326⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z6208 u82 82) u104 104),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2150,Z7361,Z2150,Z2150⟩,Z3393,Z4688⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5168,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u26 Z1308 26),Z6584,(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2477,Z7747,Z2477,Z2477⟩,Z3763⟩,⟨⟨(R u1 Z424 1),Z5658,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R Z6955 u24 24) u88 88),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,Z2912,Z4130⟩,⟨⟨Z703,Z5986,Z703,Z703⟩,⟨Z1977,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1977,Z1977⟩,(R u126 Z3222 126),(R Z4442 u106 106)⟩,⟨⟨Z943,Z6276,Z943,Z943⟩,⟨Z2212,(R (R Z7491 u24 24) u88 88),Z2212,Z2212⟩,Z3495,(R Z4765 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5264,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1429 92),Z6656,(R u92 Z1429 92),(R u92 Z1429 92)⟩,(R u113 Z2537 113),Z3858⟩,⟨⟨Z512,Z5738,Z512,Z512⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7054 u24 24) u88 88),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2986 u62 62),(R Z4180 u120 120)⟩,⟨⟨Z723,Z6072,Z723,Z723⟩,⟨(R Z2028 u104 104),(R Z7226 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3259 127),(R Z4502 u120 120)⟩,⟨⟨(R u92 Z1016 92),(R (R Z6366 u24 24) u88 88),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z7526 u24 24) u88 88),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3589,Z4834⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18947 ok18947)
