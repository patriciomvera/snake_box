import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s31592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408241) (lf 8560199078488010473528) (lf 57349)) (node (lf 1908873) (lf 1116976278524887064) (lf 1908873) (lf 1908873)) (node (lf 1695823) (lf 1008926176720978010) (lf 1695823) (lf 1695823)) (node (lf 1657386792662171752) (lf 7748371176069194350600) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7379382255801213173892) (lf 1008913529116033048) (lf 9003074072938827055186) (lf 7379382255801213173892)) (node (lf 29140480991253) (lf 95661001654300) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 860277698713649172) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121032761) (lf 8560090972305744085012) (lf 8121032761) (lf 8121032761))) (node (node (lf 83417800140907063963435012) (lf 1080966176089964602) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001394393267) (lf 1080987063388209180) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 860288695306485802) (lf 1843423) (lf 1843423)) (node (lf 2056431) (lf 8707664933691781955620) (lf 2056431) (lf 2056431))) (node (node (lf 1564833) (lf 7084333429808762830864) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1117024657037197364) (lf 680003) (lf 680003)) (node (lf 13282196226605860044900) (lf 1062972120760156228) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3457327) (lf 7231952432688632627242) (lf 3457327) (lf 3457327)))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 8560172059089269456956) (lf 7158066364012550996100)) (node (lf 499755) (lf 109961363750936) (lf 499755) (lf 499755)) (node (lf 16175079625) (lf 1135024762163740748) (lf 16175079625) (lf 16175079625)) (node (lf 2105585) (lf 8707691939896383438856) (lf 2105585) (lf 2105585))) (node (node (lf 630801) (lf 5100560412) (lf 630801) (lf 630801)) (node (lf 31339772796967) (lf 864791188308672540) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398212635) (lf 1004418175557320724) (lf 51133398212635) (lf 51133398212635)) (node (lf 8255135803) (lf 8560136008302017871892) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 13423370316) (lf 12282159239) (lf 12282159239)) (node (lf 35738222026781) (lf 9298023799943902789678) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990887) (lf 1099000916034355242) (lf 1990887) (lf 1990887)) (node (lf 8657838145) (lf 9002857874867945439268) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346521) (lf 8264961079325340647440) (lf 4362346521) (lf 4362346521)) (node (lf 12027736550504384708614) (lf 9150593966940080570422) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16712016073) (lf 1098987168514957382) (lf 16712016073) (lf 16712016073)) (node (lf 3440961) (lf 8117396152626348228658) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221666949) (lf 878307490117713936) (lf 9003002003250161090620) (lf 13221666949)) (node (lf 131403384971431) (lf 837753098675372056) (lf 131403384971431) (lf 131403384971431)) (node (lf 1089990970752647314) (lf 9150666042126304673878) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389599349) (lf 8707908112678497615880) (lf 8389599349) (lf 8389599349))) (node (node (lf 1140973577) (lf 136352529055772) (lf 1140973577) (lf 1140973577)) (node (lf 9076653869361651826838) (lf 1008911876090232860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 882810541331480612) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245789) (lf 8707809040083765051412) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 101715631349909) (lf 981902379597906006) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723570810909) (lf 1080966172666970164) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564549) (lf 1004423675531460664) (lf 7852564549) (lf 7852564549)) (node (lf 3318163) (lf 9002956954059747770404) (lf 3318163) (lf 3318163))) (node (node (lf 1351843) (lf 1080973871396290576) (lf 1351843) (lf 1351843)) (node (lf 13490512009) (lf 963880284305670208) (lf 13490512009) (lf 13490512009)) (node (lf 9224444023324234301610) (lf 1062964968028889170) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3195211) (lf 7453376416366379712562) (lf 3195211) (lf 3195211)))) (node (node (node (lf 13356032135) (lf 107212584484888) (lf 8707854102468317904964) (lf 13356032135)) (node (lf 63225878437907) (lf 927825091357147160) (lf 63225878437907) (lf 63225878437907)) (node (lf 565269) (lf 882780300131205128) (lf 565269) (lf 565269)) (node (lf 7986896951) (lf 6936723450620822208532) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013707411) (lf 138549404860468) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184567) (lf 131948912148508) (lf 136902151184567) (lf 136902151184567)) (node (lf 68725987057693) (lf 860288695038050342) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445872513900345131196) (lf 6936741473815424745508) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14698373275) (lf 7895891089861657165840) (lf 14698373275) (lf 14698373275)) (node (lf 1564847) (lf 131954818023476) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 891820491177246788) (lf 7047274535) (lf 7047274535)) (node (lf 3408159) (lf 7231970444888118886438) (lf 3408159) (lf 3408159))) (node (node (lf 15503646887) (lf 8855446040869469945872) (lf 15503646887) (lf 15503646887)) (node (lf 129206509461643) (lf 8855446067257749012544) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554371817700) (lf 1099008064269221996) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408225) (lf 9003074055346641010738) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3539313) (lf 8707809059874974351416) (lf 1204357)) (node (lf 7181033515) (lf 6862972505321892069400) (lf 7181033515) (lf 7181033515)) (node (lf 16040714443) (lf 1117024662405972080) (lf 16040714443) (lf 16040714443)) (node (lf 132507192107241) (lf 6936723444023752441864) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5033385995) (lf 1116999920173121560) (lf 5033385995) (lf 5033385995)) (node (lf 33538930286613) (lf 1008901980485435420) (lf 33538930286613) (lf 33538930286613)) (node (lf 712729) (lf 765693306889125908) (lf 712729) (lf 712729)) (node (lf 141303956283625) (lf 7231952420594004721684) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 83572884127876) (lf 105564055633984) (lf 83572884127876) (lf 83572884127876)) (node (lf 102816351084699) (lf 1135043453861691420) (lf 102816351084699) (lf 102816351084699)) (node (lf 1843297) (lf 1004410480452206634) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 7748461263454904713252) (lf 1958111) (lf 1958111))) (node (node (lf 1564827) (lf 864770297587728400) (lf 1564827) (lf 1564827)) (node (lf 1728707) (lf 864791189114060854) (lf 1728707) (lf 1728707)) (node (lf 1621361844068098148) (lf 909835989198389318) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3375413) (lf 9002839863767970807850) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 8117459208518689669180) (lf 2483101701)) (node (lf 7315365925) (lf 1008889885857579032) (lf 7315365925) (lf 7315365925)) (node (lf 131956429406408) (lf 1117015860944044108) (lf 131956429406408) (lf 131956429406408)) (node (lf 7718199347) (lf 8117414143935113560072) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 113260637044764) (lf 5301739535) (lf 5301739535)) (node (lf 93696104730989123407757334) (lf 109963645501468) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439179) (lf 1044916484390510612) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 7748515297854340235284) (lf 16980598971) (lf 16980598971))) (node (node (lf 1253401) (lf 123158725681248) (lf 1253401) (lf 1253401)) (node (lf 68723570860085) (lf 8265105211006091182126) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925283) (lf 891817741525762098) (lf 1925283) (lf 1925283)) (node (lf 17249050817) (lf 8560172045895129923620) (lf 17249050817) (lf 17249050817))) (node (node (lf 6510092321) (lf 864770298393133072) (lf 6510092321) (lf 6510092321)) (node (lf 113812943986823) (lf 8043645209526441345082) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 990902975072010314) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 7231970451485188653106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1543577607) (lf 107212048007184) (lf 7453376426261984362564) (lf 1543577607)) (node (lf 1433745) (lf 7600923333064909127704) (lf 1433745) (lf 1433745)) (node (lf 958547) (lf 9298240000213807661152) (lf 958547) (lf 958547)) (node (lf 112434676557187077582389300) (lf 6567779561946705330196) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187983) (lf 864786796906020910) (lf 1187983) (lf 1187983)) (node (lf 31339772813337) (lf 13422395420) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057755) (lf 945860936114782244) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067049149) (lf 8707908119275567382548) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 828750302635278484) (lf 1080983768276009050) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138551351550138) (lf 927847081589604404) (lf 138551351550138) (lf 138551351550138)) (node (lf 16443580645) (lf 1098979471933562936) (lf 16443580645) (lf 16443580645)) (node (lf 3293449) (lf 9003056033251550101540) (lf 3293449) (lf 3293449))) (node (node (lf 1351717) (lf 1008885487811264528) (lf 1351717) (lf 1351717)) (node (lf 15638012041) (lf 1135017070146060352) (lf 15638012041) (lf 15638012041)) (node (lf 7584194661) (lf 1044956066809110620) (lf 7584194661) (lf 7584194661)) (node (lf 3359055) (lf 9002902918560800620594) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1188959098322862084) (lf 878304192119652376) (lf 9003074065242245660740) (lf 1188959098322862084)) (node (lf 837769598262853778) (lf 1116976278525280280) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 7852498965) (lf 909832137216704520) (lf 7852498965) (lf 7852498965)) (node (lf 16712130775) (lf 6567806583544469602324) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 963870386754863158) (lf 12013756563) (lf 12013756563)) (node (lf 12953526425) (lf 981897974504865820) (lf 12953526425) (lf 12953526425)) (node (lf 68725718491165) (lf 1004410480183771174) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872510601273245884) (lf 8117333094534983532580) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6241361941) (lf 9297843639466133225488) (lf 6241361941) (lf 6241361941)) (node (lf 96718788228421268288241696) (lf 117653516156980) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040927463) (lf 909834883244310596) (lf 16040927463) (lf 16040927463)) (node (lf 3522847) (lf 9002857875967457067046) (lf 3522847) (lf 3522847))) (node (node (lf 1515687) (lf 9298275985030361579536) (lf 1515687) (lf 1515687)) (node (lf 1053962173196812426) (lf 9298239982621621616704) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991)) (node (lf 3514795) (lf 8560136028093227171896) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 9003002001051137835064) (lf 1204359)) (node (lf 837765199679471754) (lf 7600842268271616311320) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717255) (lf 981897974504865868) (lf 131405532717255) (lf 131405532717255)) (node (lf 1974511) (lf 7231889363602151653384) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 10939170844) (lf 11476885643) (lf 11476885643)) (node (lf 64325255864341) (lf 105557411659804) (lf 64325255864341) (lf 64325255864341)) (node (lf 991329) (lf 860288693830090772) (lf 991329) (lf 991329)) (node (lf 1153058410315284664) (lf 8560117993903508357140) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3691192343) (lf 981891934036115520) (lf 3691192343) (lf 3691192343)) (node (lf 7010609527555859234970) (lf 1008901980485484590) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564941984) (lf 1004418177033715754) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 8658067569) (lf 9002839860469435924516) (lf 8658067569) (lf 8658067569))) (node (node (lf 1826967) (lf 963849490866274320) (lf 1826967) (lf 1826967)) (node (lf 109964384813188) (lf 9150449851752004452406) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257865) (lf 990900776048754758) (lf 15638257865) (lf 15638257865)) (node (lf 3522871) (lf 9002857878166480322602) (lf 3522871) (lf 3522871)))) (node (node (node (lf 565253) (lf 878285499884830736) (lf 8117477222917199183932) (lf 565253)) (node (lf 11142328850567594852366) (lf 7084369463003828371480) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 131956429357200) (lf 8043744299713359953998) (lf 131956429357200) (lf 131956429357200)) (node (lf 16443662515) (lf 7453367386077380771848) (lf 16443662515) (lf 16443662515))) (node (node (lf 13892722831) (lf 119859854393372) (lf 13892722831) (lf 13892722831)) (node (lf 135802102669479) (lf 1080966172666970140) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1098983322371915796) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 7748524305053594992660) (lf 16846250171) (lf 16846250171))) (node (node (lf 3825410069) (lf 113262784528460) (lf 3825410069) (lf 3825410069)) (node (lf 4362575925) (lf 109963377033268) (lf 4362575925) (lf 4362575925)) (node (lf 1876069) (lf 1062954527366152242) (lf 1876069) (lf 1876069)) (node (lf 17248952513) (lf 8707755005684329529380) (lf 17248952513) (lf 17248952513))) (node (node (lf 12953329809) (lf 8855301925681393827856) (lf 12953329809) (lf 12953329809)) (node (lf 8486466157489772093634) (lf 9298023806540972556346) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 1062960575552520266) (lf 16846266603) (lf 16846266603)) (node (lf 3342661) (lf 8707709977384637136946) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9597689991) (lf 981874338628845584) (lf 8117477227315245695044) (lf 9597689991)) (node (lf 1974465) (lf 9150449835259330035736) (lf 1974465) (lf 1974465)) (node (lf 6241804309) (lf 738665112055087112) (lf 6241804309) (lf 6241804309)) (node (lf 1135043461982863588) (lf 7305649324896429572116) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1543675923) (lf 107214061273134) (lf 1543675923) (lf 1543675923)) (node (lf 66524279136281) (lf 123158724870172) (lf 66524279136281) (lf 66524279136281)) (node (lf 6241869853) (lf 990882084351082532) (lf 6241869853) (lf 6241869853)) (node (lf 141304224653533) (lf 6567788577942053109796) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1269787) (lf 1117024659922944112) (lf 1269787) (lf 1269787)) (node (lf 16913006781) (lf 1080969471201902644) (lf 16913006781) (lf 16913006781)) (node (lf 15906676933) (lf 891816086688284732) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 8707628905994274553894) (lf 3457297) (lf 3457297))) (node (node (lf 125355399856260) (lf 7896134284241535614992) (lf 125355399856260) (lf 125355399856260)) (node (lf 58829174317131) (lf 1116998268757835840) (lf 58829174317131) (lf 58829174317131)) (node (lf 8389501029) (lf 1098999268176199772) (lf 8389501029) (lf 8389501029)) (node (lf 3539279) (lf 8117513246216660074546) (lf 3539279) (lf 3539279)))) (node (node (node (lf 84122371432583) (lf 83567984271384) (lf 9003074066341757288518) (lf 84122371432583)) (node (lf 8929061901273685835922) (lf 8855401009271242670104) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7986667591) (lf 990866691188293640) (lf 7986667591) (lf 7986667591)) (node (lf 16577781975) (lf 8707628896098669903892) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 1116992774085738550) (lf 1220629) (lf 1220629)) (node (lf 1116998273120780440) (lf 981902372551442460) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 138553499295962) (lf 1004418176765280294) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007727) (lf 6789203550022498926628) (lf 1007727) (lf 1007727))) (node (node (lf 778273) (lf 109960826683408) (lf 778273) (lf 778273)) (node (lf 141300197728441) (lf 136347495530548) (lf 141300197728441) (lf 141300197728441)) (node (lf 16040911015) (lf 1004418178778546244) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 8707773021182350671910) (lf 3309861) (lf 3309861))) (node (node (lf 15637733513) (lf 864774695634042904) (lf 15637733513) (lf 15637733513)) (node (lf 5167996997) (lf 123158724870220) (lf 5167996997) (lf 5167996997)) (node (lf 16175194319) (lf 8707529810309797806088) (lf 16175194319) (lf 16175194319)) (node (lf 3309923) (lf 7748515317645549535288) (lf 3309923) (lf 3309923))))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 7305793462074738245692) (lf 1335435)) (node (lf 8633913991695749628042) (lf 9297942723055982067736) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16174932169) (lf 981902372551442508) (lf 16174932169) (lf 16174932169)) (node (lf 17248952557) (lf 9002812823478508863496) (lf 17248952557) (lf 17248952557))) (node (node (lf 139275) (lf 105564055535644) (lf 139275) (lf 139275)) (node (lf 64324987297813) (lf 123151745187868) (lf 64324987297813) (lf 64324987297813)) (node (lf 1549304248956272664) (lf 891794096455729172) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 2056315) (lf 7305757411287486660628) (lf 2056315) (lf 2056315))) (node (node (lf 12282175639) (lf 1135014321366990912) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 9150404811357684154414) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990885) (lf 1062954526829281322) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 7748479277853414228004) (lf 8658034785) (lf 8658034785))) (node (node (lf 2214830097) (lf 1116971880478572560) (lf 2214830097) (lf 2214830097)) (node (lf 1630279) (lf 963870381587398710) (lf 1630279) (lf 1630279)) (node (lf 15638241481) (lf 1044957722384859206) (lf 15638241481) (lf 15638241481)) (node (lf 3506491) (lf 9003001993354556440618) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10000343173) (lf 89619861766160) (lf 8707809062073997606972) (lf 10000343173)) (node (lf 16040452267) (lf 8264961083723387158552) (lf 16040452267) (lf 16040452267)) (node (lf 120410953375891) (lf 9150593980134220103758) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 8560199052099731406856) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 131952334995484) (lf 13892706439) (lf 13892706439)) (node (lf 135801968320663) (lf 105558217064476) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224371956933029675210) (lf 1004396186398179364) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658288700) (lf 8707773011286746021908) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84122774184073) (lf 123158389325900) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389140541) (lf 1080963973643681844) (lf 8389140541) (lf 8389140541)) (node (lf 7047258149) (lf 882806688410271800) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 8707773020082839044132) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 927851484065415184) (lf 303139) (lf 303139)) (node (lf 8486466157489704943750) (lf 1008908577555447866) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943787) (lf 1004423677276291154) (lf 16040943787) (lf 16040943787)) (node (lf 3260743) (lf 7748515314347014651954) (lf 3260743) (lf 3260743)))) (node (node (node (lf 11208351879) (lf 1080971122617221136) (lf 8117513256112264724548) (lf 11208351879)) (node (lf 32439284441139) (lf 963880281621315608) (lf 32439284441139) (lf 32439284441139)) (node (lf 761925) (lf 828737104602660872) (lf 761925) (lf 761925)) (node (lf 138555110105316) (lf 8707601874500905631764) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3422773267) (lf 13086851124) (lf 3422773267) (lf 3422773267)) (node (lf 66524816023577) (lf 113254932774940) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389402717) (lf 1062972118612672548) (lf 8389402717) (lf 8389402717)) (node (lf 139104664527037) (lf 8707610890496253411364) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627475) (lf 684626311687372816) (lf 12550627475) (lf 12550627475)) (node (lf 516143) (lf 113263120072756) (lf 516143) (lf 516143)) (node (lf 15369543845) (lf 1004423675799896124) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 9002812839971183280166) (lf 3424537) (lf 3424537))) (node (node (lf 10847144912192639614982) (lf 8265105194513416765456) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291233316286277107722) (lf 8855401031261475225664) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1135039063399416036) (lf 1062977062656868447) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3490139) (lf 8707854092572713254962) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13490004101) (lf 963859940656201752) (lf 8707908148962381332554) (lf 13490004101)) (node (lf 64325255864371) (lf 9150593950447406153752) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 1044957718224109576) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 7231925398996240449556) (lf 2039929) (lf 2039929))) (node (node (lf 1946361877) (lf 878307492936286266) (lf 1946361877) (lf 1946361877)) (node (lf 94905178124558541550665754) (lf 1008926169741606940) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 794719) (lf 1062954526560845862) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 7453286336677250744356) (lf 2105591) (lf 2105591))) (node (node (lf 86441664369572614215221262) (lf 1008885487810871312) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 9445602264933595545760) (lf 1008926169741606964) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9076870068535266164902) (lf 1044942872669577284) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 7231925411090868355114) (lf 3309863) (lf 3309863))) (node (node (lf 15637880997) (lf 963853888912588824) (lf 15637880997) (lf 15637880997)) (node (lf 59929625468997) (lf 963883583377424462) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040911023) (lf 6789140484234552836104) (lf 16040911023) (lf 16040911023)) (node (lf 3309929) (lf 9002893914660080746552) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 8707773031077955321912) (lf 77978150488493595035746308)) (node (lf 1044936279761125512) (lf 1134990677302804504) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 12322920488879339945998) (lf 1080987069293920352) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 8560027915313891016712) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1138699) (lf 1080953530968047640) (lf 8707908158857985982556) (lf 1138699)) (node (lf 64324987412517) (lf 864786790262095900) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 738671709124853780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445950943288) (lf 8707664924895688933396) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 83572884127876) (lf 1135009371618508858) (lf 83572884127876) (lf 83572884127876)) (node (lf 103916399583387) (lf 1117015860944044060) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 860290894329774122) (lf 1827035) (lf 1827035)) (node (lf 2056383) (lf 9002812838871671652388) (lf 2056383) (lf 2056383))) (node (node (lf 1826977) (lf 783705505100316688) (lf 1826977) (lf 1826977)) (node (lf 1614019) (lf 1135039055815114804) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044900) (lf 1098986074036666436) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3506479) (lf 8117396148228301717546) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1089541) (lf 3383707) (lf 8707746011679214305340) (lf 1089541)) (node (lf 7315365931) (lf 83567984410648) (lf 7315365931) (lf 7315365931)) (node (lf 15101141137) (lf 1008926169741606988) (lf 15101141137) (lf 15101141137)) (node (lf 1990771) (lf 9002839845076273135624) (lf 1990771) (lf 1990771))) (node (node (lf 630813) (lf 10939367452) (lf 630813) (lf 630813)) (node (lf 65424633159703) (lf 100060658843676) (lf 65424633159703) (lf 65424633159703)) (node (lf 104575551798932480008470554) (lf 990873288258060308) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 8707709960891962720276) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 113263121031246) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 109962840342574) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892547) (lf 860288695843356722) (lf 1892547) (lf 1892547)) (node (lf 17249050873) (lf 7453367401470543560740) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830169) (lf 9150404794865009737744) (lf 6509830169) (lf 6509830169)) (node (lf 98531217821735768159698950) (lf 9150666024534118629430) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9150666052579048063176) (lf 1099000917913403462) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473729) (lf 8560118010396182773810) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13221798021) (lf 109962102702096) (lf 8707908141265799938108) (lf 13221798021)) (node (lf 131403384971407) (lf 8264979098121896673304) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929206034056095482002) (lf 9150593986731289870426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867061) (lf 9003074032256896827400) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 2214731785) (lf 138549404860444) (lf 2214731785) (lf 2214731785)) (node (lf 9076653868811560468630) (lf 1080969471201902620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 882795693293994020) (lf 1810525) (lf 1810525)) (node (lf 139105067245757) (lf 9002956945263654748180) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101715094446217) (lf 1008923977362178134) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107741) (lf 1135009369000722484) (lf 8389107741) (lf 8389107741)) (node (lf 7852564517) (lf 1044940129259290680) (lf 7852564517) (lf 7852564517)) (node (lf 3326211) (lf 8707854084876131860516) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 1117002668415320080) (lf 1368227) (lf 1368227)) (node (lf 15638012101) (lf 1008916280579457088) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 1098993770618060882) (lf 1941613) (lf 1941613)) (node (lf 3244363) (lf 7748524321546269409330) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7305658333200028598407) (lf 89620398637080) (lf 9003002007648207601732) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 963853888912982040) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 958485) (lf 1004410478170505224) (lf 958485) (lf 958485)) (node (lf 7986667575) (lf 7748380189865518874644) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 837769590745808950) (lf 14161191059) (lf 14161191059)) (node (lf 12416639129) (lf 136347495530524) (lf 12416639129) (lf 12416639129)) (node (lf 8389369933) (lf 860290894061338662) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345000124) (lf 7231889378995314442276) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 981886983751221386) (lf 8264825971336519286800) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1581121) (lf 136352864600116) (lf 1581121) (lf 1581121)) (node (lf 7986798663) (lf 891820484734795844) (lf 7986798663) (lf 7986798663)) (node (lf 3440927) (lf 7748479278952925855782) (lf 3440927) (lf 3440927))) (node (node (lf 8486322024707295297670) (lf 9150593946049359642640) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1053962173398212802) (lf 9150593972437638709312) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 138554573168868) (lf 1099008059235991647) (lf 138554573168868) (lf 138554573168868)) (node (lf 3440993) (lf 7231970454783723536440) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 9002956965054864048184) (lf 1335429)) (node (lf 102816082649227) (lf 7084333434206809341976) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893197967) (lf 1135039060915486832) (lf 13893197967) (lf 13893197967)) (node (lf 16175194349) (lf 8707610875103090622472) (lf 16175194349) (lf 16175194349))) (node (node (lf 5033517067) (lf 1134996726496591896) (lf 5033517067) (lf 5033517067)) (node (lf 64325524332597) (lf 1080959575597105180) (lf 64325524332597) (lf 64325524332597)) (node (lf 8120967255) (lf 1004396185324437524) (lf 8120967255) (lf 8120967255)) (node (lf 141303956283577) (lf 7453313349478921994260) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10000416900) (lf 107215269232704) (lf 10000416900) (lf 10000416900)) (node (lf 138001260109995) (lf 819750793317351470) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 891817740988891178) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1958079) (lf 8117396144929766834212) (lf 1958079) (lf 1958079))) (node (node (lf 1826971) (lf 109960826880016) (lf 1826971) (lf 1826971)) (node (lf 1613893) (lf 7600923349557583544374) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 945864786217418822) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424565) (lf 8117414162626811232298) (lf 3424565) (lf 3424565)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 8560181066288524214332) (lf 4630585349)) (node (lf 892965) (lf 1080947480969248792) (lf 892965) (lf 892965)) (node (lf 123159128375440) (lf 1135030259721961548) (lf 123159128375440) (lf 123159128375440)) (node (lf 16577896691) (lf 8560136001704948105224) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301985295) (lf 113262784528412) (lf 5301985295) (lf 5301985295)) (node (lf 101717107957927) (lf 102259682131996) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139091) (lf 1044957719029415956) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 8117450179329202356244) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910025) (lf 131954818703472) (lf 1677910025) (lf 1677910025)) (node (lf 4094124061) (lf 9150548926545760272430) (lf 4094124061) (lf 4094124061)) (node (lf 1990851) (lf 945860937054306354) (lf 1990851) (lf 1990851)) (node (lf 17249018097) (lf 8707745998485074772004) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805780625) (lf 7600923328666862616592) (lf 10805780625) (lf 10805780625)) (node (lf 127008023060679) (lf 8265006138411358617658) (lf 127008023060679) (lf 127008023060679)) (node (lf 8255266891) (lf 1004423676739420234) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 7748479285549995622450) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2617319431) (lf 927831143100301328) (lf 8707755023276515573828) (lf 2617319431)) (node (lf 1974447) (lf 7896071238244798824472) (lf 1974447) (lf 1974447)) (node (lf 679957) (lf 860268901815189512) (lf 679957) (lf 679957)) (node (lf 139104933028083) (lf 6789140490831622602772) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1187977) (lf 878307492130979886) (lf 1187977) (lf 1187977)) (node (lf 66524279136309) (lf 113263120072732) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 945846088077295652) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719085) (lf 9003056024455457079316) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 828746454143238280) (lf 1135026963804553306) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 138551351550138) (lf 963875879145439284) (lf 138551351550138) (lf 138551351550138)) (node (lf 15638241477) (lf 882810542942093372) (lf 15638241477) (lf 15638241477)) (node (lf 3326217) (lf 9003074047650059616292) (lf 3326217) (lf 3326217))) (node (node (lf 3557072901) (lf 1080943082922934288) (lf 3557072901) (lf 3557072901)) (node (lf 1044945627757707400) (lf 963875879145537600) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 68727060930637) (lf 1044957723861254236) (lf 68727060930637) (lf 68727060930637)) (node (lf 3408207) (lf 7748542335944778924082) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1188963496369373188) (lf 864780748853870616) (lf 8707773038774536716358) (lf 1188963496369373188)) (node (lf 1089973376620322978) (lf 1134990677303197720) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 7852302357) (lf 1004413776705437704) (lf 7852302357) (lf 7852302357)) (node (lf 16712130743) (lf 6789167512429386874900) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1008906383028650038) (lf 14161240211) (lf 14161240211)) (node (lf 16711688377) (lf 1008919572671741980) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218715) (lf 891817740720455718) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056891) (lf 8560054952304818077732) (lf 1056891) (lf 1056891))) (node (node (lf 85837127663781805736280084) (lf 783705503086903312) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705601568) (lf 119852807847988) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577798375) (lf 1004413780731969604) (lf 16577798375) (lf 16577798375)) (node (lf 3178789) (lf 7453367402570055188518) (lf 3178789) (lf 3178789))) (node (node (lf 1368201) (lf 783709901133414424) (lf 1368201) (lf 1368201)) (node (lf 8634058124478159274122) (lf 113263120072780) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449731119) (lf 6936642379230459625480) (lf 7449731119) (lf 7449731119)) (node (lf 3539297) (lf 8707709980683172020280) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 8707908139066776682552) (lf 1335431)) (node (lf 1053944579064422562) (lf 7895990173451506008088) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532717199) (lf 1008919572671742028) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175177961) (lf 8707628889501600137224) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624369291) (lf 100066497314844) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 13422198812) (lf 33538661720085) (lf 33538661720085)) (node (lf 794649) (lf 882810540257738772) (lf 794649) (lf 794649)) (node (lf 1121531563521933496) (lf 8707691946493453205524) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5838921751) (lf 1008913531800387648) (lf 5838921751) (lf 5838921751)) (node (lf 9224227824150620029098) (lf 1116988373152989230) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106994141370981130044981282) (lf 1004423674591936554) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 7231970443788607258660) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564815) (lf 981863889644191760) (lf 1564815) (lf 1564815)) (node (lf 1026930679425286276) (lf 9298023804341949300790) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136905372803301) (lf 1004423676470984774) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277113) (lf 8707746001783609655338) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2483200005) (lf 89619861569552) (lf 8560199080687033729084) (lf 2483200005)) (node (lf 11142328850567594819598) (lf 900819991233216536) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107619411) (lf 8265105228598277226574) (lf 6107619411) (lf 6107619411)) (node (lf 16577880275) (lf 8117450172732132589576) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 123156241842204) (lf 11745222795) (lf 11745222795)) (node (lf 135802102669463) (lf 1116994970222805020) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 1099000914557960212) (lf 138003407855819) (lf 138003407855819)) (node (lf 16846119099) (lf 9002902902068126203924) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214797321) (lf 117660831105100) (lf 2214797321) (lf 2214797321)) (node (lf 35738221977629) (lf 100060658843700) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315726437) (lf 1098983324385181746) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 9002902910864219226148) (lf 17248821441) (lf 17248821441))) (node (node (lf 15100813457) (lf 9150449830861283524624) (lf 15100813457) (lf 15100813457)) (node (lf 7896134315035445444742) (lf 109963645648954) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15906726091) (lf 1062960569982378058) (lf 15906726091) (lf 15906726091)) (node (lf 3162439) (lf 9002857882564526833714) (lf 3162439) (lf 3162439)))) (node (node (node (lf 10134560903) (lf 981891930814890000) (lf 8560199085085080240196) (lf 10134560903)) (node (lf 1974417) (lf 9298023787849274884120) (lf 1974417) (lf 1974417)) (node (lf 7852417093) (lf 860278797419986952) (lf 7852417093) (lf 7852417093)) (node (lf 138555110105330) (lf 7748371182666264117268) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 1812111379) (lf 1008901984982138926) (lf 1812111379) (lf 1812111379)) (node (lf 35737953542169) (lf 131954818023452) (lf 35737953542169) (lf 35737953542169)) (node (lf 51133398229021) (lf 1004423674189283364) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224653501) (lf 6789149506826970382372) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959660571) (lf 1135039058432458864) (lf 3959660571) (lf 3959660571)) (node (lf 532543) (lf 1116998268757737524) (lf 532543) (lf 532543)) (node (lf 15906676901) (lf 909830485197799484) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 6936777503711955402790) (lf 3490065) (lf 3490065))) (node (node (lf 1368103) (lf 8043708236831480463376) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 1135012667535753280) (lf 50033081278475) (lf 50033081278475)) (node (lf 8389501005) (lf 1098999263142862940) (lf 8389501005) (lf 8389501005)) (node (lf 3277145) (lf 8560235103986494619698) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10268778631) (lf 89620398833688) (lf 8707809069770579001418) (lf 10268778631)) (node (lf 33538930286643) (lf 9150548914451132366872) (lf 33538930286643) (lf 33538930286643)) (node (lf 135804116164807) (lf 1004423672310235144) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 9002776801278559600660) (lf 16577781943) (lf 16577781943))) (node (node (lf 1677893651) (lf 1116999922186387510) (lf 1677893651) (lf 1677893651)) (node (lf 1531963) (lf 1008923970718318620) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 990896932522786854) (lf 138553499295962) (lf 138553499295962)) (node (lf 1007711) (lf 6936777502612443775012) (lf 1007711) (lf 1007711))) (node (node (lf 221207) (lf 79169937702928) (lf 221207) (lf 221207)) (node (lf 12953559201) (lf 138546787221556) (lf 12953559201) (lf 12953559201)) (node (lf 16577781959) (lf 990899676537126980) (lf 16577781959) (lf 16577781959)) (node (lf 3326245) (lf 9003074048749571244070) (lf 3326245) (lf 3326245))) (node (node (lf 1515685) (lf 109961363554328) (lf 1515685) (lf 1515685)) (node (lf 59929625469003) (lf 131954818023500) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040943823) (lf 9002677715489687502856) (lf 16040943823) (lf 16040943823)) (node (lf 3342691) (lf 8117450199120411656248) (lf 3342691) (lf 3342691))))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 7453367414664683094076) (lf 1597579)) (node (lf 4093992997) (lf 819738698689445912) (lf 4093992997) (lf 4093992997)) (node (lf 13893181585) (lf 1008923970718318668) (lf 13893181585) (lf 13893181585)) (node (lf 1974509) (lf 6936804508817045258248) (lf 1974509) (lf 1974509))) (node (node (lf 139269) (lf 107215269134364) (lf 139269) (lf 139269)) (node (lf 93091568025198314593337364) (lf 131948911951900) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 909808494965243924) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 7453331363877431509012) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429659287) (lf 13422395427) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 7084387489496965791790) (lf 1548349) (lf 1548349)) (node (lf 1876163) (lf 1062972119015325738) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 8117414159328276348964) (lf 8658034753) (lf 8658034753))) (node (node (lf 4362346525) (lf 1134986279256490000) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504854511682) (lf 1008906378532192310) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803273) (lf 1062958376529264710) (lf 136905372803273) (lf 136905372803273)) (node (lf 3350935) (lf 8707908131370195288106) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074084997) (lf 819744752043212816) (lf 9002956967253887303740) (lf 11074084997)) (node (lf 11745419407) (lf 8855256894083166552088) (lf 11745419407) (lf 11745419407)) (node (lf 1089990970954113218) (lf 8265123247394833252438) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 8707773004689676255240) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 131948912074780) (lf 13892968591) (lf 13892968591)) (node (lf 7010591510958326464662) (lf 927847081589604380) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8191345281055680184474) (lf 860285396368900132) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672121417788) (lf 9002920916466635718676) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101715094462613) (lf 131954482479180) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723839311901) (lf 1116992771199516724) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 891813887665029176) (lf 7852630117) (lf 7852630117)) (node (lf 3195139) (lf 9002920925262728740900) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 963880281084444688) (lf 319523) (lf 319523)) (node (lf 13490512069) (lf 1116994970222952506) (lf 13490512069) (lf 13490512069)) (node (lf 16846250187) (lf 1044950575089516626) (lf 16846250187) (lf 16846250187)) (node (lf 3293511) (lf 8117450195821876772914) (lf 3293511) (lf 3293511)))) (node (node (node (lf 13355835527) (lf 1116999919636250640) (lf 8707809066472044118084) (lf 13355835527)) (node (lf 30240126951443) (lf 1008916277895102488) (lf 30240126951443) (lf 30240126951443)) (node (lf 958557) (lf 860290892048072712) (lf 958557) (lf 958557)) (node (lf 2023543) (lf 9002749779680795328532) (lf 2023543) (lf 2023543))) (node (node (lf 5570453523) (lf 119857706909748) (lf 5570453523) (lf 5570453523)) (node (lf 11511308765289750364184) (lf 117653516156956) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 6510321693) (lf 1098983323445657636) (lf 6510321693) (lf 6510321693)) (node (lf 139104664395965) (lf 9002758795676143108132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111123) (lf 6715299469142098378768) (lf 14698111123) (lf 14698111123)) (node (lf 1581247) (lf 117661166649396) (lf 1581247) (lf 1581247)) (node (lf 9003074085041038983332) (lf 1044940129527726140) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3391773) (lf 6936804525309719674918) (lf 3391773) (lf 3391773))) (node (node (lf 12282355879) (lf 8855401004873196158992) (lf 12282355879) (lf 12282355879)) (node (lf 99740291233317385788735498) (lf 9150548936441364922432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1135039063399416036) (lf 1099005865245966440) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539291) (lf 9003001997752602951730) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10268844169) (lf 963877532842246168) (lf 9003074068540780544074) (lf 10268844169)) (node (lf 33538661834789) (lf 9298167903037351002136) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 1062954524547579912) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131113) (lf 7305712375291212873748) (lf 8121131113) (lf 8121131113))) (node (node (lf 3556974613) (lf 107214866579514) (lf 3556974613) (lf 3556974613)) (node (lf 94905178124558541550600218) (lf 1080983764853276700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778331) (lf 1098983323579875366) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 7748434241857140441124) (lf 2105583) (lf 2105583))) (node (node (lf 1319067) (lf 1080943082922541072) (lf 1319067) (lf 1319067)) (node (lf 565315) (lf 1080987063388209204) (lf 565315) (lf 565315)) (node (lf 1908841) (lf 1044957722250641476) (lf 1908841) (lf 1908841)) (node (lf 3359023) (lf 8117369126630537445418) (lf 3359023) (lf 3359023))) (node (node (lf 15637717129) (lf 981868287690506264) (lf 15637717129) (lf 15637717129)) (node (lf 6241755205) (lf 981902379933450326) (lf 6241755205) (lf 6241755205)) (node (lf 16040714415) (lf 6936714436824497684488) (lf 16040714415) (lf 16040714415)) (node (lf 3342697) (lf 8707755016679445807160) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 1106053) (lf 3482023) (lf 9002920936257845018680) (lf 1106053)) (node (lf 1400875) (lf 783709901536215064) (lf 1400875) (lf 1400875)) (node (lf 12322920488879339913230) (lf 1117015866312949856) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 8707601867903835865096) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 352267) (lf 1080971123154092056) (lf 9003056064037875679324) (lf 352267)) (node (lf 64324987412501) (lf 95662612267036) (lf 64324987412501) (lf 64324987412501)) (node (lf 794711) (lf 860278798225293332) (lf 794711) (lf 794711)) (node (lf 136905775554793) (lf 9002812830075578630164) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 83572884127876) (lf 1135014320964337722) (lf 83572884127876) (lf 83572884127876)) (node (lf 138001394393259) (lf 1135030259721961500) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 882810541734133802) (lf 1827031) (lf 1827031)) (node (lf 2023663) (lf 6936804524210208047140) (lf 2023663) (lf 2023663))) (node (node (lf 1269911) (lf 819734300642934800) (lf 1269911) (lf 1269911)) (node (lf 1630403) (lf 9150422830154240180278) (lf 1630403) (lf 1630403)) (node (lf 1621357445551800420) (lf 1098986069003329604) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3522863) (lf 8560118005998136262698) (lf 3522863) (lf 3522863)))) (node (node (node (lf 73733) (lf 3408255) (lf 9002893916859104002108) (lf 73733)) (node (lf 892971) (lf 927825091356950552) (lf 892971) (lf 892971)) (node (lf 16174882961) (lf 1117012562409111628) (lf 16174882961) (lf 16174882961)) (node (lf 7852679251) (lf 7231970428395444469768) (lf 7852679251) (lf 7852679251))) (node (node (lf 9887797112474236436484) (lf 5100822556) (lf 9887797112474236436484) (lf 9887797112474236436484)) (node (lf 93694038668630720082395158) (lf 1116992771199516700) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825608357357961242) (lf 1004423673115541524) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 9002857866071852417044) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 117661167542358) (lf 14429905047) (lf 14429905047)) (node (lf 4094124085) (lf 1008901980485681198) (lf 4094124085) (lf 4094124085)) (node (lf 1990891) (lf 860290894866645042) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 7748515306650433257508) (lf 17249050865) (lf 17249050865))) (node (node (lf 4362346513) (lf 7084387473004291375120) (lf 4362346513) (lf 4362346513)) (node (lf 118211393167559) (lf 900825491073138746) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 8707691962986127622194) (lf 3506497) (lf 3506497)))) (node (node (node (lf 882795696851320965) (lf 109964250185744) (lf 9003056046445689634876) (lf 882795696851320965)) (node (lf 8781505959233624260750) (lf 900825488791437336) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 761939) (lf 9298167939321234718810) (lf 761939) (lf 761939)) (node (lf 8121131061) (lf 6125057704176870785044) (lf 8121131061) (lf 8121131061))) (node (node (lf 1224996691971784712) (lf 138551552344092) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 1515577) (lf 1116998268757737500) (lf 1515577) (lf 1515577)) (node (lf 6510321755) (lf 891817740586237988) (lf 6510321755) (lf 6510321755)) (node (lf 139105067180253) (lf 8707854076080038838292) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 6789122479188201341064) (lf 1117010368419266646) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 139101174472891) (lf 109964048203828) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 1062954527768805432) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 9003001990056021557284) (lf 3178761) (lf 3178761))) (node (node (lf 1400995) (lf 927820693310636048) (lf 1400995) (lf 1400995)) (node (lf 13490495625) (lf 1080973874617516096) (lf 13490495625) (lf 13490495625)) (node (lf 7584194667) (lf 1098993765584724050) (lf 7584194667) (lf 7584194667)) (node (lf 3260747) (lf 8117459203021131530290) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1122313) (lf 107212584681496) (lf 8707908145663846449220) (lf 1122313)) (node (lf 102816619585683) (lf 1008889885857775640) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852499013) (lf 891817738707189768) (lf 7852499013) (lf 7852499013)) (node (lf 16712130803) (lf 8707610881700160389140) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 864791194952532022) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 138546787221532) (lf 16711622839) (lf 16711622839)) (node (lf 6241755165) (lf 882810541465698342) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513899808129212) (lf 7305676355290286866468) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 6241394717) (lf 8855121781696298680336) (lf 6241394717) (lf 6241394717)) (node (lf 11806208975238779568160) (lf 138551887888436) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7986798631) (lf 1004411581708681284) (lf 7986798631) (lf 7986798631)) (node (lf 3473695) (lf 8560136018197622521894) (lf 3473695) (lf 3473695))) (node (node (lf 1368229) (lf 9298167898639304491024) (lf 1368229) (lf 1368229)) (node (lf 981897982089117834) (lf 9298167925027583557696) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1957999) (lf 6051198663690790535176) (lf 1957999) (lf 1957999)) (node (lf 3473761) (lf 7748479288848530505784) (lf 3473761) (lf 3473761))))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 8560280143281303289912) (lf 1597573)) (node (lf 129205167055019) (lf 900815593186639896) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714439) (lf 1135043458961997944) (lf 16040714439) (lf 16040714439)) (node (lf 16175194349) (lf 6789167505832317108232) (lf 16175194349) (lf 16175194349))) (node (node (lf 11476787339) (lf 1135014318682636312) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 100059182432284) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510272537) (lf 860285395295158292) (lf 6510272537) (lf 6510272537)) (node (lf 1153058410315284712) (lf 7748461254658811691028) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10201768068) (lf 927848738507571264) (lf 10201768068) (lf 10201768068)) (node (lf 138001260109979) (lf 864786790262145070) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 909820589593149482) (lf 17248821469) (lf 17248821469)) (node (lf 9445859000902036996286) (lf 8560118002699601379364) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1237135) (lf 79169937899536) (lf 1237135) (lf 1237135)) (node (lf 11953940561512599404548) (lf 8265006136212335362102) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835915977) (lf 945864779774967878) (lf 136904835915977) (lf 136904835915977)) (node (lf 3359031) (lf 8560136020396645777450) (lf 3359031) (lf 3359031)))) (node (node (node (lf 172037) (lf 89619861889040) (lf 8707755018878469062716) (lf 172037)) (node (lf 892989) (lf 1116976278525083672) (lf 892989) (lf 892989)) (node (lf 131955221397648) (lf 1117024657037197388) (lf 131955221397648) (lf 131955221397648)) (node (lf 16846332147) (lf 8707709954294892953608) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956875) (lf 117660831105052) (lf 9731956875) (lf 9731956875)) (node (lf 101717107957911) (lf 927843783054671900) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439131) (lf 1062930883168428052) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 8707745989688981749780) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 136352865214584) (lf 31337759285257) (lf 31337759285257)) (node (lf 8389107771) (lf 9150593962542034059310) (lf 8389107771) (lf 8389107771)) (node (lf 1990819) (lf 1004423675128807474) (lf 1990819) (lf 1990819)) (node (lf 17249018081) (lf 9002893903664964468772) (lf 17249018081) (lf 17249018081))) (node (node (lf 12953329817) (lf 8043645186436697161744) (lf 12953329817) (lf 12953329817)) (node (lf 118210990497927) (lf 8855301948771138011194) (lf 118210990497927) (lf 118210990497927)) (node (lf 7181262891) (lf 1044946177043005514) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 8117414167024857743410) (lf 3195205) (lf 3195205)))) (node (node (node (lf 4764803079) (lf 927848735286345744) (lf 9002902928456405270596) (lf 4764803079)) (node (lf 12953444497) (lf 8265006119719660945432) (lf 12953444497) (lf 12953444497)) (node (lf 6241804357) (lf 666607518017028104) (lf 6241804357) (lf 6241804357)) (node (lf 139104933028069) (lf 6936714443421567451156) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1319057) (lf 109962841055278) (lf 1319057) (lf 1319057)) (node (lf 35737953558553) (lf 117661166649372) (lf 35737953558553) (lf 35737953558553)) (node (lf 6241869901) (lf 1004418176631062564) (lf 6241869901) (lf 6241869901)) (node (lf 141304224719069) (lf 9003074038853966594068) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302635278472) (lf 1117015865977405536) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 138551351550138) (lf 981890277923356724) (lf 138551351550138) (lf 138551351550138)) (node (lf 15638241445) (lf 882808887433527356) (lf 15638241445) (lf 15638241445)) (node (lf 3326221) (lf 6789167522324991524902) (lf 3326221) (lf 3326221))) (node (node (lf 6778429477) (lf 1116971880478769168) (lf 6778429477) (lf 6778429477)) (node (lf 1663051) (lf 1008911876090331200) (lf 1663051) (lf 1663051)) (node (lf 8389533805) (lf 1062970465587028060) (lf 8389533805) (lf 8389533805)) (node (lf 3457359) (lf 8560199075189475590194) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1188963496839159814) (lf 109962102767640) (lf 9002956972751445442630) (lf 1188963496839159814)) (node (lf 1089971177395601554) (lf 8265069170114444247064) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1761367) (lf 945860934235734024) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 6936741465019331723284) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 1008913531129298998) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184537) (lf 1080977167783411740) (lf 136902151184537) (lf 136902151184537)) (node (lf 138553499295962) (lf 909832139229970470) (lf 138553499295962) (lf 138553499295962)) (node (lf 1056879) (lf 8707628904894762926116) (lf 1056879) (lf 1056879))) (node (node (lf 270363) (lf 79168327090192) (lf 270363) (lf 270363)) (node (lf 11806492703664705568800) (lf 123151745384500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638257863) (lf 945863686705791044) (lf 15638257863) (lf 15638257863)) (node (lf 3195173) (lf 8707745999584586399782) (lf 3195173) (lf 3195173))) (node (node (lf 1908903) (lf 83566373601304) (lf 1908903) (lf 1908903)) (node (lf 51132458688581) (lf 117661166649420) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194347) (lf 7231790284410349322248) (lf 16175194347) (lf 16175194347)) (node (lf 3162467) (lf 9002857885863061717048) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 9003056044246666379320) (lf 1597575)) (node (lf 1053937981793255562) (lf 8264925054926368129048) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 1117005965339246668) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175177961) (lf 8117369107938839773192) (lf 16175177961) (lf 16175177961))) (node (node (lf 13624500363) (lf 102265520603164) (lf 13624500363) (lf 13624500363)) (node (lf 64325524299813) (lf 5100699676) (lf 64325524299813) (lf 64325524299813)) (node (lf 991257) (lf 882786897200971796) (lf 991257) (lf 991257)) (node (lf 1153058410315186360) (lf 9002839851673342902292) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10268893331) (lf 1116998271643877440) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 6863008546213539004462) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1892581) (lf 1044940128319766570) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 7305757420083579682852) (lf 8658067521) (lf 8658067521))) (node (node (lf 8191210140627507527822) (lf 1008885487811067920) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1026930679425286276) (lf 109963377213494) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 1044943978019749958) (lf 136904835899593) (lf 136904835899593)) (node (lf 3359035) (lf 8707755008982864412714) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 107212047613968) (lf 8707773033276978577468) (lf 4630683653)) (node (lf 11745452199) (lf 819738700165857304) (lf 11745452199) (lf 11745452199)) (node (lf 7718264915) (lf 9298122896727891165262) (lf 7718264915) (lf 7718264915)) (node (lf 16577880243) (lf 8707745983091911983112) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 123158389325852) (lf 13892706443) (lf 13892706443)) (node (lf 100617327796375) (lf 1135009369000722460) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 860278799299035172) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366077) (lf 7748542319452104507412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3825410057) (lf 119859854393420) (lf 3825410057) (lf 3825410057)) (node (lf 68723839311925) (lf 963870381587218484) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 860290895269298232) (lf 7852597349) (lf 7852597349)) (node (lf 9482761497348356702400) (lf 8117477209723059650596) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15101075617) (lf 9298023783451228373008) (lf 15101075617) (lf 15101075617)) (node (lf 8486430125394151096454) (lf 927843783054819386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726059) (lf 1062972121162809418) (lf 15906726059) (lf 15906726059)) (node (lf 3211591) (lf 7305793456577180106802) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 8707773037675025088580) (lf 11208302727)) (node (lf 131954281660560) (lf 109961363947544) (lf 131954281660560) (lf 131954281660560)) (node (lf 5570600981) (lf 860280996443275272) (lf 5570600981) (lf 5570600981)) (node (lf 136355885498596) (lf 8117306064141126238228) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 3422724115) (lf 102265520603188) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023605) (lf 136352864600092) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 1044940127917113380) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224522429) (lf 6936723459416915230756) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 1135043456478969976) (lf 6107144219) (lf 6107144219)) (node (lf 516155) (lf 1135012667535654964) (lf 516155) (lf 516155)) (node (lf 16443547845) (lf 945860937725395004) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 7231925408891845099558) (lf 3522833) (lf 3522833))) (node (node (lf 56628540203047) (lf 8265069165716397735952) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 7896134310629814681664) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 139104396091627) (lf 1099000919389798492) (lf 139104396091627) (lf 139104396091627)) (node (lf 3342681) (lf 9002956961756329164850) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13490004103) (lf 107212584878104) (lf 9002956974950468698186) (lf 13490004103)) (node (lf 31339638579237) (lf 8265123213309972791320) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 1044940126038065160) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 6789203541226405904404) (lf 16577650871) (lf 16577650871))) (node (node (lf 29139004465171) (lf 1135007172595253302) (lf 29139004465171) (lf 29139004465171)) (node (lf 33539064487979) (lf 1080981565829988380) (lf 33539064487979) (lf 33539064487979)) (node (lf 16913244378) (lf 1004423674323501094) (lf 16913244378) (lf 16913244378)) (node (lf 115457138689183988937637950) (lf 7231925407792333471780) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 221199) (lf 927820693310242832) (lf 221199) (lf 221199)) (node (lf 17248559293) (lf 1008919572671742004) (lf 17248559293) (lf 17248559293)) (node (lf 16577781927) (lf 1004423676336767044) (lf 16577781927) (lf 16577781927)) (node (lf 3162407) (lf 6789203553321033809962) (lf 3162407) (lf 3162407))) (node (node (lf 1351817) (lf 83567984214040) (lf 1351817) (lf 1351817)) (node (lf 6241755211) (lf 136352864600140) (lf 6241755211) (lf 6241755211)) (node (lf 16040943791) (lf 6272631650169745866760) (lf 16040943791) (lf 16040943791)) (node (lf 3178857) (lf 8560172056890246201400) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 7748515319844572790844) (lf 1335443)) (node (lf 352293) (lf 837753097467363352) (lf 352293) (lf 352293)) (node (lf 16175079631) (lf 1080981565829988428) (lf 16175079631) (lf 16175079631)) (node (lf 17248952553) (lf 7231952413996934955016) (lf 17248952553) (lf 17248952553))) (node (node (lf 237585) (lf 13423108124) (lf 237585) (lf 237585)) (node (lf 93091568025198314593222676) (lf 136347495333916) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51133398278219) (lf 945860935041040404) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 7748479269057321205780) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 13423108172) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 8265006131814288850990) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876131) (lf 1098983323848310826) (lf 1876131) (lf 1876131)) (node (lf 8657969249) (lf 8560136017098110894116) (lf 8657969249) (lf 8657969249))) (node (node (lf 6509830173) (lf 7084369458605781860368) (lf 6509830173) (lf 6509830173)) (node (lf 12027664488512300269574) (lf 1116992771199696950) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16712081641) (lf 1062958370959122502) (lf 16712081641) (lf 16712081641)) (node (lf 3375425) (lf 9003074050948594499626) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13221568645) (lf 837759150552727568) (lf 8560280145480326545468) (lf 13221568645)) (node (lf 16040452263) (lf 9150404799263056248856) (lf 16040452263) (lf 16040452263)) (node (lf 981902380672499858) (lf 8855446079352376918102) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007157) (lf 8707809033486695284744) (lf 2007157) (lf 2007157))) (node (node (lf 7600842263877932630150) (lf 131954482479132) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925158) (lf 963875879145439260) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 860288694903832612) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792886373586534460) (lf 8117513229723985657876) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 101715094462601) (lf 136352529055820) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094074909) (lf 864793387331960884) (lf 4094074909) (lf 4094074909)) (node (lf 7315693637) (lf 945860937456959544) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 8117513238520078680100) (lf 3219847) (lf 3219847))) (node (node (lf 352291) (lf 981894679593959440) (lf 352291) (lf 352291)) (node (lf 110514274869385) (lf 7896134307331279798330) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250155) (lf 1044950569250971730) (lf 16846250155) (lf 16846250155)) (node (lf 3342663) (lf 8707746006181656166450) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11208417415) (lf 1134996725959720976) (lf 9002956971651933814852) (lf 11208417415)) (node (lf 63225610018867) (lf 1080973871933161496) (lf 63225610018867) (lf 63225610018867)) (node (lf 761877) (lf 846751503112175624) (lf 761877) (lf 761877)) (node (lf 8121147479) (lf 6567788569145960087572) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 123158389325876) (lf 10134659219) (lf 10134659219)) (node (lf 12953526455) (lf 119852807847964) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057741) (lf 1098968476817285156) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104127525053) (lf 6567806592340562624548) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12550627467) (lf 7084234350616960499728) (lf 12550627467) (lf 12550627467)) (node (lf 1564859) (lf 119860189937716) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 1062954528037240892) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 7231952430489609371686) (lf 3490077) (lf 3490077))) (node (node (lf 11745419399) (lf 9150548910053085855760) (lf 11745419399) (lf 11745419399)) (node (lf 129207314800843) (lf 9298122889031309770816) (lf 129207314800843) (lf 129207314800843)) (node (lf 131957302051044) (lf 1099005860212703327) (lf 131957302051044) (lf 131957302051044)) (node (lf 3318163) (lf 8707908135768241799218) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13490069641) (lf 981891931351760920) (lf 9003002015344788996178) (lf 13490069641)) (node (lf 33538661834773) (lf 9150666008041444212760) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 1098983321566609416) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 7453286327881157722132) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 29139004465157) (lf 963877535123947578) (lf 29139004465157) (lf 29139004465157)) (node (lf 103916399648939) (lf 1117012562409111580) (lf 103916399648939) (lf 103916399648939)) (node (lf 778327) (lf 1099000915765919782) (lf 778327) (lf 778327)) (node (lf 2105535) (lf 8117369123332002562084) (lf 2105535) (lf 2105535))) (node (node (lf 1319063) (lf 1116971880478375952) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 1117015860944044084) (lf 581699) (lf 581699)) (node (lf 66528037642343) (lf 1062957277017636932) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408175) (lf 9002812842170206535722) (lf 3408175) (lf 3408175))) (node (node (lf 1515657) (lf 1008889885857382424) (lf 1515657) (lf 1515657)) (node (lf 7315497029) (lf 1008923977697722454) (lf 7315497029) (lf 7315497029)) (node (lf 8855513644349823500462) (lf 7231862342004387381256) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3285391) (lf 9002902921859335503928) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 1138821) (lf 3506545) (lf 8117513249515194957880) (lf 1138821)) (node (lf 3959808043) (lf 6715398552731947221016) (lf 3959808043) (lf 3959808043)) (node (lf 13893198023) (lf 1135030264822464608) (lf 13893198023) (lf 13893198023)) (node (lf 1657395039200706664) (lf 9002749773083725561864) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 614411) (lf 1116982327987077144) (lf 9003074085033454960744) (lf 614411)) (node (lf 33538930286629) (lf 927837185984806940) (lf 33538930286629) (lf 33538930286629)) (node (lf 991319) (lf 860280997248581652) (lf 991319) (lf 991319)) (node (lf 136905775554745) (lf 6936804515414115024916) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10201768082) (lf 109964250579008) (lf 10201768082) (lf 10201768082)) (node (lf 138001394393243) (lf 1117024657037197340) (lf 138001394393243) (lf 138001394393243)) (node (lf 1827023) (lf 882798991828877354) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7231952429390097743908) (lf 2023615) (lf 2023615))) (node (node (lf 1269903) (lf 837748699420852240) (lf 1269903) (lf 1269903)) (node (lf 1663171) (lf 900825490804703286) (lf 1663171) (lf 1663171)) (node (lf 1621361843598311524) (lf 1099000917779185732) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162419) (lf 8707691958588081111082) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 7453376421863937851452) (lf 1409359877)) (node (lf 499749) (lf 963853888912785432) (lf 499749) (lf 499749)) (node (lf 16175079569) (lf 1080987063388209228) (lf 16175079569) (lf 16175079569)) (node (lf 7852679219) (lf 7748479262460251439112) (lf 7852679219) (lf 7852679219))) (node (node (lf 3154255887) (lf 13086851100) (lf 3154255887) (lf 3154255887)) (node (lf 93696104730989123407855638) (lf 864793387331960860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357895706) (lf 1044940126843371540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 7453367392674450538516) (lf 16980599003) (lf 16980599003))) (node (node (lf 7896026202252887867526) (lf 119860190797914) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 33539064504349) (lf 8265069182209072152622) (lf 33539064504349) (lf 33539064504349)) (node (lf 1925315) (lf 882810542271004722) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 8117450188125295378468) (lf 17249050849) (lf 17249050849))) (node (node (lf 6509830161) (lf 900825488254566416) (lf 6509830161) (lf 6509830161)) (node (lf 127007486189767) (lf 864793388137316410) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 990902981514461258) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 9002839868166017318962) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1105927) (lf 89619861962768) (lf 9003074060844199149628) (lf 1105927)) (node (lf 1581231) (lf 864774696439644184) (lf 1581231) (lf 1581231)) (node (lf 680005) (lf 9150666047623862812768) (lf 680005) (lf 680005)) (node (lf 8389566517) (lf 6272631656766815633428) (lf 8389566517) (lf 8389566517))) (node (node (lf 9731956873) (lf 95668450787374) (lf 9731956873) (lf 9731956873)) (node (lf 35737953558581) (lf 1135012667535654940) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817037) (lf 891802892548751396) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067180221) (lf 9003001981259928535060) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 720660063086346376) (lf 1008926176385433690) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12886450362) (lf 105558217064500) (lf 12886450362) (lf 12886450362)) (node (lf 15906709733) (lf 1098983324787834936) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 8707908128071660404772) (lf 3211529) (lf 3211529))) (node (node (lf 1466531) (lf 963849490866470928) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 1117002671636545600) (lf 128106595131529) (lf 128106595131529)) (node (lf 8389501035) (lf 1099000918718709842) (lf 8389501035) (lf 8389501035)) (node (lf 3293515) (lf 8707755013380910923826) (lf 3293515) (lf 3293515)))) (node (node (node (lf 13745036271621) (lf 878301993096364056) (lf 9003056050843736145988) (lf 13745036271621)) (node (lf 133603213631667) (lf 1080947480969445400) (lf 133603213631667) (lf 133603213631667)) (node (lf 6241689621) (lf 891787499385962504) (lf 6241689621) (lf 6241689621)) (node (lf 16712130791) (lf 9002758786880050085908) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 107214598144054) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297241) (lf 963883575726948380) (lf 136901614297241) (lf 136901614297241)) (node (lf 8389369885) (lf 882796792805621798) (lf 8389369885) (lf 8389369885)) (node (lf 9335178535360133824700) (lf 7748398213060121411620) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4093878293) (lf 9150269686876188377104) (lf 4093878293) (lf 4093878293)) (node (lf 11806492703664705601592) (lf 113254932774964) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 6912794663) (lf 909834889686761540) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 8707709970787567370278) (lf 3490079) (lf 3490079))) (node (node (lf 11208532105) (lf 9150666003643397701648) (lf 11208532105) (lf 11208532105)) (node (lf 1053955576127045770) (lf 9150666030031676768320) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023)) (node (lf 3490145) (lf 8117414170323392626744) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 8707854095871248138296) (lf 1138823)) (node (lf 129205167022219) (lf 783709903146827800) (lf 129205167022219) (lf 129205167022219)) (node (lf 13893165199) (lf 963883575726948428) (lf 13893165199) (lf 13893165199)) (node (lf 16175194345) (lf 6936741458422261956616) (lf 16175194345) (lf 16175194345))) (node (node (lf 13624270987) (lf 95668450738204) (lf 13624270987) (lf 13624270987)) (node (lf 64325255864357) (lf 102258474123292) (lf 64325255864357) (lf 64325255864357)) (node (lf 8120885273) (lf 828743699524943892) (lf 8120885273) (lf 8120885273)) (node (lf 9445854497302812360888) (lf 8117396136133673811988) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1237015) (lf 963877535526600768) (lf 1237015) (lf 1237015)) (node (lf 138001260044443) (lf 109962840145966) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304993) (lf 945860936517435434) (lf 15101304993) (lf 15101304993)) (node (lf 8658067577) (lf 8707691955289546227748) (lf 8658067577) (lf 8658067577))) (node (node (lf 1564823) (lf 927820693310439440) (lf 1564823) (lf 1564823)) (node (lf 125357748953282) (lf 8855301946572114755638) (lf 125357748953282) (lf 125357748953282)) (node (lf 16712016103) (lf 1004418178912763974) (lf 16712016103) (lf 16712016103)) (node (lf 3424567) (lf 8707709972986590625834) (lf 3424567) (lf 3424567)))) (node (node (node (lf 303109) (lf 734170311808974864) (lf 7748542341442337062972) (lf 303109)) (node (lf 1433647) (lf 1134990677303001112) (lf 1433647) (lf 1433647)) (node (lf 131956429406352) (lf 1135043453861691468) (lf 131956429406352) (lf 131956429406352)) (node (lf 16443662547) (lf 9002857859474782650376) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956871) (lf 119857706909724) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669491) (lf 1008908577555300380) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139083) (lf 1062972117538930708) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 9002893894868871446548) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677893641) (lf 138551888470140) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860061) (lf 864791188308672564) (lf 68723570860061) (lf 68723570860061)) (node (lf 8929278100447367282850) (lf 1044940128856637490) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018049) (lf 7453376408669798318116) (lf 17249018049) (lf 17249018049))) (node (node (lf 15100813465) (lf 8265006115321614434320) (lf 15100813465) (lf 15100813465)) (node (lf 127008023109831) (lf 9150449853951027707962) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040960235) (lf 1044946171204460618) (lf 16040960235) (lf 16040960235)) (node (lf 3293509) (lf 8560136024794692288562) (lf 3293509) (lf 3293509)))) (node (node (node (lf 4765048839) (lf 963877532305375248) (lf 7748542345840383574084) (lf 4765048839)) (node (lf 1581201) (lf 8855301930079440338968) (lf 1581201) (lf 1581201)) (node (lf 7852499027) (lf 860277697908342792) (lf 7852499027) (lf 7852499027)) (node (lf 1135043461982863588) (lf 7231862348601457147924) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1204243) (lf 95668450983982) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 119860189937692) (lf 66524816023607) (lf 66524816023607)) (node (lf 8389369947) (lf 990896932388569124) (lf 8389369947) (lf 8389369947)) (node (lf 141304224719037) (lf 6272640672762163413028) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 828750302635262088) (lf 1135030264486920288) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 16912982202) (lf 1008911876090232884) (lf 16912982202) (lf 16912982202)) (node (lf 16443613413) (lf 891817742196850748) (lf 16443613413) (lf 16443613413)) (node (lf 3375377) (lf 6936741474914936373286) (lf 3375377) (lf 3375377))) (node (node (lf 10773348927598900822020) (lf 1134986279256686608) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 50033081294923) (lf 1080969471202000960) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584194637) (lf 1062972122370768988) (lf 7584194637) (lf 7584194637)) (node (lf 3490127) (lf 9002920932959310135346) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1188963496839159812) (lf 109964250251288) (lf 8707908146763358076998) (lf 1188963496839159812)) (node (lf 1089973376418857106) (lf 8265105198911463276568) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5839151175) (lf 1004418174752014344) (lf 5839151175) (lf 5839151175)) (node (lf 16577880247) (lf 7231889370199221420052) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 1080963977066709046) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622809) (lf 1117005965339246620) (lf 16711622809) (lf 16711622809)) (node (lf 15034196186) (lf 945860936248999974) (lf 15034196186) (lf 15034196186)) (node (lf 1056863) (lf 9002776810074652622884) (lf 1056863) (lf 1056863))) (node (node (lf 270351) (lf 864770297587531792) (lf 270351) (lf 270351)) (node (lf 12953559225) (lf 131948912148532) (lf 12953559225) (lf 12953559225)) (node (lf 16040911047) (lf 945863680263340100) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 8117459196424061763622) (lf 3260709) (lf 3260709))) (node (node (lf 12416508041) (lf 819738698689249304) (lf 12416508041) (lf 12416508041)) (node (lf 59928551710789) (lf 119860189937740) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175194343) (lf 7748299118475156291592) (lf 16175194343) (lf 16175194343)) (node (lf 3195235) (lf 7453367412465659838520) (lf 3195235) (lf 3195235))))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 9003074058645175894072) (lf 1204363)) (node (lf 1053944578863022218) (lf 9150368770466037219352) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15101190345) (lf 1135020364117164108) (lf 15101190345) (lf 15101190345)) (node (lf 17248952557) (lf 8707664918298619166728) (lf 17248952557) (lf 17248952557))) (node (node (lf 909820593553129611) (lf 107214866432028) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 64325524299797) (lf 113254932578332) (lf 64325524299797) (lf 64325524299797)) (node (lf 8120967193) (lf 891817739512496148) (lf 8120967193) (lf 8120967193)) (node (lf 1153058410180968632) (lf 7231970434992514236436) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10268893319) (lf 1135012670153392192) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150619963546) (lf 7084369475098456277038) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925349) (lf 1044928579018416170) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 7453331372673524531236) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214830105) (lf 1080943082922737680) (lf 2214830105) (lf 2214830105)) (node (lf 125357547602052) (lf 1117002670965456950) (lf 125357547602052) (lf 125357547602052)) (node (lf 16712016101) (lf 1044943972181205062) (lf 16712016101) (lf 16712016101)) (node (lf 3391803) (lf 8707854088174666743850) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630814725) (lf 783715955024183312) (lf 9002920938456868274236) (lf 4630814725)) (node (lf 11745452175) (lf 7896026202248525037592) (lf 11745452175) (lf 11745452175)) (node (lf 133605361377491) (lf 8265123242996786741326) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 9002893888271801679880) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 131948911812636) (lf 11745222791) (lf 11745222791)) (node (lf 135801968418983) (lf 109964048203804) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 860280998322323492) (lf 138003407855771) (lf 138003407855771)) (node (lf 68726792364093) (lf 8117477200926966628372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 123156241842252) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 4362575901) (lf 1008906378532012084) (lf 4362575901) (lf 4362575901)) (node (lf 7047258181) (lf 882810542673657912) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 8560199067492894195748) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453030032) (lf 109960827076624) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8486466154191170060422) (lf 963872580610654266) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943819) (lf 1098989367538212938) (lf 16040943819) (lf 16040943819)) (node (lf 3227975) (lf 7453367409167124955186) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355786375) (lf 1080953530431176720) (lf 9002920942854914785348) (lf 13355786375)) (node (lf 1466419) (lf 927851484602286104) (lf 1466419) (lf 1466419)) (node (lf 7852417045) (lf 860288693024784392) (lf 7852417045) (lf 7852417045)) (node (lf 138554908754148) (lf 8560027921910960783380) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 5570207763) (lf 13423370292) (lf 5570207763) (lf 5570207763)) (node (lf 66524279119897) (lf 138551887888412) (lf 66524279119897) (lf 66524279119897)) (node (lf 6510321741) (lf 1062954526426628132) (lf 6510321741) (lf 6510321741)) (node (lf 139104664527069) (lf 7231871364596804927524) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 6107389979) (lf 684626310076760080) (lf 6107389979) (lf 6107389979)) (node (lf 516151) (lf 13422395444) (lf 516151) (lf 516151)) (node (lf 16443547813) (lf 990896933999181884) (lf 16443547813) (lf 16443547813)) (node (lf 3293461) (lf 8707664934791293583398) (lf 3293461) (lf 3293461))) (node (node (lf 10847144907794593103878) (lf 8043744265628499492880) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291179273090748661770) (lf 8265105220901695832128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091621) (lf 1062977068226936936) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391835) (lf 8560280139982768406578) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10268778629) (lf 927848735823216664) (lf 8707854105766852788298) (lf 10268778629)) (node (lf 31339638579221) (lf 8855446045267516456984) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116164759) (lf 1044909887320743944) (lf 135804116164759) (lf 135804116164759)) (node (lf 9150697582724241866934) (lf 6936777493816350752788) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 864793393975787578) (lf 29139004497941) (lf 29139004497941)) (node (lf 32439015923739) (lf 1117010363385823260) (lf 32439015923739) (lf 32439015923739)) (node (lf 16913268957) (lf 1044940128051331110) (lf 16913268957) (lf 16913268957)) (node (lf 2105595) (lf 7305712384087305895972) (lf 2105595) (lf 2105595))) (node (node (lf 778267) (lf 981863889643995152) (lf 778267) (lf 778267)) (node (lf 12953526433) (lf 1008923970718318644) (lf 12953526433) (lf 12953526433)) (node (lf 15503777959) (lf 1044942878508122180) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 6936777505910978658346) (lf 3260711) (lf 3260711))) (node (node (lf 1908901) (lf 927825091356753944) (lf 1908901) (lf 1908901)) (node (lf 7315497035) (lf 138551887888460) (lf 7315497035) (lf 7315497035)) (node (lf 16040911055) (lf 6567779555349635563528) (lf 16040911055) (lf 16040911055)) (node (lf 3211625) (lf 8707746009480191049784) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 1597587) (lf 3539325) (lf 8117450201319434911804) (lf 1597587)) (node (lf 7315218469) (lf 864774695634239512) (lf 7315218469) (lf 7315218469)) (node (lf 15101190289) (lf 1117010363385823308) (lf 15101190289) (lf 15101190289)) (node (lf 1974505) (lf 7748461248061741924360) (lf 1974505) (lf 1974505))) (node (node (lf 5167620113) (lf 13423370268) (lf 5167620113) (lf 5167620113)) (node (lf 1499191) (lf 138546787024924) (lf 1499191) (lf 1499191)) (node (lf 67626206978123) (lf 945837291984273428) (lf 67626206978123) (lf 67626206978123)) (node (lf 8255332443) (lf 8117414150532183326740) (lf 8255332443) (lf 8255332443))) (node (node (lf 14429642899) (lf 13422395459) (lf 14429642899) (lf 14429642899)) (node (lf 4362575931) (lf 9150449847353957941294) (lf 4362575931) (lf 4362575931)) (node (lf 1925351) (lf 1098971775352168490) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 8707709969688055742500) (lf 8657969217) (lf 8657969217))) (node (node (lf 2214797329) (lf 7896026197850478526480) (lf 2214797329) (lf 2214797329)) (node (lf 12027736546106338197510) (lf 9150548930943806783542) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175145161) (lf 1098987173548294214) (lf 16175145161) (lf 16175145161)) (node (lf 3408193) (lf 6936804531906789441586) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074183301) (lf 864780748316999696) (lf 8707854098070271393852) (lf 11074183301)) (node (lf 96218744414351) (lf 9297978751853001097240) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089988771729391762) (lf 9150593984532266614870) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 68727329415221) (lf 8707854069482969071624) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1187857) (lf 136350381572124) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925142) (lf 981890277923356700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 860290893927120932) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139105067245805) (lf 8560235087493820203028) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 88520954912905) (lf 138551552344140) (lf 88520954912905) (lf 88520954912905)) (node (lf 8389107765) (lf 109963645501492) (lf 8389107765) (lf 8389107765)) (node (lf 7315693605) (lf 990896933730746424) (lf 7315693605) (lf 7315693605)) (node (lf 3293443) (lf 8707809048879858073636) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 1008916277358231568) (lf 417827) (lf 417827)) (node (lf 15638012103) (lf 109964048302144) (lf 15638012103) (lf 15638012103)) (node (lf 15772246187) (lf 1044957723190165586) (lf 15772246187) (lf 15772246187)) (node (lf 3162443) (lf 9002893911361545863218) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13355901063) (lf 1135014318145765392) (lf 8560280149878373056580) (lf 13355901063)) (node (lf 32439150206995) (lf 1117002668952191000) (lf 32439150206995) (lf 32439150206995)) (node (lf 958533) (lf 882810539452432392) (lf 958533) (lf 958533)) (node (lf 8121147447) (lf 6789149498030877360148) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 131952334995508) (lf 10403094675) (lf 10403094675)) (node (lf 106115288719513) (lf 123151745384476) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332555702301) (lf 860285396503117862) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872513900345131228) (lf 6789167521225479897124) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111115) (lf 684626313297985552) (lf 14698111115) (lf 14698111115)) (node (lf 1564855) (lf 123158724870196) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1098983325056270396) (lf 7047274567) (lf 7047274567)) (node (lf 3522845) (lf 8707691956389057855526) (lf 3522845) (lf 3522845))) (node (node (lf 12282290311) (lf 8265123208911926280208) (lf 12282290311) (lf 12282290311)) (node (lf 120410416439435) (lf 8265123235300205346880) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554573168874) (lf 1099005867393450088) (lf 138554573168874) (lf 138554573168874)) (node (lf 3375457) (lf 9003056040948131495986) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13490135177) (lf 1008895936929988632) (lf 9003056058540317540434) (lf 13490135177)) (node (lf 64325524299827) (lf 9298239960631389061144) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 1098953083654496264) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121131065) (lf 7748434233061047418900) (lf 8121131065) (lf 8121131065))) (node (node (lf 3557007381) (lf 1008913531397734458) (lf 3557007381) (lf 3557007381)) (node (lf 103916399648923) (lf 1135026961187029020) (lf 103916399648923) (lf 103916399648923)) (node (lf 778319) (lf 860285396771553322) (lf 778319) (lf 778319)) (node (lf 2056439) (lf 8560090981101837107236) (lf 2056439) (lf 2056439))) (node (node (lf 1319055) (lf 1134986279256293392) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 1135030259721961524) (lf 614467) (lf 614467)) (node (lf 66528037642341) (lf 1062957271447494724) (lf 66528037642341) (lf 66528037642341)) (node (lf 3440943) (lf 6936804527508742930474) (lf 3440943) (lf 3440943))) (node (node (lf 1908921) (lf 1080947480969052184) (lf 1908921) (lf 1908921)) (node (lf 7315628109) (lf 1117010368754810966) (lf 7315628109) (lf 7315628109)) (node (lf 1974385) (lf 7453223270889304653832) (lf 1974385) (lf 1974385)) (node (lf 3375473) (lf 8117477220718175928376) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p31592 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3cf61ae8f3ca2970e248a5511b834e446a876c72121d9443e31d910ea1d30d5487450dd86fa43721c9c383072543161ae90c4848b0d8412244158a0e1052108c1c5042108560e282148427071410944b98a0612e21c7c383071d0fae1c383ea87cb0e1c1f243e3870e0f8a32cc1c70cb10af61af82bc85830d7c16042c386be0b0a21dc38908750c661ae831886270d74189431186ba0c420f1c1c303c5085e0e28216a14702348514269838e09a2136c1c704d9110e1c48442887b0e2421e43b7870a0eda241c50509051206282848088ff141423f42bb86be0aea15fc35f057d09c60e3827084d7071c135426f838e09ba10cc1c504310ee61c283b8876b0e141da43b1870a0ec21d9c38507650f9e1c383e687d30e1c1f444418712110223dc50508f511f6282847c86f30d6c1bc45118a021442260c503098112f628184bc8977140c25d44bf8a0612fa8b7c38522dd45b6173916ca2930e248a45139838a44e2866c5052199438e0e390e2a1a30d7c868517b808242b28bcc5490ca11d6640787589e9b3d7c1128f4c8ec31d840bc478f901e1e3a8bbc237011a08528bac1af029945ce0af810ca2e3015403083caa2df01842bb83b8816f02dc0598020a2db0d7c3358119057d45ae224846308be3aa221fc389087d455608d9154a2d3066c190815302d5459e22b9058815b057c0568194a2cb06743f5816b0ebf1ea43af5163845a05aa8b0c1570d4210cc252515f8d520c4a72ace551e4a393c2288f26872b00f41ca4a6f892a12442438a6e8bdb17bc2f6852ea2bb0d7c08c82baa2b708d410951599d5e112c82e51579d8e418c22a907c975f1be437f86de887f18ec21f4ab3975e2b1418f8ab2a2ab141433883ab0901454e0d78148887f03b421f51518796101c1dc44a382aa10cc251514f8a0206bc3938510862b0d7418a514d835e14421cbc043072d452e0718440a293140c282843a8ae315d42b8870c975f0cac19b8baea28f0e24071843e9e7b1aa418a4e559e7a394c2268e549e7b119c22a8f3ca1cf1c9487351458e520de28a1c389087d45062af804d0b0e44fe03590c18ff21d263ee87488ef743043bd513d814e08ca18bc35d062d44ee1ae86a9062d44e62df8095042d07460e0855703a144de29b85868bf317e42fa852ea26b0f2c20683b8967726dc04e8ac8965f123c2468c04945b280404e8966943728c450d8a2d165e0b6459d4a2d859a0b445a94a1b946228b450d82cf143d44ce01f8102a2631bfc37b8694a25f046c23f506187ea0fc4830512d82f606140a347af8fba1eba895c17b030a05323abc7dd0ead187630e860f0e1944a636d8652a24f03fc0b5512586b61ccc0da8378a2471ca437251218bd20d640538230a23f206440d8800a23b17a42e68602a23713e438e850aa23343ec391870ca22f0e1428385050771445609a812f1d11444e122808f01760f9a3c3c8130f0d44462e685cf1855053e0a785430a7e41a20a7cf2b0a763cb20a5c14b02fa053a887c0ed08850a9e1ab82a6a21b1d1c3d650ed86a643b2885c02b071944261c2805b01760ee2883c8230ef51d6e40d875aa20b06b4881c11b0299440638e84f90bce101487fc60521fb43043e450fb8d4a1a8c29750f98b6e17f287bc5bb07ce0f8c00c86ab0a5d43d60aa84a6a1e7151c2d985dca1e313e40d490ed0a1643be3d287e78fd21f9a876c1a906d943ae08c81ad05be0532874c6a102ae0be2873c5ed0e194396281835d0d661c321c9c0410725438e31d80ed04d94386315852f0cce195286fc539039d43762b3804f0741436e0d5814ca1b301a440ac76d0e8f20543a346978d521c32349c6970df21a4a86bc7250dbd435639c87aaa1a70c0c0ca50d18cea049415f47bf8f7e204c3d550cf827e04e40ca50cd8cea049423f50cb8d0a1a24386410d8d4e12f2083c10d0012041a863c387218d432686481410205432606e81950276040a863c5bf012a0f9a862c6b10625037606f80dd032942f623c86768eeb42f43ba46e98a0e17ec20a439187060e42373c6e70dee1ba27ffc1c71ffd430e3bc87bb8fba1eea860c8230ffd1ece40987be8e731ce43d950bf8f6642f640987f4a177005c08550b98aa20e5a85bc7b50f8142d608d81948fef157c1cf473d8e7a1fda3dac73d0f6942ce2ac90a8a1630e0c1ca50af87060e5a856c3830aaa0e5a3e3c0e102151d063a087c6a157204c3ba50a983820742853c5610b0d4296071810a97231f943a8c8050ea1178e08f81230041177e2f185170bbd0486090811d004128f608b811500410dae1a9836a8cb3038413646538cb214643294a31947a2e4416b82cb14612e4651e8b910592294251ec2d5058e0b4c51e50a3838608fc1084a73892612442428a7297530cc41928bab098a2ea2850c44508b23fc27ffc0e10c6209b27f7cfef1fe60fc47ff4fef87ea0fec7f7509f94d230a42468c1ea007427c80183fd1fdd427e1fb83f11fed42761fe901aa1371194226900aa07f0ff41fd903ea12f0aac17850958386148413381e2a127425484990971e4209d47d950998d0204d45345095a12a0a2c13982871e05425e13c828f1de5424e8499095a12a09fc14a8ef0a12b3c4413d8fa6a1273c147cf82831fd9424602c805d0329423e17181190295423622384591d79422e012802d005e3792844c1a906d1) (ReplayFast.packedGroup 6 0x3384926824d0d0233dc2a486550c5e111c677524d831e06040a686fd0e0e080434a524999c20d7c1ad8a1b249a1684924524f81c60422926c35f06b6338450d924b8dfa1c1c34a524986be0d6c923cb3114420b345a2524581960202921c6fd0e0e1a42920c35d06be09ac87191f30c6233bc642845719f548ee1e3923aa47f1b641a4523da16248ec0208144a477152c1ca52398c5e452a91bc5e90c0548d63d388208c6b18e431a52338d3a1aea8f1c57b23c60f2a918c5b50bb1471e05591c6a36b046c0a350f589921a6c389819d236a0d0487a481580d620540e7522f82c21acc25e522d8e5a1a428c5d18b06d948ae33982c28cc7198c08982a8a453179c30152279c4204bc749522585a2044432f82a8a223444462485d3184d488e91190130cfe421a911c67b0d02405a597ca5b165e2ff2910c49114bd487e2e686bca43b0494241521b8d3643da83bd07717fe125c52c50778916123452f5051903241441fe9076a433125c84f40e781d6039c0ca52178b9e29fa90ac3c52225476684a91d8a427076c122518983521e748c451eb822647aa908c2fb06d61e5c3cf51c5a38a0e32907c5b5042948360d49188a4170b1c4d152098c621952903c1a522421c7c883879d06d948160aa84d1224d480e0c39177062d480635091e0a3ab1fbc8ea51ff809607628fec5bd042d47ee07b819702d547e60ce91b4a3ef1a6c35d51f5823a0aea3e6c7cd0fc947ce0708268a3e3049424051ef8236120287ad0f50d7143de38990f6a3db0e241c384baa3c3081c89091e105f547ae33182a6a3d3004408151e78ec61f428f2c1130cc61fc28f1c06501891e663ae8798a3c31e5c3be51df8096158487844a582aa12928eec73d0a2547162c391ab8e7a1eb28c3c35d2389444e01e8390970315cc1db4b7d8a2e149432a4b7184a6177a5b1c03b16a7154c8544b13a226209254ec5490ca926663eb87e0884b1d743d2424d933209342128b62849b26648d58b7d133209340d4824f16a509365b88b8116fa2a741268b5309be461a126c999153a1c7426f850b0fca200c1268b130bd2173c30151db8c5e451a8ecc2b504d9475e3eb87caa3ab1ffc30151d38e6614428e8c5550ca947061cc84048f0b17a43e887c90f0a1ffc8e051cf8bd21f7c3f29107100647068e09120a39b1be437f86e4a39719b438651c9879e471e2f58402a38b1ab418a86358c6a1c328e1c5eb046147061128602a37f00fc85451bd8b0e1cf43b651bb8d620c5a8dcc6a709d61b928dbc187227526664cc8a9d013e2dc28c3c337230d46d627087130a1546ce08690e31e7946c62da8212a16b141485a51af8e2a0dac35d880b0f3d46b610382faa357108c5b151a98352461a8d3c6a1079e129a8d2c0ab0809468e35984c0a343046415f51858bce46128cfc51904d9207e8b08602903b172c38884e902aa1a6c1e786bb103a129a3b0c75b0ec11d7e3af881ea33b099415d519b82fe06340a3519982320b0287bd0f70a15465e2a8838ea32b179c20151938aee0eda40ec79b1039456634e88250bd2081c3ff91070f2a4564118519182c21acc25f46078e0a1202300c6070dda18028c7c19b231b1c7c1b5518b8ea61e928c4c72106d5461e390836b21df43bc28551858152100a8c1c8030c09460635384bea2c31e9c404515b8e6e1eaa8acc17505f54546285913d8fce201a88ec5eb0465444e88f86baa21706340a650f78d7643d640587e09723446c5c880c48ecf1ebc3b3405380a2014c0ca50f18e7e1d9a3f8c1790fe11d563aa8808a1cf0e9424050df81520312844c0ed0c7609ba830c0050022042a415c38722a120a61c39112904f45ac8ac44a389f6128a412c7112239208e1a990f0815b140c056481b89f6458240cc3f720c1204e35290e6901f070c8ad480d86b244f2402c37b22151fde27d90f48fd30df43fb47dd8372437a3ecc38721ed0db61a9836c84630d6411843db86fe0f6a285c4f90a150e6e1be839a87430df41d042a986ae0aa20ecc1bb03b1075e0dd81d684670d6411943d786fe0f5a152c3570549073e0dc81ce84c706fc13147a986a642221b4c35306d10d9e1a9836686cb0d4c1b2438d86f60e321cec37d07390e7e1be839e87470df41d144a789f6129a201c4ff08051d8e3d487628f4f1ea43d347918f521e423c2c7a90f091d563d4875482f31fa40bc475d8fd21d723e7c7e90f9d1e6e3f487d88ea71fa43a940038f36000a3b9c79b0ee51d363cd874c8e971e6c3a5473f8fba1cfa401c80510051f3640287cc8f0320143c0478b901e1e2a405c81b10311f5e40d87d68f2f206c3cb47ef90461fba3e4c8230f911e5641187948f1b208c3c647fd8ffa202a3e9c7fd0fa51e4e3fe87928f8720343e147ed90261fb239bc8130e6d1bd641386f4904320ac37a47f3904a1bd23f8c8290de91fbe41086f48a271fbc28947ed8fda144a3b4c7f30a251d9e3f8851282f31d9c0bc47658eca05e23b1c76902f11d0e3b1817880071d0c001473f8e7e000a39dc73b00051cde39b8002a2ff101c1f5517d808242ba17cc35505f10bee1aa82fa894b13ec252440589fe10121eac37f07a90f661bf83d8a11b11848465177838a45da85cc383217145ce2819172a2bf0d748af439587060e52086c503021945161ad9144a29b14048a6439787060e5a897c505225d)) (q (ReplayFast.packedGroup 6 0x348a698ccc10506349a687c76d0e7a49521cbc3971a1d34ae026812d00d5343e1ae8361192e32ec6988d2b0a3e087c6874d2b86ba0d7c1b081e3001e087c6954c9786ba0d7c1b0826b04d21484646c01103c50e5e1cb8d7719aa375c0f58c75006e32346d683ef100a1ec43b981e9039e09d46a14c8d9896087c68a4397872e323464b4d2983d6317a646cc8d03d631ea646cd29191a07ac6344c8d989607ac6464d29879a34a2632d26f06be0d842ae855f03c601546324d298e060d74385835f06c234a428f85c103c6003c1084d898ee21ebc1c64d2f83d63192694c35d06c2087c10981eb18a9325e1cb81eb189d0e5e937835d06b60e5c6b08cc51b3600dc64b8d8907de0e343d887730fba09ec1a38d4e992f49bc625821f1a150e5e1cb8cc119ae00ac2af804d192e1fe42c383fd071a1eac3d887390e960e84247806a992f00ac2af804d0f761d241d0848900d50e5e2af804d0052325c1cb835d06b61f7413d8d1d868e352a64bcd1d192e201268ec0290abe01341b0835b0f621eb43a5873d00d2161405f85ff04a9325e1fe80290abe013464b87710eda1d2439e8c9d80d612542c34c9786ba0d6c3ee827b068e3572648c3f11b61312e1ae83610fd316fc04a8218872f1dac3b8876d0e721d2439e83a100d6123c2c3437d820249bc1ae835f06c20e5c28a85310a2e14642ac854b0aaa15440f18047001e004402a821919220df466d8de1043e34721bec35d06be09c41b0821906fa32ec67f821f1a610df61ae835f04e2063c37e8707037e189c240868d22861fa41be84491b150df633d835d06c208642af8c4b0b0e32dc1be87f48fd311246dd437d8abe0df439c87ed0fd216b42d4840107ce36c2648cc7b189e323610f8c5498db47742c34c4b8abe161c3fd877306be0d6c01491410fba04a409a828325090e5e08083970e0e49bc0c7848106be0d8485780050012010401e81e3189614848a1844b18d9321e84f8c1b2432298a5ccc5ad07ad0e5e6438101072e2e62520ca6910e349fc5ce4397a2fa0e5c1c783c324de29044388ce1191a04bc6488ce10896362a648cce106ba0d7c2378dbb19da370a646cc9d08de325a438c871148300a40138c8090e349bc1c783c300ca3234694846f08da21c46538c810a72283c09a81e91921283e243914090e301341be835d06be0d841ad812f148e29045078a3510e201ac3a3876d250e34bc06a873b040e020c1088d14a50f49dc9438cdb199218bc8a19289801242ba943c35f06b614e43ee914105aa096433c928585e2348a694cc97198a34a4097828114454a0e3b581cea13f11b484f848b091e2992940c51f07cd49fe16682d117a149f60f18005215d2e660808065191a0d741af8361173242bc002800903c614841384c8d831e06048be814697330d7c6438707020249bc0c7848117320d745db8a63025e42bc0208c8d04b22da2643cc87020146f629c91bd0fb9370e026806b0e8a1ce42af9277074211bc6e1527b891e125c4ec527993ba259c24689e2a4ef14d433d9140a4eb13fc0558178a4e71ed439d527192b60b3c4ae4d2b842233fa687c21319fd321e937835d06be0d841cb90af000a001c0048023008200f40f1851f0a42157410c8707031e12049388c8706fa343c0428d2b043a313a687d1430896343a938cd0b043a3312643cc81043a321a695c04d06ba0d7c1388d2b196e32ec0de80d50e6e04bc3a2806a9a5701341ae835f04e206e493887390e6e0e8406b80d508da450c69552718e8a0284034526f86be0d84936c57700c2078a6a3cd470d0219fc6ed4d479a8619ec6a3526b8a3e003c0f15269826a01aa933c54b22f9499620390c68737157c1cd526380ae0eda920c08b0b5a0f6291ec6150bbd33ee2aa8cf9878a0e5267bcb1705a2282a679c3c3071d33be317864e99c7152c1c74ce186ba0d7c66fc0ed0c7609c265ac5b30bb132165f382d1171d314e30f82548d6b0d741b091b082031ad46428ce519c6337c0808cb5031e0d740c0835b03ea07cc629814519c204b450f831f1439337e1ae835f052e09f467d8cdf19db18c41354a8f866e0c7c54746b5820232d401f86b516a633e235acced19f60d7c1ae91f319be1c0c37e835b0b86339467186e104fe1ad45a1cb55153e0c845a14ced820232d4675c03f03a104069208cdf020209ec6718ce586ba0d6c1a34101a47a07fc08047578c5e2a72080ccf70a72040467280370fba1dc43d7838d08c2111c22c845f190a33bc6798cfb0c5e452c25483f119d9040691e8757020233dc29c923d06be0d6c01487dd0ee21db43a4873d19d619e4178812924c533ae2c3855f19d5498e035804d19d70eec675526195222a3c1918a9ea4bf0d741ad8348a49319e4178475783fa314a080d23d06b60d7c08082f1071e1bf438385550d19040667b923d02520bbc126924918a600a43ee87710eae497c67d85550ca61954858862f008233bc64280d70202059c0b48ce30db633ca92fccf705de497633d824ca4af157c926c04d074149261ca85550cf633ea91ec1c919c249249268ce524ae093491e8cf7040619f403f8cfb24b715541ca523d831e060491e925980fe053292bd24b0b4248f62a5818f030248f292ac55f226d494e1b0835b04a949369269248a4a315b41db524d99c21bf4383924d19f61a4433f824ca49b) (ReplayFast.packedGroup 6 0x59406180a4a573141428385610abe33a48b78d649b47128424f87f099fb14142838cfd22de368a6dfcca11b7d4a1663992d51b2536fe9548db9089237526d2c6d91ab13286650917b1b4a33ac669822b043a089c6e78d131af635626d2cda508b236fa6efc6d92509372e280850309a2136c6114dbf87ea4a9c28085031ae2127461184db15b936966b58dab254e11346d24ca1994a4a9c2228ca09b3303841374d7b8b6a153c36c861b0bb532ae2ab803b215131e66e58dbf1af631e48bd8caa98f3372c6df8d7b0aaa31e46cc4dbf9b964a9c2238dbe873f013c2b3839e98f333e40978c78885710ac12984289b97377c6e584631955372e6ef92a9089236fa6cccd991af64ad46e592b9089a36fa95cd2b51b9636646bd92a908ce32aa959c517042d3666280850309de4acc6df8d991bbe113c6e552b3a5524aec0c885050306140c21e91490012146485883c5028d3666959855525764ae40c8818308de366496a814700824b2296ac5050a0e015c1de83b2a5a715448be52d186de0d42967c5030a0e0fae04a85bf07d54b3607092cb8c6209ba964c3bb21614aee95a92baa58f140c28383e507c6001c28b90aea58b0bf41a452c38a0a140c88752c185fa0d1a95fc0e102114af63188656a577372c2808503020e32ac0b489fd098a27ea8e1c0ab23854ae628085050a064ad46e592b91876133460d52b99b96141428192b789ae131460c52b58a061404277513da27a142a959d2a71b7d4ac638f85e7034a4abe8c1836ca27b44f430252ad8e3e0d9a8c1d1830f454aae2478b76a553141428192a4a54f18bc8a452a581c610f2887c389221d4a8e2a991bea543140c283929f8b660f8a94ec05707654a6e3598161062d464e0309192a5331cac34a46978e4a1a5a94bc2e305814a568d58584a4f714dc6985279a4f649e2949c04f03ad384e10e8e12a5234a4414182851bc94a466f382991bed4a3e2b683b4a51b149410b528b85fa44e2943c6a709714a162da85e0a4ff16d42ee520f846a483a937c61b0bb949ae2d983e6a4bf16fc1f4525d808601042aa8551089649742248ecca4bb08ac2248e5aa4ab08d410a524b8ac2012c0eb43d7810e169c1eb52498abe01341cf4ee5844a3b92922c6a90dc148fe2b091fea43b157c2c352198456381a1ebc3f707ad47a61fe838ca3bb19d490e4de18a2e145420383b5001e0f9a6edc62f1ba312a48a54dc38dae36ee2a786569b5b04bc0354d9f8a9e16cc2f04d958a2e1952408c7a71021362638d836c999f145c6674d618c2a17726abc3bf0b4533fe2a38cfe9aab0d741af8cec9a9f0d741af91f29a970b3c16c8a069a8f187c2d14d3f801200449224d3d80d243042c24d318d02161a697c0250062317a694c55f0b09348e85b83d69a1f18bc8a141019b12073a02ac10103da0152670cb8705a22f1a664c525043132ee65d8ce11991342e04280871a0a312c6b34cff8c26168a02ac10103ca015266ac02b0f621eb43a5873d00d60b4489b4ca78cf2286a64bc35d06be0d84640c21324d608421bec74918c901561be8055190214e429b8cc0990335dc2a28cd480ab0df402a810098fb147c2ec4c698a9e348a406c5250bb11dae28a851f0bb9188e91b877b10190e5e2a786d70c9d07be254843a80ab0e5c64b86fd0e0e0154311876b18d21a54660818f030207bc6ab814698d30e5c02a8c971982188c9378c6903de355c6278c81079604bc5104c69872e015464b862324961dae64b824d0a9e330466a876b1902355c3408cbc8ed7115432a862f1991188e66a8cdb18d2497202ac397192e49bc37e870700aa188c6ca8d9f0d1a4972311c6230ed6117c6ed4c698dfa1c1c0f4868e8ed71dac0f78c690cf231d601b8d0f039d31a601b835f06b60bc41268129039e1dc43a48c650cf631f2632c04d00d51dae37e87070d1e351c12646238dfa1c1c6bb8d831a96317c0f78d370d1e0f4633e824c80ab0e5c64b926f1a52118402a42f5806604b440a4055872e325c9378d5500aa019417a83d1194e063c383848107962d6c23791db1b750f4602680370a9e0d7c1ad8d31039e1b5c3b8876d0e921cf40359255025219e41788655143618bc69f844d1a790bd6032863d19fe325c93786b51a1649bc17a8d8b1a9d0bd61ae82f507962cfa02ad26f07a2015469743d183d631d202acd5518ca00dc1bd854f03721c0c0c4835f06c2073c3b587710eda1ce43d7873d071a495433c86530caa1b5c29086230a4a18bc0f187ed097a011c0078055073e0fa41e88c689aab49bc694cd611aee34a46a5c55f06be0d6c014804d039e1dc43b687490e7a01ac2c381290cf2286c1788d369a63157c2a781cf0eda1cf42c285870bfe19e4691c5d9199f14943284c97992e333c6608d271a6209ec14082751b06352c6498d370a9e1b646d64ccf992e348c65d8d5519b609fc65f925f0dba11946674db1825249226aacd23192e32ec6aa8cbd1aae320413e8cbf1b171b6492f4d578a9e36b436b8459199d35561ae835b04f209cc66d923f197d348e6918cff04f6362c2a78d5724be35526d6c35f06c2195c329852103c60bbc6cdc00523d1355622386570c5e35526abc6d90dae11646ab4d8b86ba0d6c6af834b0dba11646e84d438db2195a67fcc971a660d741ad86b519fe086c91f8d249a47325c141828f03d2))) (q (q (ReplayFast.packedGroup 6 0x1400380bca72703a417f8268a72316e410a538f812206529c6c00521514e2e4fe80ff14514e262498c0496170b4458553878b72084a9c2c5cd0b9e2dca9c1c35106294e060e382c2a6ff0ccc902537d8f9e1e929bdc07b02320b8c86d5379a53613ba9bbc5210a4a17f28d3c4ff234e1a843f9537585a6093297dc31325f60c52996c15d04291d0e9968742a6e34dc4161416b89ce05aa9b9c153064e449a9b8c18506314dbe2d785daa6db070c0e382bc8fe71f5c3f9536b8ad2168a9b4c5af0bb946ae2fb91aaa6cf04949b391dca06b40d41f890229d833b042238eaca6cf18ec161536585de1bec382935ca6c711fc23d812307694d861c4838508f54d7e0e383890c7614ba9aec5a10d294d6e2f18480a6b318bc32a5357833a25ba9a3c481268e11ea8ebc08d04293036606864516c930be617864516e51d7e8d391d7239105ae35c875f02d54d56323824c8d7b138c32386bca6a70bf41095351802e004405e534f824a0b0a9a6c0f901f62a6a9a5c6fb0e0a1a328b2d1650a154b7e170868ea5734ae496f934b1e914c76026925719b201a2948d29126394d2e14282991dfd4c5e1a2826ea5274c5c9495349892a30225d1c2d9059a2e8a9a3c11f08814d1608892e88e771d1c39d50ef897e12e40ad91428f531c8487787a8a5bf4ae472b4e51a5be39429a1c4eb097d4d0619e8ac2a67f01349888d28a67b1c2c384870505860c240ca533b874a17f271cce4107ee38e21d1c56707454ce60b0815908814cde09282c0a66b004404052938ace4a4a999d07907e2419298cc0e926314cc6688924aa65f039c2204e179be20a0470b529183924a446f982811c314cb63c792e89883311c53e848d18814cae4ce82cb13114ca6994932b12b20b2c4ad532b85a20b5c4c25329934609341648966a64f4c9c1268b3905a228aa993d32705ae0b2c51d532797460b2453e4be7949e0b5c5f34f33850a391a728cf331ca20a1477b4f399e560fc479c53258b9a2f4a5fbc5cd0b9e2fda98dd31b14fa124c6234a5194a2124c5f1532382c20c62886d10d00dd4c86025930ca63f158492587750b094c769488e06a63712542488a76a6330bfc1375221892648823f8c65f02221fc2768c2851da14c5e3bc87bb21b94c561fb8402a60b001c9825313804e37f234fc69f07b14c468608068a61f076c160530d805601a4985d10d10094c263d792f2a60f0ff41fb8f22a60b003c0405303a0d20fc483d530181ca09b297fc02b0096492c6888068a5fb015c1da5295a52a0e3297dc091042909061208212a38b14dc8e24dbf806236fa972c03123d1486e264921a8c4717a43114c758a6e31d217ac28d05e9476602e91d8a43f1c4490f5159865a4562414c361105129ce2b492e494df29bc5394ccd806633326a1c54f1a851a5e1ae8696a4f7158493d527586b249d28e4c0ab2391469e0ab91a6a5eb151497a52f9866e463a6e5c4e51b954a5e08c9296a5ef06bc88147a98e421ea297ac03707194bce29b8804a5e312a41f452ef807e042a976c0dd021547c633a91f0a5d715a42b5870ca5d3197c15347cd8a161f3420252e780be0eca972c5af0a8e14ba971c56f07694b8638587050a0a048c240805b80b606520ebc56103ad4b7e96f828305023aca96fce7b05323f2295cd2b91fbe0a6474052b985060a0476552ab8c6a09ba43dc5070162065243cc87910f614ba944c19b034a06844ab51d381f6280261fcc3f01fe03e450f4c3f93e203ec5484a7394e629e45398489187d0a6e12c829aa35717cc29748238e42208a8cfc5cd0e22180a8a4c0a90bce101288bc1b523a542ce04984b107d1371e37d87010dbd363e391868c9b0f0b3c1668a789ae310f428c928899e318c43284ccd851a073a637c2fd069d0e862bd81e7074231bc23084631b0d31be22583a1254e11846b843a1874214648a48555256a363a1d0ccf919e214142818d6507424a2421e43a18742112c63743a181e2422c1d0844b19990e860268d1b0a7204bc63291410e8a1ce424383a09b1f363c6ea84571b71363e23484511b8d34ae0138d2a9acb010c8594cf18af6079c231844b19e1350e36c85da99fb15ec0f34cf199fa4a9c6784d1b8abe15846a18d1b19f9350e2bd846303cd346e2af85610af64a9c678844b03cd33c6282850719e245bc6c74d11a1561d12684c04b0b0e1dd40eb4ce98a9e350a66cc74b0f792056014804b102932e665c92ab145132e62458497144d32be2a78654994303848cf91be991709b418c4c638c36177a0f3cca1254232bc0f38ca1259e089464541e7995e346c65092cf03ce089465c41e798f232bc2998ca1259e140c28392c7255233646888d09257235c40de85a90702144c3da83e507c6003c28f91171aca11bc1d090dd009a33a40f38c629a23328495492cf2356111c68851ab844a32ba66cd2a9259e46ac3128cd8a3574b3c1128d109a4346ac89b4cd999d608946904caf994232bc68d8cd90a06141c1f18517237d4b6e00b81029a37328496d92cf1a354b7612a81e90489346e115821d1a354b6e9508ca0a5b3153c36c92bca5af0a3c12652d58ac21612964c5b5042d4aee3188dc29b7f0fc41c64ca1a56a3282659c55900864b22650cca11b7e329422d8cb2a3cf2b8c2658c289b7f32846df92a9088a116c6e34165a3ce100a052c3fb0062) (ReplayFast.packedGroup 6 0x51ae2bb83b4a8d319c424051fd860a47f2a33ce4f050a3bd2a32c63504d54d562379292981b190460643ed9d8a3ab41f68eb88c8319049aa54638c6e18cc38644838cda1c3431b8482a8c30fec979545f832e06644af545d8c5a18ac386545b8aae195aa2cc6a906310dae0d2833906d54476055911c8f3f151c2d1475b8eb61e7c1b254578cce19942974595834a1652a2ac2e72331462e2cd92988b2b462c062458d8b1a16521d5c6a70d461bfc6c7864d268e0eac87d43df87be10522cac59521f5514e39186de9e673ccc76e54518c96363a037c669090101b6037800100d9513e2a590b0a89b145428c9363268e110400883b4a8970ec49d694498ae61c323bdc0ab0ef5511e97585a2a77b145c29293bca88b154485854438ab242c2a20c72d0a214ef635293bca87f44e4122543d834a0daa3bdc5e90c061dec119481f8bd6471c40f8232a87718bc21d54398a42168aa1bc24504a92d96a1b8b4506722d92a1bc331067e2f22a1ac1fd029150ce2f39414a863179c1b34c7d8a2a31f2908c0410721164e2dd83e28b1716c42ed416f8b26162c87d416d863e081c38f85e902da08c40b78175242105b63be91070f2e1e7417d816d231950be8e191c7103f1f3c3c143a1874231e21b3c71f103e0d9aa16c409218d50a61c29428a8571c743898be8a813136c2628abe9b7f14dc6df52e58a7a4b928ecc0e523b14ffe3059408a7e715149ff53bf8b864efa9e2c19f27894d0e3539342a73718249cd534585a24d129b3c67526cd46962f591a4848316e4120533780521f7289ac675266d368e27d8da282cb13fc0b24c05a7a644d25ffd3f3180a12145ff52e3881a4b8aa14c56f0a5d5096a128c2ca84f08ac76f5425984e125c53351e7a3ce30927c7d4171f1d4fce24893f29dc708ac1128ee2a84716dc1f14f9b9f363d1aa0bc22b282d508602b92e2a83f15a42fe516b874a47c2413c82722d611842238ec29f1b3c7410e8f8ca83b15441ca41018a8a00dc080541ba83650625ecc48d17b129c62428a70a7cb45449f28be2a2a31c748a88602a82350449f3541b844a3b7a86cc539009a4362a0ccf0f043a3e1aa0bc225045a3b826fac225045637d25d5c56f081a17f2557caaf17555056a08918ca8274e649b45411a2c24f5a5ccc08b1731503e225845d20f93af6231845b08923af2a06d17324d5502e1108df4a81315449b450f1809e43c2a03c4471e8150162a08f48a8073a2474a84531d19500629c9086a7ff14f429b8f46a7fb14e429f854520c94fee9fd846b08aa402a9fdcff908ae3fc29f9c48717f94f565fe848914b544f638e913ca5c34f545fa520587624b8c90293f3095a4b827cdc21d1f35384e7098e04a1b300a486c81cea7f3104487c53f7947a0532886c805005644329fad3f520d2112482d53f5888e117c84053f3a5c648140088440a65718ec99553d1806637b29dfc53d029d2eae5d58ac0974b295424a8bf495532aa455b832b17494e8e9e893a2a3071c7c8c1918e97570cac5d54aa9866e0c7c55453b3a7662f4299dd3bf26754f8e9f98c2894a329449d9c49527c54e8e9d993a2a7e7125453253f184563c727c7cf8f043a3c7a9f7c49313e92e9e1958ba6a7db039c21e53bf85b24efa9f5c20723854ec69d8849509122ffa902c7050ade4d8c9d64d879b0e481416c8a38a7d33af42298eaaa71315149905221a4424e2452d53e78e3e0db29f2cbd7091e29329f1c49114994f8616782d914694f7e9c4922114992abe19b831f155d4f760978e86a7b715848de53d9a2c24632996d15f265a3cf29ebc71f0c054f5624b8a54a7a70e141c183caa7a34ecc0d0819b13f94cee55282cd140148166c38ba0a1d315bc99d4799864e43a43cc9204a5d313742855055830a063404b8a3c85f316dc20483e282e74ba40b982f8a0a313a44e44819a0a220641ff83fb20a94f3e4da834113114f3602781d8a79705f428853c9864e0ca456353c7a5224ae498e8e50a78b06840cb896e9f3f3a1c7cf82811e094f069e08a44a65703b42205271a4e24cac4d982d712b94cae16982d512cd49c6126898905b22562905d20b265626ca905d20b05aa0b3c4c2520ba41609321d1c04f0745268e4d1927105b20b444ce49a39366259c16689a2a7871c4c3e6499b93360cd419d896c933725fc199899aa71312549c44b2b891a2caa594c497091e2ca293cc12924f14f0616b8b44a77f27c416789eea77b195436f4c4198824efc9de8a76a77f125c2478c3ca77b122c53853bb8ade0ee29dcc3f11d594ede72c82851e012eb6318826c95632ac45a88bad064e2b0a8e9c0ff23a54ed61418e82815f02bc0314c8594760b3c5274ba39746321217ac53f05e94ece0d4819d034627c29d8ca59090e297a5efc4d117bd4ebe8f88b2ea6d715249b54be797ce2d429d6c56f07614eae0d98510a73314549cc53a98026003c00281df0242018a9d3c27d1f4d4e967f68e87050a3e7a83bca1f13e20d045294b2fa0ee2cba9add36126b52ad618e8333066a2ad29d1ca4d032e2b029d0c2d905aa28829cfc2d5172d4e7638d871f181144d689a856f07954e6e2a3936a8e131c2c38087090df64bac9b593998a2e17f25a0c53d26192ac65588a9b06422d02558c333063a2ac29cbc5b707cd235e483889f0666235a869c70b0e124e1c8eb90d2a72b)) (q (ReplayFast.packedGroup 6 0x35d26efc5bb095e0fa26eac0950b7e08526e7d463088136e6047840b07c936961128f789b2733646324d838a2e351a6bac22b1de91ea629085190b45164e25785928ab315649088d828ab335d41fb87a91cfa45f42ac8da48f531ea46c1cd751aca35f61158e488f530f141e18d9307320fdc1ff917b00821ea47ed8e151fae11247e880e3215e14646be47a9a2f60f0c8be85310a3215646e88db9078a364c6c184491c321ea41314d939aea0fdc6c983bb1cf645f42ac822b1ded364e6e78d93242239ea6e7d2111cf9364e6f08407216200140039281076935d61fb83ff1aca35d40048017215e145c6c9822b1dfa4bc477c4d938896364a6dcc22b1dfd36ae2aa86569b4b08ac77c4d7d8a66450c2368d7d1ace36aa6bec5331b4935d66be8d751aca0fdc1ff84630896364c8a1846d1b72359c77c8fcf0a7e52241e183bb1f9a36966d28fc09b7335947ed8efd291214fc1e183bb1fae36ae7e28da58f52495a6c9cd651b0708ac77d437d86fa1dc26becd7507ee0ffc2928519215e0e3c003846308960eec6c183c307d235f47eb84a91fa5360e7e5862f1f9d35f629283e707d210046be862f09523f6a6bec5331f861ea49244d759aca48546ba4d778db6195a6bac22b1bed35b63178d67895211026b0c283052a0a6473b4d599ab20a041498fb29ab33a9413d8e849aab06bc08c82e324b1350633594549a6f136c4114d2f8642463a696c2cd2821349e397948c9a3b145c29286569a37152c6794ab5a4c22ad49e48aa69a2715846364d0b83e60532682c505239533f631a827099eb14642ec4cd3824a19d40ed82c2998311e41dc4ca5974629f24ccc181031e051a253c50b1332129a649c6a9224531e631e921e98e714542908656865308947c44173865205ca62fd0fd239130be05d9463265d2e16108808d271d2c6e0038210962f0b8458ac66b0d292826255843a92134feca0148e38c8230ba43ac90b12120082439c87510e6008240bc81726ea29a240bc2d505b2288a407ca4717120b245a347fd8b1e165c29747958a5214742f0478d8392519c7df82811d5d1e2629e85370a82421a3c3c53728091dde3bb8c1f091229a23bbc487092a298a35cc5270a361762324c51f0a2e168a2c1c59d0e560b9434a445780fe052a130cee31f260874795425f86ba0d6c68e825f198208a410d8d7d0d6a341212fc05503ee35dc2b084571a4e07cc69b82a103ea317c02581d90ef21ae40dd8d2f1a161e1c12f873f06fe359c1038c4b1a09097e02a81f71aee158422b8d2703e634dc15081f518be012c0ec90ab0fea1ddc3fe86b904be098406a8c9319d6360c33e85350c9245642c147879a1607d4697805503ee35dc2b084571a4e07cc69b82a118be012c0ec877903760d7437e835f0e0e238c39f80d5192633ac6c1868f0cfa2e1235cc1f300aa0d741af836106b634dc35c84571a4e0a8458b831f1a39115e1ae835f19be35546a78d6d1b06115c64946b99a6e01540c7835d03020d7c1b0835b162a2c6c15082cd1a4e28246a781f50289115601c92ec85e73b04230844b20b50a6e0d081a512c5035e06b81e705e635d414d84550d723752387c1bd010a1cda35cd2a71b71035e06b81f719a518960219442874306ec87842f381ae3594669429b88d6114c3c48ca484c711bc92b40d7837218946ba837b006e15141798c7304c636ac35c81e7010e0fc406b880522b6012c1d081ed19e9098e13192cf1a26087c14d8d9f1b9d0bce28382f31b2614141e0929c85e70bcc35c83a1009e31e468d86251aea151438792f502021eac3d690ab0e7a07642c382cb03fa3502387d2cf07e236aa35cc2630a9208ac10e82271b9e344c6ac86d90c2648c2312c2630aaa08ac10e82271b9e344c6ef8d5884c7098c179c21d1a25098e6ea92cf1b561ae4387822b010e373c131846b1ae9098e2da82990066035c312854303724a0c9678dab06fe1e1c39b8263101e33d4027804b2509098e17982fd04c634b2387ccfd18f21c3c2a385b51ac11e269548db88e1f08ac6e746b9844e356214dc21f043636946e740d781ae035414d46258c4e189414dcd2d258636e20b9c6430d3a1c3c12c82cb02e6205c35c878908ba0a6a0b9c78d0f2a05ca252c4d1094952761a28f3ca93719a423d54838c5e44ba0afc15f29055266a3c9475097d525e99590cca92b153c2ec549389fa2b6aa47c161234610fca47549182c2523e3598314a91b0bb40d68378a917370422a8d7ea1cf19a487354898aaa0e3aa3ac3870a9e51d2a43d45d0c5e18ac0c7847ea90b118c654548382b60082a40c45f08b611246b984a91add51fe0ff814c884b10941b4547d830e1302a3dc6a70981468e0b091a2a8f31aac357852ea5b7001c96d54778b6216cc25c54758b6614ba3dfc03107aa1efc1c645ad8c1a1c32045c4ff09f6022c2d683daa8e734e40f48ce6a8e319a434643d589fe13ec1ea51ff800e42ba1cdc4ff09fa0e6a1eac08707a9436e026839c8b131a042c4443d895a110421e866d23dd01c603890da99ab169c1ec481f804a01a23d4c7390fea173c694454d8ac2012c3d58cd5215647fa0fdc1fb0a9a46fc0fc814a8e8702ac40f40d383521ea2068c0d301a203543a1546f8c9619348d5546d86be19ac386525f812a497aa35c06128d5424684881e2a8cf519c14c82831cf1) (q (ReplayFast.packedGroup 6 0x2184429885910be0f3c2e588fc90c321841e788fd013e22f42e588c490c3027c45848318846007c00a801b001a20c4439809f10c121a62438918903b2194a10881d11e624f240ec865103a52347aa8860903b219482482df04ae3d5440e4867813e213240ec38526c21c141c3838908fa063420a81850dfe130443383570cb65234a1084c3003e0e0c006888910fa21dc44287170bce469c43483150636207444686db020a209a824c865291a50848248f55110241ae2488888a0931084a109049092a24b2824d48d10dd2196456904910ca250a499c09f12654126295851b0a4e148c249849110f22514492903780fe4f4a41ac3f1206d0b7e0b282df106a22b2487d03b088e4092460c4851271225e2428489110120d648782df0646190624288b486470e0c1c3838909120c8ca588861114e22c42438433113e23042118421082e349c41a88bd115613a41e7871f293e413a191c8c5114e14ac28d83230c9e4134320930a8647409c24483870712218427a8d27234613a4191889691fb0e141c3838920e611bc83542df85be121c47e5027a04e0fc480c48fd85be059443284911285219649989250846027c42742df82ca243c47e82df128a219419b84e912270bac8924865803e0e0c006904922ca042c74b42df91fa243c00f800d24660b7c27483331226042c244886508ae235a482c905234613d2985c383070e0e2483a83f120b941361c18385088e1124237904c9227093424482ef10c90b7e295801f001a4494985810b122609b416f82e112331224444491392260a4c48c530b849a14ac00f800d1a4e0b84081826d02ce244a919c90f24653a761c283891d3948ce8b290189d3b3a642378e9ca2cb007c006838922c923f60b2890f003e00341c488fd128240648b2d049088e042c74e4941890a12244a688811a4e0cdc27448fd898614ac28d85270a4625144a1849310f2349c27483370a4e148c28d852b092621e469384e90e42412447e894102aa4a9a47ec19d070e0e248d188fd02a64592824c3830712112c230901ca05f413c2379048a0330e0c1c28389203a11bc80c5027870a0e1c1c4902708de40ba479d48d092a007c00a801b001a21ca433c38507125234a1091dd10ce12544794165870a0e2423e818d070e4d843828415030a1bfc260810f291a50848ee801f002a006c0068f5510fa219c444887706ae1244440886f0842108c442886110e620c42f38155079e066405481649eab508424a8493129a24b421188c110b724f404f885a9def19ac3484e7b9e2208747c44919870a0e2477d846f1ded244e1c283891cfe11bc73d490f803e0e0c0068389121e24460858826921f14ac28d8d768317062c386490d8cd60af2485c52b0a36195a483c54d25e5160e335858291f317a42f388d191a2501449848cba61601aa44dc6ff0dee1a4243ac56727991fde34787d78dfe1b823e5c4c70ebd13a6a50801f002a006c0068907083621d43e5891109d2246447c81851216244c1c28389090a243a3e5c90b121a244ca5588cb098e0f3c8e487cb0f921f5c3ef889b0fee1bac7aa490ba966528247cc387071251ea274c4e9113521062f4915089d352d44208913033a1c4c48584e92956232c1c38389121a142c3ef87e10f92202c8e491c71222468c47c83f724652106485809f1082106c48354b59216027c42094b38846241aa58c4eb294d449e19e9126a9570924a5554af9ac235628fdc5e722a11d8608883570ec247eaa56cf4505023f6aa55c247294152a67a28efd04f23c2aa53c38707124a1aa52c4e709b222d2a51c0ff0c8e05aa487c47d121d52864858841013e226aa4fc0a907e20ff48ca90fd24514f4e2d093d2a91b0e141c49467823611f2a2ad1e30c09510e0d79440a84319a49b05233865e48caa02c5fb070a0e1c05d8414a807050c34946e981761ba29fdc24704294fce74d8e9f093a3a72983c63708753ce69838f38a793153c2ee538f8d4e11029aac00702c54d3e7518f1f0532411a9a6d34d052a35629a6d34d1cb609fc724534d84fa0a5c781503387e240ca997c6d10d8a1c32967cb5f092e2882961c40724d54aa62b9867524c54a9e0ce84cb22c932461fe8c90a1ef13840ce90f6a53b15cc33492629b4f0fec1f88da68be317c4a10478da8ce1e32942c5af0b621c32941c62f0cad4a069a689ff01fe28aa934c7230d292f665278bd917c1472e07690cc947728ec8e582cd05922d4261ec4931879498608f8f78a4bb1c1437d8694a4b34ff49f98f2b0a663ca2922c64b0c9a14ba58bc72f162d472e51582c7149d463e1648b18a247448c74b845f1d49448e230846320492e3e394924496733fc42248ff894772ce451d82d3171d43c6757845b1d553f5e36d945a9fa7118422f8ecc9fa3085410885bd06293f3e2b9866907713f3667586929f97395c13e8efe9f8b2f342458bca9f8714dc2b092949f8304941dc4fbb8c5e51d27dcc6d729293ed61c8925d071d3e4e08d8f798cd211fa7aac19d0996142a77cc5cf09be4542771c675269d348669092f28f1b1e3479643298652405a698c5611a613b0609a8c649c2b012c9344da58aee07a486881e28ab315641fe83f71f6e385404a8da49cfb43042c34e158ab20ff470a8f5507ee3edc1ff8fbb1b4a16fc93292f11f6a37547dc822f26a938562ac83fd03ca) (ReplayFast.packedGroup 6 0x1bd441087810f22448417b934490b720dc2f480a7033e1fc48f088d48fe320dc1ac81c7038a1fcc18983110fe2236a3b0c88b06862242081c2e905d614742968651038e00740e0800b0ec2040c9a6476191160ba4175851d0a5a19440e3801d0382002c081885b0c86358445f888701ee39320b9c76104a205cc42b476184a2237a0b9c837014e071c0e28251110625440cf817312021fcc18889491172054427d84d506821d82445c8c710ba23d446282e9111609444a948c5918a14b40e381c10a3a194484988e0918f071c0e182dd057a0aec37c817d06f1222e445819f118a255441b80a71192231c48148c98e2e20dc2f48359038e07143f983130622252c3f8c69902a213ec3f848c7911623144aa8837040e44843bf878f268a096447048c5838e00740e181c500160bac3978d2706f2243444588e11186040c0bd88f501ee0c4416488ad1d0d230644a809d107922f61dc83ca916b06b48a248b191620c9419e8894916323541958890915b22b446a832d11c122b619f8325120522ae08d806e914f396413b8f00913f15ec10148678382070c4334897a5a2223ea2c834686d71c541b5459581521652446c5e72821222618f8337112921f60e081c50b9521ce0d293e6906f20dc43e8872910b0694a19487d84920284051883290e720dc1248847013a228a41bc83710fa095443988d308462332439c8371192233c439888090fb233c4398837119221f4469888189ae46a243ec421119921e612985dc90ef186c12a4873906e232419888c690df410478d82831f5921a635386e290cf0bbc432c5a10405218626f91a8906f093c41b809d111d217e1128f0090b7071c0e08d591e411fce0b087f28beb17d4122485990b2111c2258e8890b33a342308ff090a71c6c2ca484f801a05bc30e484d81f203ec54a48498bf64e5a422c1a90bce1d8a418cc0715a21354600481d88be112482c444588b61164222905c89cf134427384db1889206e0ce819b033226ba3f9c1c7038a1acc18c47db8336066441f46bb89c21aea25dc4c109761a9c27b47638e3e4aba39dc4d710451ae62f48c5f27ad197626d93728c831b5c2f045238bd2148a2e5cdf51c2514ae38086e28a4f1cb49ae452383a608ca28dc66b058113a610a8316894b00ac4654433868a09521c4d30307fa0fdc82b432386aa1c5c19143878e7601aa1c2c65d0fe6206a1c1c1a127cd0c8e2f391a685bf42fc90e4257831a1052089ce471cd20a0c739401f9ef60a0c7cc401586de3e3a006c015001a5234a108322802b0e141c4800d08fa05f408993610df2144416f400d801a007c1c18113002a0e1ca2182570866253a12bc383022600541c39443116a007c00694a7128e134412b4433a94a095e0858256870f219400a8113070e0e2421984a5035e14448a784230842105c37b86b909722164243893c894b0e0c3ed886487071214432425782260e0c1c48105a11a3aac2259058802b005445685270a46146c29588790226007c1c1800d0712041407c908d1d56006e2228ea8802b044c00f800d10d2225c42f81050e5a105c288817b23da122400f80150036003443e887704ae21ca219c4871259095e1c3838908660f3c43784611d69059659c845f088e402a089c11302ca121412b948d0647124c8354257892225120b2c1132842059481b848512490596284852b0a36149c2918897092621e2058c0b10829044e12b81650226172c1918165090e1294496842310b5129608985cb02ca20c425284611a4e007c006810b05de115c46b8e9c894b059441881130b96349c274801f070600341c490190ec60ccc190864112221b5c25288d88c830e1c1c489048b9714ac00f838307124bbc7eb882682cb0594a46892502ca52342e5416582ca508443245cb8846213c49988ac82cb05944a28f5511110596295851b0a4e148c24a816510f1095e12b894305bf5084a46894d092a220212bc2df090e253444b892907060e24485825685bf225c16f84a51271109e177845685bf121c4a6892907060e2436b8257904e1684213411385be207408985cb094a190444b8487129a095c36b86dd209a409c985827f11b9095e12b916d11da0e1c1c484ed234623fc12c88dc8c83207408986410b962074252851b0a4e21142ec86dd204e122c0898940908b20742e5861b09491f6e243894c8ec70c6c19d8d2709d11d4638f86048b97044c460881c884f0e0c1c294030795044e089881d1062109c21086b9094a24fc16f82570846212449d88f90e2213d42e584fd070e0e248d188fb114e0d540a9869d090e066449e916d23ca239a2e5c0a9014e2342252c4a507fa0fdc43744a590ce0fc447e4113903a20c4213842308420b7c12b94b1082e044c0508853109a0f3c437888507fa1b5c47e411389fa24ec4248935114e24c447c819902aa10cc24380a9127a45b4473835702261d943b1875110061f6c25286eb07060e14a2a4427924220744308427111a0ff4437892b108a172c497488d903a2184213888d108a1ae41f88866908b52c449383cf108a107c491488d903a2184213851b0a4e23f42ec86d72962249c442c86f070e0e24219845f20e921be1c18385070e0e24817486787060e141c4905b08de412a213c4271089218604f889e906320c442fc48910dd20c6244883090b3216443388aa90b3))))) (q (q (q (ReplayFast.packedGroup 6 0x449a00cc7f102060dbc0aa801301fa0d1400c88c081fb147429485db02aa03f44694019917200621e9c2991ce90bee47882c712290a8e334869082ab147429485dd038e07040e28155051e096613c885f1db9055600981c102aa0874103c2251e9505560e381c1038a3df413a8eee82a71cf491f829f074103f6009821d0033071c0e081c51eea3b7c1418f888027004c00c84191086028448e40138a3a14b40098654803b1c743024013803a004c218401d8a5a147432b815504b2168400982f7020620dc117852d038e00740e0851d00161b3c08490af04aa0bac34a86692286395442c8275051a03f422c8e7881fb20dc0e081c3058a080c0328153059223bc41d80fd11d5054e41b882f110621fc07ec0a71249004e00c8417020614b428e80131aee510a009c5290206350c00981c10386002c040815304061a1407e8155820614b428e8d7682a7040c41b822f021f0dbc12a40fd8a5a147432b800b0a3a006439690b10a22060428381030d861c3420488191239006641b801901fa054c087871d0f09043e00c8153115246148a48155093603f40a981a700321c7427c88370a5a00740e081c5239e142c24f84a1093a043c11582250ec1043e1cc88370bd20d640e381c30c46180c8ea88070cb611c493a810f05460b0c24088e882ab054c00c80fd02aa20dc3c191210e3a201c112923682ab20dc45481a7014e1d4c062871d0fce142c8c29149010e0fd424280a70bd205543ff9107224208cc92090b721b905562f492370c0a335485b925682a7054c07e8103106e212c42e8155107e0d14419883d1072081c8e187830eba19720aac153109603f441b801902060c6c906879d220e470c0aa82071079054e00c80fd02a620dc41991f90fca200c412415381fa069c00c88370b9a17a426c915081fb054c00c80fd11861c44081831b106e45642e68825112a20043f9880b115e133c8fb4153906e0bec00c80fd02060c6c0a98345116622540ab83d3115d054e41b815300310bee07e883282a717fc3ca40fd803203f404e884b10aa20f40a9883702060c6c8ac820710ba470c3be91070f2e1e7417d8d2f0d4220fc42883d389d6445a1d0c5871b6201aa07ec01901fa02740aac5ff020620dc117843310b903f600c87f3013a1c44081831b106e214434d84d50b9a2c4a00cc01901eb027437a40198dd60064081831b106e0d64419884b105a215441e819d09fe02ac2f587f310a205542658857068a217441c91f90e26486c34d93c321ea1f7c25392a70ba2171c3f7863f11ba0f4c07e80f50ac60e8242bc103063646a441f46eb90ae0064081831b106e20cc4258855033a054c10391c30f061df43f38797235a1bac26d850a90af006442b809d1165215e42b8251113222a604e88a89133040c18d8837040e470c04e91072312226245cc207106d006600c885790ae027445c4019919a1a74005851d084242c448e81c1038a0984294801907ce040c40c86db08be0e22466c251119924be2a4865680b7017c02d492d82c246ca410c5e7104124ae79082851de524a619b91a8924f1b6c31793391e79129e0aa819d094d24960d38b90924711ec8f8866d04d92486057802092331a9c3704917833a3be2488c7050df61a3a013c0271b59242e2b79448920b07b4122400d801a49123fec00d0ff9240e006949892030034a3c415f801a057a2c6c00d0b190eae00683aa82df00340b748ff801a515a47ec00d28dd23ee00693f691f3003482a48f7801a4ea247ac00d235523ce0068a728bf300342fc45ed801a17b2476c00d2231239e00690e091cb003487d4121801a0482470c00d1479178e00685e280430034010452f801a14ba46fccb9049923760e381c103860a6476848db87ee0ff47b5485b838e070c42d88e491b3089476c48d7844a3b3a46ac21d1ea1234e0e081c52835166e2cd86692531062e0c4818a8cbb067432e481d88b620723a8c5e90ea1234618d934c919f01846d247bf87e21efa282c505290d224611c8890919b0d4408148c98ae63302463c63714111e1e2a28786918b14e46664071822e01c214dc1a9053522fe332945091631c84a1540b7801a08bc41b80b6915b15bc902489386c64cea448c5b921a52226231940e90cf066c9bf415782ae4802410c5cf28291e462ac8fbc8ec31104773469d8a3a14a4937425980fe219a081c1031042070428e8529038a2242081c761013a1a740818259038e07148af81c10a3a14a43c888f71112224643c8f8e84b30d8c127809d038e0714081915f106e096441e488b8e4e46e2431c91505ee239212cc20704b1216e8ae886a908f17a4a0a4821838e0714081915f11611fc641b8795845e09523c8c1c50656094c0e0851d0a5217747c7476190661bd605088a284b3071c0e2832b1eee027441f88c71076096441c469d8146211a081c103038207143ca8f8e82071a7408183390686226234ec103122e1a7419b88c28d3b1a7442e81c10a3a14a40e282530bb63e3a34ec09d11850bde0e381c305ca2432081c24f1116040c46382511126070428e8529038a176c1a18f8e820705cc08182510a5a071c0e0851d0a52071484986510e5e0de40bd83110bb622b47c74173907202744484103911620dc1ac82e905d605cc2f48711020620e41268863014e197c0cf87610fe2235434e885b02ee) (ReplayFast.packedGroup 6 0x145433b50198ae2201a646cc8d04d93aa63648ea8992f325c0bf9018a04f43bc21d5019a3ae147c4034fed9cde10927eacf111de20a147254f9d80b60eca709cf0f1c263a4a7ccc7230ffd03d687180f49f2b119c2264f89889a11ac8ab44d5969e13545264f7b8b621ab42974f779a0a19c42974f6b94520b4459b494f929e2f8a5ebc98912b20b344c247958f2a124c2448bd69ac3210c4134d119a2201aa5c6cb8d1ac22f8a7aad29125724cfc7284f51883245ba780c47503293be60d1895c82ab14d433e81549dcb1ac42974df1820e06b43f94131826a04c46f84edd905a3b4607391429d531b54212491d923a3aa2767d3b91d713aa61688b889d3b174c90b4e8d88c2118c22e9062876b21541da4e6f8ce619bc2974e69845e20dc1b0820b060623840ca4183a4f2060a72ac52504e116ee2dd84249c270a047d24df58d0e1a2c2124dcf802e4b226e5c677084936ee2da852e9b6b005c0934db1a22e10ba6d6c303068d369618181948c7f18fc5e14d818d8e1b4c2124d6b970e0b2c5e34d6185a229326acc34314a5311609a8c44924b017c4924d3d811a02f267eccfd0d0219fc8224b1996320b3450b4d2f80622c2a692c67d20491d1e3a38fea92e3028c0508970956f027455b4cfd9fda19ec7f44cd98dc61bfc2bc88e4999b212c41f85e0998323241e54cb98cee20fa652d13b04de0aea642ce6f025a3e02635c09324d5317e7e68426970b027455c499b93362e12622c1311bd530be9ee8e1a9817074c02a8635056e212c29747478e8e410a5fbc4bb09dd2f063a5806c97471c8c3704b918dfe1bdc3474b85a79e25ba5c0c127032919062a7864096ef3fb414c8e8696bf23fc3ed4b4b8d96209259cc415085d2cd62a885dc962720942974b0b8a6e4a52539c04b0ac234f2531c2911e4129662b881e294974a64349854f11fd28f607080209413155494149fb93f6256407f895693f703e407d896c92b74b2c135811d128d255647286de92a72dd454c8b7b0bce460a4a8c24d16162812107c265041e00824a7c2cb17192536967824c9297057c25e44438022110a4a4cba3190a32924a3c51b058215ac2d149458e0612fa1f5c3eb2271250e5a58a27059a2cd24a0c66926c51aee35d824c87d748bc1f5493f8c6a09b249cc29504f63f5225bc939045608747ca430f896e062a10cc30f043124f68449191221d24ee78581691c9524e67728f30926b3ba41128f42899313842648ace92670574498c159004124ae348866504d9249623c8b809247024c1f4491d859a0b645ce49159baa4a6a485c35f02320652478d29b265523bea57892b1c9923b61ee86af28fa1052475c72709d61442256c473095612b446e48e9a22648440a348dd884a016c97148d3835e046c0a448cd816e0912461c2351ba91db6203916e80bb017402c81948e8f3a8c716902d1a561d1c3b688c51e3e11846b29022918314d485348b9a26a10fa459c47f225e047c08448af9abe0a0c692444d915e113476184651d511136226844f1d5d22be9f48ec691531aa41a286e2913302440ca48958cd64b7a443cbf717e6174c605488385de052a433c3e707ca16ec25e48638a9e36ec68e862b0c5a10cc2ed485f8cd21a5242ec15d0329216e1e0848090af215c09a812f1c95215e6fc81311bc9187632780d70c5618b430e40d7a872193a02dc0d700b5215606b890a8867035c219484f81ae213a428c0d728c9212e06b92849087035c6e7483f81ae4cba41ec0d7170920ee06b8cfc88ab035c22a483981ae4fb2241c0d7090520ce06b92aa905f035ca23482d81ae518a412c0d728b9204e06b944a900f035c84847ff81ae51b23f9c0d725d91fc606b90ce8fdf035c975461d81ae187234bc0d70d2d18d606b863481cf035c07347e781ae461a029c0d700a51f9606b88128ae3035c2b847db81ae23b23cbc0d721951c3606b90c881bb035c06e442581ae1c320cac0d703290c860cd8321084a45a23adc19b06661d6c4334795949a121452547858dba177a3bec8ff0d211d8639694708deb37548c846eb89262dda35dcb5f09162d6a34dc491090e2dda32ed3d5090a124c52c463f9782123452246198b2214ba301ca29090a289a2e8c5210ca9171e66c84a68b5b005c10b418392c62584245896681af060c95a80d68ac7256c163895c8a5b09b400490a88a0f083418b4503807201fc95f45018072042a26ac2c91719129e23790dc8943205c5e88a4705ae2d1a24fc4850926298a0c1c1830a06127c0f3c4db098a2b720c8c5250a3217720c1c3f503ce06440c183c3094e140428384288307079c1fa818283cf4a842504183830606461fd8d6a8307129c28085070852064428081830a060f1463581e702d203c4097814713fa131c4fd44a78c3612841ff83f51b69128696383fb07fe360224fc5010a06372c56f84cd15f112762fd850706c230ba238c7110686173435d44338c3216b217dd3b705324ed20b9c21d1f39055616f925681eb248c08f847c80330584359929b062a375487191a2802705cc00c8013038e070c07a82c504a2055421982fb10b60b54443915d11e10bee14f82cb05f510ce162859d0d25055616b82c905a6218a07ec4dd235103d600c801302060c6c0e381c504a20d1c1a886a90e4a51640a8861b0dbe130c07a8833107e1f6c1b287a50eba)) (q (ReplayFast.packedGroup 6 0x3afe75f907f08963b2a75fc44908c63afa731c44908c6398aa0bc5f90489503e579848913f90acea0b82b2a80b0c141a45403982a303c2478a60a7ef17a42f38a86a7db03fc07d89f4a7d30ab417f8194a7c30a0c3c853dd8456421a9ead3d527af0a5413d8fbea7ab3cb413f8ef4a03b407479653d391de409280ec4491e4923be22f84492039234646888ee893f127c60d848914c94f3e7d78f1ca79b1b2c35f8ddea77717ec9dd53c38d2619a4a4d926914111a3638386fd0d1947d61af846923e946ce137937710653e26010846981ca46ca228d2d10bbd11367c4844d08d211429dfc72d0e4e194a58ac72d16294ee676888269e673ccc7774fa391ea1052786ce911e1a0a047d153b787ce400a767cecf07ee0ff475353b58a9e212c35f85daa75316ec1f1539f8a4a0f8a6b3d2f10a4a359a187c30f25d530b65d6863115af03a40728ad704d50fa62dd83e8983b299c60e848f18594e3e38f85948d1f1c8c347537f8cae4dd69bb88248b7716dc2dd47d9a72e1f629b9cd1d29294d8e16c9374a6c31b0c991535d8d824c8a5eaca49091a2f529a6c7db1b02040a5aac343066e2d52375c4890dd54d162de85b91be94cfe36b8c688c0f177c39192d10d19120e3038482a6771bc48d7532f8e5a1a327f6c7230dc5377e1af8fec8fb31f642124cc9a72e0f9c1f286af1be909c61848cc904e130f66ef841494e330f45388a76987b122461e53238dfe1bdc346530ba4be52443f45303890211ec08f8d6ca5db149410a52d18a9e1b2c42585dc99eb149467a524392be273424789c69f5f3ebc149827b1d013ebe7d782811d41467677a8e4f04fa3c4a79acf3507e20fd47934f359e460fec79a420f838a083a88cc6a3271d0d5e0d08356a17b15cc85e4a8f86622a3a839c18f20e5325e11f8c96920b17ec48243ab8b1a0eaa878c63925a123b62f988ec823b04748ce48a98e5222a282ec3c52839232602f88c89f8b12a428b83e9002e14642204d2d80f201d403e8013004115c60e9857086830d04a5143578bd234b2068c35701a110f6075843c9f2b0a4c14a8e949ad711646b54e8d9d1a43c26c3cfc517a135ae22f9118867735ac6c3833506762a6277ec29504fe3bf215fcbd309c22ae20e1c2bf03860aea228c4511f2a41726c3cb4f06822b026b5cb0517ca0ccc5bf4b4da28e13025a4c2bb0582071c73747cb961a2cf45a68b4f0f962d225c6c2d314bd2e266b582c7273d0b2e16a82cb171128e66c38b8c89ab13549218a29058e28e2921c2cd05a62cda519d247058e0b4c5194b5f96be0034921526ba4d606528d9c0e90329322e00b815d1915459e29285bd236610922f1c5e308fd455e0d18a469c770ff41f88e3a9f13455c7c4916708994b8626b92e0a5d7039c42152e189b2136c57252df8cd249a27bbcf7708494b46180826a8127024c1f252cf904a2a72965c7010dc9223e4478350a58f48bc21f906a8ae301542b852b58c9a17b2427c35f0cd6213c6c788bf0d8619342f68f98a55f38947f1812d1d2d25160c48944a55708747074ee984423ba254fcce115220ce454f4d038d6a340a029c0170126014a953c32b15210c7e18f833715553dfe782821d1efd056618b8159127e0c4a7c5cf8b043a3c6a950c35f024200840ca80e9058543962a790e49a0732fc10e8d02a4d7057c4914b81802e49aa029c05317014a560f38c2309a22b7a0f3c4d703cd132e26984cb17e14396412864e869b0d3487284f48907120ca34852ea50b19c42bc5283812e05741a652759f0208747834ad786ba0652418c103001a1b82264c8310992136c56b4aff898a2bfa922c05f02360ee210fcf7f1e0a087c7f548d591aa3b627c7c51f07713bb601b8fc285673e3c11082271dd9049e159812684373e1c10d8fea91c3238401080dd029148de2de8212a4673fdc1128f80a3ff47fc108521b9bf208ac7105217849a288c24b8b6ca40b08ac7fb5201844a3baa8fcc2111b6a20f284ec3f7213947de8fb822d04423e1a8fbcfeb044a3dfa8f6ce0d044a388282bcfeb07fa3f8a82ad05506be412c1819056a3cb3b8ca3591f0a0ab0d7c109883d0b7a41528f0d419044a509a8e5cbf123522efa8dcc11b0ced46b61c88007042a145c1c74ab5a35a2ad28d9c56b0ced46b619b834306562ec28d5c7250dc1247648e8a5f14660b3c5224ce186620cf419f8ac6972f17542eb88e51fd929063348126923b338416682d9172d21c6520887127c2291a438c91d10e10afe73782bea34339bc8d051a7808251128c7ce6f0585281e1648ba092a3254450382d7231d281e5038a16a31311cc21251878122085a8b4c5470bb92cb650a8b291659459698c8194a2b34b845f851398a8215149df8f4a9dcb209432a482f8a921b0c41746ad86321ab47725127942a471c53651199d1a3b1a87dc9ef059627b287ac2d5058e2a92870cac515220b2c550486785fa438c43385c0a1a7001c85850cf8e0a1bec34850cb8d5a1ac43fe50c9a3964342853c56d28d136966d2883ca123212c2ed4a078596281a825c5bd209541ce072893ea0d71acc991505b8e5e217a82cc159032a039418c4db5801e36d282bc19520ab0acc212504d80b60ee2825c305042541264169142a08b084410980070a2e42a244ac72f112936c61d28db0a06f016c1db502f802e02f2816c8250caa) (ReplayFast.packedGroup 6 0x111c83e4b05a082117c80f463786260c4431b9338899b4a5426684e515f1133e58284cf15f1430ea32842e874f0e9c1e54fcd8dfe1c147bb4b7989ae13345bc43a7874e10ba7a2c65904da04540a34b3ba6564a6c844486f967621ba6fbce0704fe37da406c54f277e14446e186d710193bf672b82971e91337e1f88e9a974f430c43a4b858b6642ca59dcefd1e8a09ec7ed4ad78dfe1c143838f76924716cc49144f195ae09b2264cc0d0ca62d9426484f1208123c64788cde923316cc205926a91972154297483b9e3605a472645ad87e20ff483c459d87f60ffc71a430b8b7a0c2c2d6883a823b2404260409b823a026c2ce88cb1f9a052a465c2030b3b167408e44ed8056012c4654233967613b208ec61f0406026c08e823304a2449a119c61b0c3e08cc04d811d23321bfc33791ab0406155c32a411d823a09445c48b84823b186c08e431f863e2e9c55c411d81360944119861f0406435c48c84c30636187c101809b084209445c2825302960d1c9d0811d25dd4e86905894f2352027487049198c3e080c12882330136435c30f820304661c9404d842109de2464675814aa24f0d1c08e92ef02952e1630f809b04a6080c4db861b170a449c0a58ceb0652117c9194b858c3e094c11982510406026c4db84210c364e8492388231709161602585610b094e8626190d7829633ac86b42338c3608ca94cc4211337094c4db423384a208cc30f809b04a60d44101814b19d60284051899b19fa25f2119c25106a2094c04d861f0466080a923c9c9013a2b7a119c14b19d608cc913d223045a33f2119c2331399435e86b86e6973b0b1c5ce494f929e09345a782cf166d44fe89f829104f239da89fcea504ee3eca87dc3dd09dd2f6e01a802b1bd52e8647286e0973f2e7c1638bda929f253c16382d5174138ce737919897a32fd42438bec97132e2471942cb97a20b2c5a34899811a2262719c24d16620b3c5a247e78fce518a6acd1d71b492cee8358dd5234526de4b88b3a8b37166c71989f08b370cdc6ac4567801241222b1c56317ad08ce04e8ae28137026c2cd842104a2167c2c18a328137186c2cd8253013610844b8409b8c3e166c04d842114aa4a64244866917d9026e30f824b0b36094412990fb083a25c412985ff177e2c8c4db8bf517d61c6c0d2836d014e026c2f587a50f3a1f3c8838405046208cc2b38205044a48cc5859012a1f710842cd4b87802202f42344a33a48e28cc52282c9170d403e2058194970b2e144d44ab7956e269a719c33914052e361fe8e328b3f167c9d08b8d04992f8e516809d21f52f1e4498aa113e20b44562459fa7822f1a111c59f17c6088c5264be385ae0b4c5f14ff79fee0fec1fe900ea24f400c20c90c6a1af435c81fc6a9068d39d689d929b012529e681f902307fe407a4d1c27f052e39d22cfc24d169e0b64514422385aa29e210fc02b1f85086e10d8223043d166e30d82510b3e166c4d192212532160c334863f946618fa51bc2c7146d268e2cf820307961064893859b04a2094c5288a6f226a268c04e88928b37166c2cf913f253247de334865ca27f48842cdc59f04060f2c20c859b224f462c3498fcf000a07422cdca6f0b3e1064101859b224e00fc53491bf0212145c00b93b6a24f166c2cf841907960944125825314a20a6c534913f06360d943d287cf0e76400c1e69265224e48cc1fe922694d34f8c249849114d12f4e19f833117a544fe801926523ed167e2ce859f2441161689f85849fef3fdc1ff8ff2a96b42bc0048842a96720b421d5179904a45e24ecd4b313b2121c4f154b3892212144ee54b189de412425d469b8d360932a57c24d0922125451450058dae177a800d0010cf6401296bc67f25ad52ae8929117294f186c3c2548388ee3b42a34d46b28d150a6234826c8907046c7bb84830e0a520ca1454a3980a528aa52c0410fe5528e77783caa94340b4212549fa48a0f2aa4cc04111f51cc60d6873106f152364928414803f52a410e801ea90f1b6c27b547d800e042aa3dc1c5284151e60c0818f0299442e1ba904b08490eb60bf910a80c70eb403154718ada40daa37c51522f93cfe8be814a9dcf3b9c1128f3ea87f17ec37480bb287d29ae5358e8908c63fe2a36c7ef0a5d51a689a83b125ce15cc1605309a4fe4da412252ffa4964bfc3bc80a126111dd69258775118151962fd80bb0489518e8dd852ea8bb02745684f519ea20f2a777c42510aa19da76fce6f0579081e1038eee8447088c1148edea8af14dc29e90129d1b3a34535c45f08c23a52533ca670b9a29aaa25ce93264b089473550a38b7216f43cb48b99172337a10dc21b1e1d3ccea258f33044e3c3a5e7d325179d32061ba8373209632049c390a3084a0ae46d2545584423b7aa28c30902c5512e1168f32a44f04c491350fda45243f48a454498f46200ca0e5447a2de0f2aa1cc3a5085d50ce2a781910ca950ae11c9390a8431a243429420a84f18b4360892ea8431f6c412892ea83b1734300541b81d20c5a5bbcb771e094236234826e9e673c141158fea95ff09b48719260927b06c43978378922b245449e493186260c5410589308227139c26c8afe820b044c799828105323df200dd08d020a117400d4d6b9ad63a32a0cd3f120851ae65ae8b57168a2c3c5b086b916b1399673282811ead41fe22484631ca5))) (q (q (ReplayFast.packedGroup 6 0x19dc0ca883f012221bc964892d0999140e95181910bbe424c6cc80e10cb2140c953854724fe1f9c89d86f9030a4c3c12a43a7820e03aa195d12d079646d482640eb81d601fc0a581f301d601fc0a582e91332423c8cd912d0ed606442ef832b074e15442ee93690b662ce43938fb72372212a1d3c8272246438c79e9202865703ac03f908f0322177c468890921c649fc2a88826864709540ed82030a8e4c22121c3cb085e10341d28eee81d7090c12685df01d61ca41ad876b0322004c1d39125036a21a416e8247130e24248af832b0aa2239437184c3082e0c8c24a89ed013e288a195c90922be125489189ed065628724c3c5b52362475ca14932c874f090c1d3490984da09ac074913a874f09348179217130e125c04f89ec8487177c075876b032224242a990a91aca2d8c93f8009048607cc009855311ca1ca41ad912503ee091c1d3490981d606442ef88d116ee0b74136826b002e03a489d85b527f5090e16e914502f605f40f28ca481d706442ef80eb0aa642a46b2927f0012090c50d82f11212110412a81e510d2430a121c0eb1aca090c2a990a90012177c93f81911b9e4cf459d826f26f21132121c0eb0aa61774854800924fe06449d281f30aa642a4004927f0322177c0f2825504864c248db826ea74b286c178826d274a43145598a8f0c8a534299ec1f321a2237a121c1db0576063498440eb81d6090c1268495266b27b40518a22a54f080c84bc1db04a91f9e93f93690ed60644009826f18161f9c0c394e68487154485780090bba49fc0c885df0b8623445bb8a63167609b4137909727c64a6c89d8727099a061c98490cd266903ae0c885df048652bc4348dcf14360bc448490e3088203ac79e94cb24072a3c9538b3c9b9f21a46e7920290d31c9c2758868a407480c413843b03d23b8a6e7c7271b9e113437186a72655480e868843b1212093425080a32959104e050896c8487177c4688b77212e0bc41218727082614444688b77212e0bc412185df11a2373e275932b104d104e5bb88d10bbe1c9c84b819102fe143c29586e30d5209bc00b92c9286d090e5bb88d1055a06442ef81b70486104c2da92031b9e09ba901c35f2405104e4688b3b0899090e15782ad06be13bc368883f27c6090c59d929b04de423400b80e90976104c1f352038d520c24901819484870d7c121933d2119090e12191d6a97b0b8c1365439844e3e2a1d3d4bd07960e9ca1c8676a9d7424ca5754e983b644d2a73d30904a953965bb94ae9f2b19f44604b7796ee298ea728f9514c639327cac28b0512396a5bbcb771f2a3c4414b8e4a95af1be456b4b9f890a2e7a269cb0309a6310a9abc42f1ef70efc20a4afd834e4d5a263c4df098e2bf218bcf7b062d53961468287051e3a9270fce231c3a114c70f54e383da53868b881e2a9bf078c101513fa27e4e92a6ec2bd05764f2e37c93caa9b70f2c20b83b8a01b404433d900ca9b307b489a549f835e105ca4f54d799fa0932a4fd49f02993cfe1e28f3ea9ab0eb4a3c94d3807e1fcaa68cc3f1d29533e1e18202a95b2a4416c89eca7cb11a413450e9a1d211ea190c4d106414426884916f048928462f385e9142141fe83f8f410896396a0acc5b106ba43140ac93e386be0abc42553938922121c60d5335a74631044cb85e927c64f925b4cb6d09162da2971d4ad1d8d2ce659c8430a14f43c49c99018a077112c231903aa03719ec29a921c9f6f06bc0a34f9d835e46d2459c3bb23e119b633688b296730eec59c4f2d80124cd23c3d01b0f0e3cb429a8f289df70d741344b2d80ae0f04971430f81ce0c3a49cc93915352a06a59882690f721ec7ce437186e21cd249cca81152227b41ab8a8c84ff24e477d827f1e812cae1fa8fb6965305fc2884961890e258250bc8d111bd284e853806f0f3d265e59689971426285a4cbcb2d16522caa4c3c24d132a125c4ac48ef91de117c22482951e4926163d38872864726144c78987132e26341918992a063407c1f89030a99b3bfc78e827f1e9140ce21d88269427122c24b8a12a05f2a645b6809f1329243e477890e906b20d433d90332041409683087f3205e042a40ec82d103922165b38b6f131a22145a34835906a4092a65c10722454f4e83a93d2a99300ac01a8de48f971f2c5a354c7a6ea1952266c1e709990afe26b82bea98b131c26f8acea9870b940f154c1881e0f2aa5fc18505fe0b0aa5ed4b7079552ee15682af061a062c0ca54b986b60d7455a43238cbe0c8aa23c417288d4c1e9838424a96f212c5d58424a8c723d4216452b8df614aaa06c42d275610a29f1d28928214f5ea06929ea50b0ebc9424b818876450c5c090eea7832b542438acca01f42cc80743678bd20d9a83ac44708be0fc483a48af915e32fa9dbd01d27ae4f4a9d0c1ff07954c1e2b885fca31315ac41f481da29612ac8c4881ca0c7111c81d4b05a0c62c12780c67b1ab50c3e187870508e64122187c84b175641241878f00a52b28845878b61168a0d5c598526b91ca1b8a893cf131f520a0c8124b37969e2cdc5888a2906ae2dea186c195061a423286bc121058541f63539306a0371e1c2a1853920cd20764169146888b111440e4b7988b2116c8334b6b87ea0fec80d44c596f22dac2628b6ca0c7116422d9024a083046c23f8fcd8df23f3231bd29b265618da40ec81d20c6) (ReplayFast.packedGroup 6 0xbec7f08f4b05023b320a7d139029d40a654f88d120a53496814903d1a4a3c6a829d15f240502be0579052a79f15541c9431782060c5a9dbc5251b310c464478310a76b1b548c053a58aa649fa9c6c4ef0dcd4e061168dfaa6a74f5c9a99108a60f1b4c3638d81047a4c1a9bcced126ee41229abc5cb221a09822e8c5150ba14d4e35390eea67b151c21490f326d210527f6c10311ca3fb25e0cf9b0b9612dc5e09256a66306ac129888f265b064427848f9808a23e296bc25328650c260488309251a42325efcbdf15814ade6ae8cbf845632fa6cac35d265a4dd46ca52a78c622422950c38f0722465c28b8007042a0aca5b4c46916d1419e367937523a1414e9c092a08f131e2482990670a764192829c5330a6a41a27eccdf71bf53be618493e49bef37dc13d82951c312a7e6708a9e92a72aa479e8b648f97043479e8ef91fb21f2c90191a912a53f661928f909df33be44a78f329b0f09345998b47059e3cca5cec6590a3246fc9534b69a8524ddc49f4b1f849e0d421e8c29107a10b2e165848ba0060e2496b8f3885972c7c24582cb16d20b545ce448b9b0e034c95b848b23cd3f2e7d78fcb279d2c9625880928b5b16b41fb90528997472c56484cb17dd2c7e56f8c27179a3f645924835864a20d45aa845f163d4c3e10882131f1f003c7c7509d868e0d746d25083969e0cdc54c5035a13a40d282fd05f20ca0fec841505f87fe0ff482f4845908a3052971c189030e4b8a37bc6ff0dee4ed2971c46917590c961929202a4d70d7c485846924d54a9e29085190b46537a942d4712327464c1014e5585fa39549a9527d8a7214d42998f4a97832f043de516796a2208c5bd406d9f36172c25b806d0e8a1ce41318ee722ce072c93b526b812251424a9c953169d48060518ad0a373177c3b5926a9f373e6c8dc9200a42f154493f51b984563e6a267d1b9099d475e998806ca30717a448b50739e8a4ddc8395167a10208ac7a0510f9baa50ac20a4271832a11a413844cfa6de31f42674fd98bd2460a77cd2b709160fe275bcf431d8a0a047ec44c7833620821fcc509098e479a14dc29b1df1067e14d83f9033e26ba734c21305652456887891521111e4611b8e68850b0a143c84b6996d20932718c17b0d590fe614d8ef914990fbe1fc83ef1d6d2e0671a83f71c6103d68f880f4848707f412148cb97024f5a121c61b002607fc92982430a9e218c36586bf22ce1a1c32588cb0795459e1218a818c3650ca121c1ff18c6090c5409167082e4c8c6c788bf088a19a45c051679502186c1218c6303fe0f2c9918d8f117e1114334843b21de101c2174a8198c6090c39182ef0c36494c0ff916726964cbc27581070cd22a028b3c61b0322318c12182eb04aa0bbc92981ff22ce10bc33494c1020e06dc9dc424398c6186c92981ff2186475c171914f01d6064436986c70485475e30d8c632186449e0838d6a96ab4f548934a9f96aa2a7a8dcc76b03224da433b8d809df3069c77c51af867246ba77dc553271924fe77d893e9197212c46551b78842177a8b3c83f0bf610ba884c4cd1b9d43662458abc9613027458450c38dba03aa83ad28913e1418e89583ad012d413694892b91ca249dc971502fa4fa5382619c4f909fa13fc619502d89c2137c4e74ff992f225cc26e897e9f6f061479e4e538ae2078a5c9c2c9172534f634091c489cf111c729411389ce044a41ac24d106a138e5a380d316d91366a56824c89af135c5bf84e316d9135e26b84d916e508fe11f8d3c9f5b1cb434a4f919e363eb413a8fe6949718545254af38922121c5794bb7865e2eda66fccdf1d2d3e2e2d08692972f0d7c5cb4e75a18e39d2138c09104e117de2fb92849ddf1cb442f4b8f868a2e3a64bc187192d241605d89049b77130c40c4a3d838e28f2433c1c51b750bfe17f88669ac31be46b0495b8c62256a5a6c901169937c637c902c9b9716e48b34b978e4a2e5a417c6cf105d33060918cc09817071c605461d8a921872481c54f120520c6391883099eb0d6c6f844cf99ea162c39a8dca8227044c2674ee984423e0a185d42b06152c7e7c8821d1e412c6658c8b1e99b31ca466c4dcfa8723ba47c54d25a1b238a2478c8f10b6a4d7a547d40b1bf50c9619e8a8f064a2a9a652d30f031a484a5d8c1e928ca09525b1d42b08492cee1988325067e2ec250ec26d283609aa496c33d06622b02477d09b1ff1217642e8020910b3dfc113945490df349481047e7814602844bc447988be501a1d3c5b5265a46c2191c47903290c2e185842484ff442412a40eb8bbe0e9c28183a700fe09fc12680eb25461dac0c885df00260c8c393914f1aaa21a496986c522961f9c0ff85c30bbe105c434929f10de221483a845f088e04047a04885844e4072437c83511091f9ea4f92f728f223cc6e54323874e0c8c17180eb028201fc3b581910bbe09540ff836125a60f2c21794c10bf60e947688677107e1112191c27f074e01fc12680eb0322177c00983230cb244ac1d68f3d240633f447990f326ad0c8e1d3807f01d64a8c1d6832284ff177c1d3827f0a070ba445a427f874e03ac95185df0322140c17186590fce21a4969914b04fe449c477906284ff09fc22393b68fcf0e9c075850305c601fc12a81ff03d24b4c1b0819101d6196409d814125461dac2ef83cb085e0e942fd94c128ca)) (q (ReplayFast.packedGroup 6 0x19a46c740d396a2034c5bd43f987f2134a2b9c12f1cb11416005825317b113a610c812f1d9d133e20d88bc8887110c1dc41d98ac20762264c4730ae618cc33b44c7a622161a1dbc221045a34621d3cb6d09ae46a45a342859e66253c34d8491173d06ae37d87010dc1053617e93e4822b06443b58cb880e30e24767846b050900660ff814a8017032c00580190356063ca3f401981960064005835d06b60d1c038835d06b62aa468192b680e306ac005818f1a15006620d84230356002c0c7814d1332353c162835d0e161bf41b0835b04a60bbc830834703e601c41e580190ba20ee428286550a2e153c7344071a5a645f428b8e6880330d6c1ae83471332418438186fd0e0e0d841e580190bbe0e9c3b586e30772130c277912f095220d200cc7030dfa1b84a5c92b68017032c00c814b0992499c0d59103225607dc00583bf2509002e26480710a9206ac00c814d0232052c7ff811503ee0924881912b075a094c3f9800700160edc263841f277e20349ba94c70ffa428c15944c7a67a15245ff858f05664e44a1043b78a92093c1298b1f0d9e223c41786c30fde4e44a3d432b8d521c9c3704071822a132400c81f7049e06ac124814d023244ac0a583ad04a61fcc0038071083e0edc274909312a60caa1dbc07100320eb40d584c903ee440c1298b1f11d61c9c41c85110f0a0b2a195ca93168a2d645ab84c716c10b2e9fa822b076d01c600c83ad0356052c3f9800b000e045426481f70492053408c9103225601c41298429267a0b2c2748574859707dc1278253163e0d1c35482cb0b1e165c8679453082a43ec5af42cb973a0b2a08ac4c90032108c20d85990b42133c0d5814d022a440c687811902963ffc0fb824f049215ec89582530ca6531c96b832b0d9e1f2a267c1f7035609240a68119220644ac0a583ad0fe6001c26784e921261a6a274d3e50cb218e429284e88aeb3f4415944cf875a06ac0a587f3000e07dc1278249029a0464881912b04a62c7c26782cb21c62da436a844485970c6c2bd888f042a37546e593b50595132600c81ab029a046408a91032256052c1d68253294a1fcca6980070406092412788070a2a147c2908575042a3b44136888f062211e42e884c92126107c90183e70ed64f4c6c344c9840649b41e58bfe88f31a4c9348656876f11e480e43718e4e4eaa189c855076d02461d893ad0ae6024203dc521263248aa036c1030ab62e8200cc2e926f601ec0d58019084601b46b288e907220e3c0c280070a2e146412482151e8a223c950406d8032107c21182ef05d24dec03d81ab04a601b40f980c904920c4c7a28b6903221c9c1b8431382060c4c2ef83a711d6457c94f843d028e065406e93550fe510f609d88f886270dc44758727062644b406f87f3000e058c3548d950dc10c4e1b890b506260aca1b8c65318190c4e79e9387246e5284370406d8032107c21182ef05d24dec03d81ab04a60d4439385110f0a44a40f981ff019209245b4806d1b4a045408d813b26f2209a036d12906a20d1c3548129017e223c8969061076a10f4036824d090e2f0200cc2ef05d24dec03d81ab04a60c4c6b280c9049252948da8147225a04541b892a1083613247a293e5175a41cc0c88019271a1cd2264d4a51aca13242de85df0322154493f8ed126a516f66b282b30d3623442aa8653215e3cf458d44c989de13dc00c84c9166a15449b486d10b6652c2264cd6505661a6c10888d10977001c856437180f606ac18980c9294a051c08a912d236a09240ff8d6505de0ba49bd8129017e0dc472a8f45087e2eb49988519071e0eec036869a86e30c4c12480c903fe3594174807b03560654447813b211646b4174888f1baa06ac0ca813b022a42d41a883471aca0bbc03d812904a6106c1dd906706e24644266904d0d350dc60c584ef26f212ea189c1ff06250cae54e86cd26e90c4e17782e926f601ec16281ab04a607cc064824906e20cac214831325ae177c0c88f45130e457c264813b032a2c145c285bc899346d446886ba862731ac5c080dd027641843f98195000e414c0b184c90dce473435492e30ba248e48978313076e443a635c4ef003242745c0432b86e2092406481f305de0ba49bd807b058a06ac129841b07960cac96b876b0bbe06449228f45130e06548af8c6b0b7a2c161928b048b7b130c41a432b80f6106c1b88249019207cc177937b035616f419580dd02761fcc0ca800720a6058c15982150a2e149432a8e3aa0a70064829432ba36a051c19581150a4217448a184448b7b07cc1b8824926f601ec0d584ef003216f484ec13b20a720f415945bd8796106c0d591b5261e0aca1b8c0c905de0ba403d81ab04a60d1c1b892d70f0a06442de813b032a38ee99c84448b7b06ac8da8ed108990dc617483470636092406481f305de01ec0d585bd06e22e0409d8195213a05841298429025202fc265881917fe101c2368bc0970346d45ff43718b7a07cc92c82e9068e0924064807b035604a405f841b06e204ec0ca909d02c2024c40c935686e3106c174834706a21aa403d81ab236a0dc419586cf0a424ee22dec2e9068e0d4435480c905de01ec0d58253031613bc0b090b5032a04ec5ff83718356106c1e588550655086671d8b8083171b541b840918122062c2de8218a07b021c66a4c0d953e3034443904685f7) (q (ReplayFast.packedGroup 6 0x1a4c005861b0bbe0dc49104a378d2648823c3c5530a9e151c1af868d0d6a286c1788786942f076ca514999a87e09524a7c47d14dd2536a5d84f092731b5c87244e79272118427349399e4a112c72748f983fe23e2492c3c1086124863ff8a40922f076c909926b22b92456a2186db0d2523e60f6809a91d319ac29348dda8221e943e7931491b316cc9e4426b877e4a3a134c26904d6005c94648bda40a3c1a15ed36d057a18c4297487ba3fa2d8a428c79722f11d469ec8750908328dc51348358ea24584906481390262f340d08a64902706a48ab480d96f60b4c53b47cb979a29941698b6c8f0f32f410e8d008e6b0b341698b3281af152406b46fda1423fcc22390068dc71bec96546b9a4a2464a34ec14b035e5262339c0e71ad916f621282af10a115d61a584f52346431c835456f80e644aa265c1e5013510e64e1809d15a902f630d925280a3014405e4429951e089c9554071979e174c03843b38bce245a1d8c3f11ed90c5e7b392ff20450c3e10282b2861b002c1299294860f07cc15942b180d2430490e40d381a628a40d08b4e85570fec595405f80be002c08342719dc64ec2133c4250562296202fc1ff00bd068e21c84f4831731f4918831682bb01ec8c84105a8122f7a057ce03025e395a03dc56f27f101c62e78be880bf07cc02f807100f6062c08281a305560ab415780c9049203341848195008a094c2ef8191211a0c3494d815d015e52dc36891088347041402f825301920334996410580f601c40f9800b11a204140f9807b11a201c402f85c3058a002c129824f04922cdc0d184db1271068e12981a2831701ec038805f03e6094c2a88b350bbe064493f85b10b66099c50e82dd05ca4f8c12486d10192033484691910316106c459891526a5062e00593df129a373c198818a84cf017c03d807103e6002c4688267020b0b940f4810484cf094c3b585df0aa2170c162800b049e09241788fed0986068e41a91668317132ca62920081a7068c0d48a1e80f7033406481e9049e092402f825300e2002c2ef86d300f60b94069841b04cd034e005834727d202467718b2e80f7017c12985df0da61a7406680c903d2093c124878500e207cc162800b05e2024420d94131b0219a403d83cb061e113203dc41b04a606442e1855124fe13c418d800b04a64e8c1a3906b099a29c43ca882300f502468cb804504a6177c369800b05e210a48cb81910d8e1e141a38091296e10342038271232241646b04091812237549a580b081230d1c278888f20b2322c0c2892080f750c4a0a85e9164d01c602f85c303e6094c0d98423083e01c42ef81910e4e21a41249413049e032404894bb00f5024612985df10d206440d985c309e201ee46886b880e3017c12985df0f0a1b4c9d5405f83e6093c0f480c904920334038805f00f6024417280d307764c8c5d18a9f2245034e162932317462a7c12985bd09ae034a048c2b300162104178407b80be01c4066824903e6108c20f807b0e5a1d841d9805b01220aca03dc41f0846017c03880cd019207a412781f300160acc178807b101a19cc1d8407b85e2203418492e70585017e03880cd0492032412781f3017e0c1c20d83bb0f0e01ec99183510e46363ca29805f11923f3c2e58261032a011c22f8b2507124c32069c2530aea034a03dc071060e0eec20d807b019a092406481e9049e002c12982f11ad6062c133c2671dc629ba02fc3bb0836094c8258da510aa017c46484cf084a11d42dc90e8860f01ec127800b060e0d448fb8d8e8aeb4e1441a430780f60532138d04b1b4a0c0c49288dc82c72ebc6c7407b80e203341278423083e01ec396876107664b9c43d8813001e00441a883070d4e058a03dc41f084601c40668249019207a4127800b05e21cd477183b125ce01ec43d4071819a0924064824f03e6002c03887cb05ca1bf4159932317462a7c13888d10ae909c627880f50dc609c237ec423083e4c8c5d18a9f0df91f2e03880cd019207a412781f300160bc43e582b31083203450b8309855a0c22406cee3024a0c2618481948f97002c178842323e24ec237ec2530b7a21021abc00b14dd0536005922080e307cc84580cd049203240f4824f0016053414f82e500e20d5c37e82ad032a4c649b38a6e8dfb002c05f8e5125224ae49e387cb009a01a493e87451eaa42ac91f909f0cf6173c7b94357a1160d5c1568da50df90d5e00581059dc6237a038c29f2116033406480bf083e1cd445e8e5125224ae4026806924fa1d14855923f11b204146ea83570f1a01c49864357883e108c06680c904a60d5c40648d9843a236245ec41f08460c6c420c00b04a62d145ab8a2116c22d640d08820901b41549c8939921a51cd6129826706af1c9c1a84267855a11a48d9826722c9053618d81f32116033412480c9049e0b140058253017e0bc433c83570e6a053482587cb101a130c06988350b9e138a41ac00b04a62cdc4118a1f161a068c420480da8a60d4239ac4b71f361cd42e5435780160bc433c908b04a602fc211841f0e5a2da43e58b4516ae2c3c5108b611662173c1ab47cb9ca24a4495c87358abe0134034927d1cf91bf600580bf0dfa11b453746f58dea41aa37ec4b71f364c742e546e39b6a4bb235dc00b04a63a74005825314cd18e600593b08b7b221c9a74575817e135c27b8d2489a7) (ReplayFast.packedGroup 6 0x64c38584148b47151c9cd85a3231231f259dcb5705a629523c3c787049923be8688c0b2269114e8928430889f113c4779010889f113c80384531fe5113e84d844f1fe1054e3d587b10f5a42ac3a58152915f14f4252432d915e09341968f011abd22be1ae835b167622ba5d0c20111f2494a5cfcb7b04a626525a1c1e11c652cf607a843e865b2d0c196833916792e76100814a9723139c14682751cf2111c73f4b8580160952495cfff12552e0612a8b63846a080a5b0c239283d06260c281891b490c8e1918424929b1ca40d8c1b106f118d631a894c96bf08ac1138f6696b316cc59a4b41838e312c04a8f88966f31bc5bb4b3396ee093258dc02b24f62c4e8608e14944f1c1437f86f9000a002449046a19b6a2262268c6f9055e24fa1c2c219026a400a1aac35509a21a8427d8384859f1c7c1a982cf0cbe48d443946c78d8e3e622b3c567215d21de7e6847a8f2705fc0c681488edf005c003820b1199162e1fe8b40860b153c2c5936f1bea31a216dc25506de080a040c057077a0202034c2db1fbe01a4781822b1fc2151c30f821d24fe3df216dc3051f7e01a4781822b1fc2089c7d9861b0f0a3f6c1fd803705b63d6429c838d0f5a1cf43b78e1903fa49ec7d3476f80d23c0c01b8539071a1eb439e87b10e961eac85582db1eb215840258907247e3e9c14f836f07410c160348f03043a08ac7be8fe10c36485a181c04d004d0b6e16d82351efa01a410e8f0285b70c0c58d8b1306063a140f68fdf00d23c0c0f48fa7118a04b414687710ede1d243c98d2b1f9249b4467829f144e121c16d430380d23c0c115821d1fc23df490792db1a662ccc0348f03044e3ecc10e8f7d04563f842da920f0606002c43b4303860a0c0c1b9837525b6356408c9018966701a4781822b043a3f848d88f7c8d1f19ac3474b1b83d207ac0a54b1383d63862034c1f71fbe07d470c81e503e63e9c6b28fbf00ca01a47ac809b120e0ff41fd8b1b1fc101a60f9806916261cbc1bc817b1f6607dc1238b91062a41141108f7c962707cc7d3806903ea38648928d651f7e07dc0f2824f04a23f7c7ac8907086203ac2ac8fe080d32c4c034824b03e63e9c0fa8e191aca3efc29b802b00d208bc0f282491eb2012c2b0890724964c7c3bc90ab0e921fd40359137025219e42cf80eb0b9e3f82034cd651f7e07cc7d381f51c3207dc0f2802b1fbe3d6404d804b0ac2095405f800b00d21d143a590ab0ff648fc89b829f194d2cbe0fa84cb83e6132a595c1f303ea079458fcd6501352c6e3c28fda962707dc7ef4b0f9eee0c4a582d0891dc52b561f480171085268e89f89a3274e3a52547c407079529c608187230b1e165c5d04a67850e40d252cc64b0ff91f5e37c87d694831b34360882528d91a0e38d8682938f4d1c81949558ba2155c58943f38a3e145c5be895487df271c244895e87db0fb41f78eab07e63a9a50bc4fd09f630624ccc42304a9252e0ee8254924b095411d820292471b7c363885c9233070412a81e5282d245e00985f904a923de4cc842c9197184c3b58cfe90bb2e4436f46c78d4a1a8c3fe452b8e0a1c2c29592d10dc50ad60c6948c85573da476a82831ea5045615a81150aa2090c4db415f85d2095208ac2b50c360aaca55825502be0ad430d842d022a0aaca55854f0a8e1a4c30d85510bbe1c9c3638a1b10ba143c275849d020e216242ec54f0aa2449a363c2ab0c36177c39380bb0bf604541b0815f056a154c2a3851503b653a49098203260a3cb493192c9119613ac824922e822b0d84155815f0a9e151c34982b50c3606bc2ef842d0e4e23ac2fd80bb0a221b1c48b81148d8f06bc469845525ed0aae30d815f056a10c20afc15f236e1c9c2a785470d260ad430d90c3229a154415583cb00f211149278d6a8557057c20b8517236e1c9c2a785470d260ad430d90c30a22060407585510aa60f041019447260e11cc222415f8a9e151c34982b50c3615442a9851905560d8463190c3085e03ac36386d310ba0f2c465807f00ea01e40af8373036d232e374925f03d6519242ec42f06c224941d483a5142e080a3c3d20319f912fe04e8b028557186c15585de88ef321470842ab8a9e151c34982b50c3615442a985190a2a430c21780eb04aa0d6c45491b106e61e1c23b83cb298236c4203908d055511de2a785470d26154c1e0807500f2057c26694af14de03d400f415f8d8e147428c815f129612fc205840912323b4423b8d8085571a4c46f8693003e321c79a8fef04ea0aaa3c3c07f21d6538c1014505979a028c56043118016208c5ea91fb0a090ad606585470a9e0ad4127800b0d1a017a15ac3110c36177c3628785001615442a9854f0a8e147428c85170196093c06480cd0492041c10181d300aa1a4c5bb8045049a33f490192fb09e211a415a81df10b90c4612783108d1b0d7c34682f087f30fe48f3431180161e1c065854f00be002c0838787019a03242a9854f0a8e146428b869304920c441a3908d04262ddc81494d68623154c2a380cb0406033412485510016041c02287870192186c28e85190a2a29046ea85df0d5229646f0831109e2476407a88f71232232a188c31120d6248a52cc41b22e220aca7090f91cea19d46c04a418aa6151c06582030492153c349800b0aa214548c88a4108460f2ca708a6f292e233a520c54f0a8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf40c7820304be02f4889418f817a189412f4181810e169c8ef403d865a00f405e839104bd00f612f8041007a0c440c7818106b6051c346432d817a522412f431184be338c05ecce504be0f0c1e2805503a602f40c9cd65040502f61b081f31a061ad4162861b04be170c19687070776063c240835d06b62d6405e90050326251421193a3155e0c445d484c486c3097c6b283610d6b0d6c12f83c5078601540e98203065a1a321b0c25f06ba0d842aa91ff05650cb6005925304be0f14a3c8181031e051c6a781f305de0f0c1ae835b0c3645ec1a3870306ba0d6c8d5832c832f065c9e2907486bf158469e42b587fa34f212fcce506be170c12f86b50569131e50d800b24150ad65e7875484bf0d7c35a81f504be316c1108c5484bf0d7c0f986b504be34041108d3484bf097c15a835f0d6a015458d8d5b044234521dbc04b005614dc2b084c686bf2e8462781f503e62cbc92980bf04be14dc02a835f045a29cc62d435f86ba0d846ae835f076e1fa46484c4f989e2f3c66b4c4f845a32fa5d0c2b51bae0ad41168d5a86bf015463d89071a890ad60fb81ff056a097c02a835f06b632f41008c4f174251e460c8745123a1ce485583bf198a21d425382a119752e8615a81ff197a0d7c1ad85a1174228ca66dc5b31f710ad615a822b179f07241138d031ab92e860058ba0856b097c1008ba1056a07dc05f8bcf189e34642a3878519723cd46b08d8b19b5358602a804b0a824c3268cc0550096162c66b4bcf974202fc100825f00aa0d741b08bcf0456087463d8d190fd232449c44bcf84022e8405f82b504be063c0c083610a8e2f3c3c28cb900aa08746d3938918a9357e3f786949ab319f490e45e395ae178a692c04b004e19ec6924d33809619ec40f8d25a1822302685d265071133ce254925e918f231c4134b6b96d640c265cc5b324dd0ac602682b095ab12a417c8ad4996f07fc7504a73809600ac53985cf26191dee2e7877a99634e047024ca78a5e239442586e4994b18c46bb4c939f8a42bc00380091acd16b61fb85ac99174984866826c8b5b170c2d68d6504563cda642c1f50295315e308843098971c1462b4189830e06225b0c5b916c130660158e1491f3168462544d182fa30621efc70509a1020601e8080856b080447c429b8e0a0ad211fc345192502d605a83de833f067c284829a80b3016411f4c7d84a62f7a57ec1a90a124e8c0058afc85ff1ac417f4c6f8a9250824adc54912b505662d7815898d715547724c5f86b6442a62bc7071be1284e30a8a1298970bbc62f4c19831a520a498c103126130362a4947a974f153c9e645db84a62f7c862915f0bb50e7e5d3839e97d3226410a4619808242920ccc5990c31065e0cb8199033625725efc11524fd2f6684a852f03c209b25e7c5b50d6a3562589c54f24fd26662d0861503ee08044cc835b06be015492980bf001621c462b8cbd27120f0c12f49998c2a16842a3936924fe2f3c4cc8249120a484c652817f0df22c4a4cccbcf0c2a1684100899917b209548758a6897b316845ea4bcf8b4218545e787290da61c9c36580eb04922f625e7c6150ed616848b485b10a8e4da40c884250cee2f3c30a89990b4208045ec910514d12f6612a8bd5801629a24ccd4ab13312f3e0f686150b42151c9b4927f04922414122817f162710bc2888b0fa00a430a585c00b0861234e12789b68eab0acc6818221196d153677582211f1903162d785fc803b03143aa801c8997262c04e8a92877b44c492e85c080af015c7668bdf077a132c75780571d9a14f40fa8df303ca399c0fb8ecb134e2f621dec4cb1d5e00dc0158e5b03ea37ca02bc8d3077a015c2658eaf11a607d46f992f30a9a0794733405791a6154c2658eaf00ae0fc42ee85b31d75234e72d81151615132e26583c311a50066100801891a7338c265c4cb242a37ca2f8c1fd11a5132e2f88e5b09963b342a88b0b80ae087493f8e7289973b2c58584cb1d292c2e7658533004a08ac72d81e51cce269e5898d308fbb1a0409a9140899707cc0f48bcf1cb5015e30d8ecd00ae1f742658bde8fbb015c6f9861b1d9a08ac72d81f70be307945ea8eca877b07dc765405780ae3acc1de905d17d23b3202bc3c103ea396c02b85f11d5e41741158ecc8be317fc0fa8e5b040230347654057a2263abc1c583bd1d6617c40fa8e5b00ae094c009822b1d9a185c58743bd83ea396c757803704023b2c29c82530bfe157c6948b0b0fea1fec85587730fba0ef40f5825103fa399c74a8875058e02844d34b0f99620fec1f88ec71d7637842d984070b262c3a606ceed03d6399a1decc0d1d5e0ef47598c190fea1ce485581fd03d63a5473390dd094e21d4236843f1d8530661008ecb181a3abc1de8eb30abe07d472d85390b0e1a040fe8e94981b07ac1c5807d17d23b341218e6704023b2c2b081f51cb63a5401b868127b647145bb8275043a0fc40348e7325163aea5f4c1f517bf08ac72d443f887e0a84034454d8a9a2f660f98e9497ab2f3c6b28e5a979f0724733857b00ca2f3c1158227043a3b347528e730c3616d459a8eaf25fe4e2411780bf05b52f3e7338bcf0a7200a40508a72979f17fc2e78ecd044e08747528e730f0a485c76383fb1d5d2f062a88cf2908716cc25492f105f2005c22088430a321b4430b8cb48e17013493992568327) (ReplayFast.packedGroup 6 0xf522a2c5450f7d298627c8a61082e106c9238cb31bc6154c65c8db707e238ca530c4ff09f6298460880a315d129866598de30aa632e471d91b71b6e07d463f84ff09d64a8c0f98dd3229e015c6a483f5025a298271dc4ff09f2304c0518aea996738ec6598db724ca089468f4cb39966361429e87be996738ec1158cb319b938ee6d08e3b18fe08ac71ec1f519b938ee27f84fd009a0e7439c87ab045633740128e271c6735946c24e278a7a47a270cc4ff09fa436a70ad12f23de06bc39684ad28852e0e28985e90f6a1cf4926858721fe46925b7d38516de174c5c14e118b5a4cca701c3fd1e1d37d681d81009be738f41168e26886739bc2194d719ae210ea2d1c6150b4537c6439937d229137ae1c483f707fa11248274de1a4ee015c034844b05023d025c8cb9110b1375e17786529b97046c42d91029b631e9ca1e436ba8920daa432c7fd22610bb612a82ed00fe23e44324da7a636173c5344da5884a1a9c6624d958b9a45420efc1e103be23941334579a39a15e46534d8b83fa422a6c3c01304aa17e496e4d81847a09526b0cd610dcd22264448ebd00ad35de13a828f00d135b6112822b1c8d0f4e7ea83d300ae359e140806887a70a0c1e94d61a07e1b7a56ac21d1cd50c862cf824d15262d7459f8b4514421c6c07c832086fb4cdc014837c81ef0cf407b8100807b00f456a4d5f807a357a653c03d194d210e01e8842864700f419146a1807a1a82029c03d00a5168e01e85a28acf00f42b34899807a22624aac03d12a9290601e8a40860b00f41824939807a24e243bc03d10ed320601e8c8090a300f4428487b807a21ea6aec03d2969356e01e90a68b7b00f42de4313807a0c4a184c03d061118d601e86349a9f00f49f44673807a19ca133c03d04cd351601e94a09a7b00f477c4d35807a52925b4c03d16d134be01e94d29a3300f48fc430b807a0c2a4c3c03d130d207601e881c9a2b00f48204d05807a4092681c03d201d340601e94b289a300f42684c6b807a31aa241c03d090531be01e8c6e99cb00f48244c0d807a303266fc03d21450fa601e83e888d300f423446f7807a1bda66bc03d2689333601e8ed08c0f00f430347d9807a1f622ddc03d0b75332601e934c998b00f49d44cbf807a4dd265ec03d1991114601e8450997700f49754cb7807a3602648c03d1b9531ee01e8f7698b700f46d248e1807a238262ac03d1d5120be01e882e989f00f481b43b5807a0ed25f4c03d20312f6e01e8df4969700f45a544ad807a12b202ec03d00b92f6601e8ccc90c700f4431461d807a187202dc03d00b5215601e8854886700f4219484b807a212a41fc03d107d20f601e883c979f00f46824455807a115241cc03d107120ce01e8832905b00f44164825807a2092403c03d100d1fce01e87f28fe300f43f847ef807a1fba073c03d01cd02b601e80ac8fcb00f43f247db807a1f6a3cbc03d0f2d037601e80dc884b00f42124195807a06525e0c03d1db92eae8a18ba9807a4ddc4164ba784ea0a347404ba1851e015a5c3c03d2366005c5c34b9985de49a25b5c90922bd237600390ba85cf0b9c69388dc841f083c8dd4b1b80721f1a173c2e70cd62c4c9348b1706a12c4e0f68d4091bb160c6a0800b212d1c360d285e70152237443940b3807a085c1099187000e005c059870c94c70ba45898a2313ea0cf41748107128a298a589c2e905d612541268ae3020e0cf407b8a6386de040202fc03d00fa017a51aca23058e28d239ac735101d251607c93ed1445068e0d1847e920f00f49bf48f38db60d423f4cb4716de2d9c9c7898c8eab117c23080568e0f00f42a386890d0a163c425800d2121162e93690cd22dd04062c581011aca3a5a381c67b00ad04060808deb03ea162a080c75502023a8c1fe87030e0e39323aacea10e0607dc7264703820208ac7514443807a4b3a1b0c4431d2e032c6f5858b02023a8c05f83608b170404751822b1c99110e0808ea30456110a1b0c1e51cc2012c2c5410186c237ac82e810119be0e8608a8cb882030d846f58101019626da080c3a11d420d846f581f51c9a1c0c74381eb00f239842b0821d1cda42e474b81011a5e298c2ff8b128e070d840fe8dea86c30e8475087031d2e0d8472685531972337c383c1f303ca3a1c4838e608e070d84221cd651c990d861b0861b242e0874736436187423a8474b81c900ca110c74f83fb06c11ad65d394948887186c74b900508be015a1d0cbc10a8e32e410081ed03ee3a5c66f8e611c9a15146f5804b094a07fc09a8e8686c30e2c6f584431cc2241c74383610741110e6f58e4d25ea1ec43b9933702060874736920f046a16d4007801703d246c47438b7704ea153c5ec8e76874337ac97987b117b61eb439e874b0f5642ac29b804b0ac248fc14f88d307410d8674b8243017e01f46f584431d3201341b0930d0a6e151475081f91c99110e1b0824300fa3a5c65b8253088623643464443807a094c0c885df0ed614dc6f588050f561ecc63e8e6d1d3649045cc849b08021a3436b845127e611cc221468d807a017a1b0c24319be094c2d9835d822a17721adc041257d0cb61968f210456411a196c227045a3d2a188c03d17d109ce1438273051239220a2c0730289097e79a822716d5063e4798910817b18445d5405584da438c0088c8b180900f602a81d30622)) (q (ReplayFast.packedGroup 6 0x13e4205840723ba2fec5fe84b10a1e242c083412581163ffc96684fb09fa0fd4092922f09320f5c5fd4125824a022a1fac08b1ffe4b343e380070c6212b48a386750b020fd40458fff259a1f1c00384ad0b022cf4961854509fe13e4609458181163ffc31892cd095a45ac8a3454580de0ff41fd8dcc895b13ec27e84f9245e1264203841723ba30ea24cc4ff09f613f48668c30824b049400387c6824b18c47ff91470cea049424c84070901126621583f587ce4efc2dd43d7880e47721cfc689125e509c3f7800c86bb18bc674430380de00c41ae4257813e277a0f8cd430a521c1c324416789f613f45788a17013e275a037c1f1060601bc64a84ff02ce105c211825715b203fc1cf425789fe028c050897482cf022c27f84f904ae059c5754257811613e41eb8adf02cf05a40b382571ae50f5e20d84f90fcd0e7627f84fd0846105c5738c0f013e2742037c4ff09fa13e40378bfd17f2107c5f689bb013e2b32037c1f10606325404584ff09f613f427c806f1ae605a45658ad1159e2274564841f083a0fd41ff8d691afe0f742a78cb50d961a9c2c0406f83e20c0c64a84ff073a143c28683d700de32541edcac901fe2d5a1ebc00b083e2b2c07c8a5680df13fc27d801307ae027c565806f159d0f5e00984ff09f626f44dc806f889601bc2568d6e873b13e4045830303e23254568816704af521c6a6406f8116112c6b7862f09520e746bf854f072e23d412b806e860707c418143a390ee526c667439b8c3614ea181c3a307860eec045855519f235948458303189a32646548c831c32013429c855f0f7a1ce43a587f519390c0e1dd839b07b60f5c18182271aa10c0e70c87bd0e960c0a1ebcd650776331c1eb8e1887b735941dd808b0aaa13f427c83db198e112c70c812f08ba332c3dc8cd10fa61b6c24c867919dd0f6e1e183bb011613f427c85450f7a1f5470c8d97025e126422e86811b220f6c69d454587761d2c11585451b3a04bc63245458116134c29dc6d926e50e6e6b283c30776022c2aa8cf918ee3144633839b0f7a1dcc4628c59044e31741ed845d18e10f6e2aa86db194a0dbc27b8a09082e15d21d1d48901150b462878d2e83e3022c0f882d119d6330c1158227043a35fc6a68d7b1a0d0e7e27f84f916ea108c4c780a116cd0b461dd93ce83e3022c0f8917b1ac507c6045853b05a215240f8839f1afe0f6c3098d690b6632d47dc86bf0db21b2c08187ef1f7651d49eb8409169507c61d18e1903e10e7e29d81f70ce10b4629d84ff1af2157c1cd87bd0e721d2c3fa85a51afe14cc2a28c61004a08ac66181e503e631942c38ce71a720b441cf45a58a7635e41cd808b0a9e0f6c65c8d6887b7022c3db87c309fe13ec04383d507b60fd42d286411ae51606216840918f62b322a2c1f50ce114ee8bd808a87af04bc6c943c98b26143421242df81c64bba0fcc4fb17dd022e04581f90a8a0b7c22f83c92422038c11592ef19850f2622f8463192a18941158c8285bf0b7c22f8d8485bf484423182de874713fc27e83a2873b0fdc1fe8d6885bf3ed464f408b8116354c6bf81f9011615142319211195907e66a9808b0a8a07e46bf83bb078636746ec839b0a6a19ec16f41f99aa6151427f84fd0a7616040fc83c3078a365c63b804d073a1edc3e183d71b5e5214224845b22fa36f47e28dc883f3160427f84fd1ac635e41e48c61004a01341ce87bd0e9607e46308ec11a7107e60fc86718456330a2c0c3bb077e35e229dcd530a8a13fc27e84f90cf614ec1dd83c118c2118c224845b192a35bc6b985811ad20f5c3e287c10fa61cf424c88c1026a51ca2c0c40729024e7c6e8453b8a8a354c29d8d631aca08ac663453b8cf614ec16f839a86bb2984713408b8ce2022c2d9835d09a713fc27c82530832108425fcc1301422752045c61b0a8a022c25f85410f7e177c2328da90dba32ca045c5510ce215140458cb909a5022e1e183bb0116118c9698c988117154467c84ff09fa022c1cd839d009a31da045c7b70e721f0c3fa808b0b02210c68b45818abe14d42a8867b0b02118c2ff92d324fe3222269c46325a6326a25fc67109fe13f408a84bf07920efc6308d63009a0e743db87c30c2649fc8798d07011635a225fc6710a8a13fc6bc867b097e108c20b82430d262bbc0518c14897f19c427c84d304861a4c25f89e289a719c427f84f904a6106c2ef8c3309a630e20f8cce703e23182338d1970a8a19c422f845b1ae519c62a2919719ba045463f8d0d1a3e182c5ec8da108be32542248d6f105a451c26886711426219c6bc8d491a0d368622f8d629a3f343408a860b18fe465c2a28d1f103a354c6c2c4491add354e22f85449a3f117c64a4d0d8c2e1b442ef460b8c164da266ed1970742151422f8d6899672f7c6a982211a1931fe231854494c343541cd42a38e5a0a8a2a2ca6119ba15146db8cb31bc6154c65c4a61843a347c6598de31087186c5ef454594c232cc6f18545232e36122a2c54518fe32cc6f183f107aa1ecc30d87ab25e637742a381f724fe337410e8d1e8a8b38f46598de320ba361442185451b6d210e6598de320ba36146598de308b2111c4214a619966378c53083a11b6d210e6e288431ba535261cd90b7011529865308cdd1966378c27e802f0a8a361482e83bb078631fc6d08ddd07364c743db87c30142) (ReplayFast.packedGroup 6 0x9b400890e326023de40e383cb10aa14bc02a882b0b810ed632683b502b90f5e98c807d049e0f2c1a384b5019a032420d826d07ae353c34a449982ba18c42aa83b5093209b21dac63105c3195433582e5090211e20aec6db0d860ed426086cf0ffe18c432681c70bda17e40ae90cd09a60d1458b82e103da256a269c2e709a609520aec0ed21122cf40ae844089a74eac32e44c1876a193436d863104da00248588411a1c63ffc00d43b58c6219541da86db21c63ffc2aa801a876b1b6c36783b517fe45349d843b58cea07e48f890cd21121b6c31880ed0882464420886c30d9e0ed40079396897f1c143088d81233112e62f68916896b033406484688967401c2258e8e896340242258e92895f28044f882d513d912b6101824b1ca5126600490ac8903168454e447d846e08421fac253002617b21f8d0ad0012343a1ead1e1073b0e741ea43d780b63f3a1eac4d5090a250a1cec79509aa0b4c242884086831bac301432f845e20dc2fc42cf84724e1a037c06f059d0c6603791d481a301bc068425780de1d920bcc06f02f107e636786c3084905de3cb844282e31b04212416b8e46248a0a9c04b0ac2054a0b3d0111e160a0c7d041258c6a234205ac549104a14ba058c5490ada355a045c60b0ed61bdc3cb879e80df05c40458125016a059c287816b016201bc2308c9e82e3111c037416b895236e433940b5816202d40374125816201bc09280b588c202d2092c16702d613ac28680b100de022c0b883f107aa1ecc3d58dbf08c2111c0928c9f0a92187c255885126de02c4656822b03ee320a0b5c16700de13fc27d817107e205aa0b8c0b100de118464d416b9822105c5f7416789f213ec0b38c0109f613e40b38af909fe30dc20d82571845059e27f84f902ce304c0b5841b248d05ae27c8bf102cf028c03784f915be0ff40b380b10716022c0b583d7200a12a4a458cac82d713e427f8aeb08322b420b3c4f902ce094c0b5841928ba094c0b5841909f226fa0b5c4ff09f212fa0b3c4ff09f2059c60984f902ce491c20d8bf082cf022c1fa88d90a890496058806f08c232a205ac459194502c6037808b016a049405883f107fa0fd46d986d709ed02c604581f90c5e451c0b38125016a13fc27c8c13016205ac8c0818502e218bc8a38705081a12020b8c18709fe13e4609832f082905ae09284f902ce02d40589191177203c4045863d0de605dc0b886ef02d502c609284f703f2049427c84ff1826022c3179147016a1b3418c881d0162491a18cc705081a47bc08341f982ce049405a80f101160c640fc83410d8213040c284f909fe304c197847c868303c405a812502ce13dc0fc432f874a2fc20fcd1a309f22ee4045863d0de605dc0b886ef250e05ae615832f15bd059e09284fb09f2300427d84f9024a13fc61b80b508320f5c611412589fe13ec083800b02ce04944e98ae9013e3042092c167020e06bc05a86f309fe05dc0b886ef024a10841eb88eb15b2305c1a08b66824b022c08381af024a18bc8a3841d11d6194a092c08b016a041c0b380f1024a13ac24c839c824b468c94384b9024a1bfc897416782ce105c08380b503f206bc04588eb02d61266329841d8cd238520b5c0f1011618f4379817702e21bbc27e91db292630848d18bb702d507e60b3841d016a01bc1f883fd07ea36cc27585de82cf105c20e8107035e002c05a806f011648e40b38f93225e1be4288933f03f20fc41fe8db287eb01bc1f883fb1b510f5e037808b07e20ff41fd8db3200a36a2092c08b0c7a1bcc27f817702e21bbc27e8ae7186a0cbc5de40b5816a049404593bf229a041a181d14f020d02d609283030a8a13fc27c8c13080e102c20481250606151418c806f0716022c27c83d7247212cc25a80b507ba24dc24c8a690cd21e5c9ad803907e9126627c89370632022c8f787f115ae15241faca8f17e10f5e20381250606151418c84fb09f211eca4d847d28ce1bfc0c284bd1886125453a439788f64f2c23e431989fa13e460d4303811616cc1cb854f060618bc8a3923906ba12cc0818c7b0bda4da2181c08b0b660e5c09283190606106446c43978a9e1b2c30b85d88607022c092831908120c0c1eb85b30a9e0e5c36c86bf020631ea1ebc4fd09f22ff21cbcd9f01150c662d9854f27ae1782181c08b083a2362092c08b1bb6049420484070632105c20e830319b60e5a181c06f07fa1434045844703f2363425784eb060621446de43978116376c1eb4319824a022c6ed806f09f613f427c8319183630ec1fe83dd17fa10647dc84988633049420384090116376c03793032936519c37c893907ae0ff453441258116376c09280f1073a0c641cb84f909fe526ca338c39092a29b21cbc0f1024a022c6ed8319073a431c981949b08fa18ac1cb9129031a0b441594319873a164c59283f50a1e143418c8db905f20c8a1fac08b00de13fc27c842b18260ff41eb86d70b66134ca4a431981162c948638593063201bc31e86f309fe05dc0b886ef0a1e1434275805b076a46dc1eb83fd15b22ed460b832f865e05aa1ebc49900dd0e7627f84fd18660e745fc412580de022c27e84f91ffe4b340928ddb25761f1c00383d707ea101c20b91dd18360ff424cc4471b810fd659283e7218e145c65291ba87af022c6ed84ff09fa0f5c8668bf887af022c6ed84fb09fa))) (q (q (ReplayFast.packedGroup 6 0x4c8472f44d383ca397a260c1f71c9512d60fb8e90886f07d421b44998d961092234c00b0026145428f8b4283874d7c0e144379c960db64218ad486a735941158e4a85db1a142dd80b4854b126425a89f284b7154c9d2891883cf0f14a6741378d821b34212410d9632352c67b408983fa1a32037c61f08d1019e03384f91592019c0378adf0112043424b89f481533b641168ed48113019c33c80a900ce01bc24b8ade80df019c0378679011202a627d89f481131254033406f88422ae409b810d2512019c38d89f505b20db43d188030f4a1f3c4b9841715b202a423688a1114a2b8404485e72452465495891490b4e15f42bf839924ae021c8f887b70f6a2a8c3e185130d3e01ba09bc42315be002c9f7406780ce4fbc09b82ef15c5055e8659130826f019c9f78ae305ce04dc571815715721cbc0d682471592002c03f85a105da44ac8988be882af2b8c09b8ae100ce14242698156826f094409b8ad908322b2209bcae30e56019c30f8137058a217c0abc48515b504de129897300ce2ae4390859500ca2b24571858315462ae403390ed0f421e3c30f872b026e217c56d848d0cc627d40e988f9040504de571806705de4fba033cadf0982019a044c97315c21c7c2ca8ad880cf2b7c03384231591019e5708ae315be055c55c871f086e27d445088a512e62b240f382c505ca0e0c55187a10f4a1e8c088878f0f9e200c03391eb054e0a942b28661082e2b649589185229248a42ca85a7252614cc5c1406795c62b7c21b89f515c2055c55c81e7058a0e0c3d287cf0f421d641728aa302222a544b98ac903420d4c45088a504b62134244813700ce105c56c80a9256246148a4817901121c2a0f3cae31592168421b89f50e5a217c2448ada82af06d40f38ae5049e0bac1238973224a2a1418d8156886f130421b442785de002c216807f0a4e109c2d08f8b22ea45ec46483ca886f2b840058973086e2ae40d29443098613f457285cd09ee0ce4378941489fb13f456482ef288601fc2d08f8b11f224548028b63056513f65c28437801625cc0d78d2704a2091c18d8ae1150a10dc5728157868a23ac555815715b913ee5718ac905d206b403f910309f3121c56d44f78b9a46ba21bc1e715c61ccc5648417229a2b6426185e7152a190c1b1441da9222cf48d14363a33e0cfc88f921e83cf0bac1239125150a0c6c2f4919f1002202c56491171f16130c63c410d80fe2ae40f38ae30cd23e4c1b1872b2316108408682c515be038c411861125c2446421241e7883a2ae2086c42115be046c451814b028e44b416281ad1572208c26192e103ce116c22e84910d4e043421b805715c64ad45ed441d883a124456f441d883a13062108ac8883b107416a8a94883b107497b8065001625cc26084f715b1107620e84f7882e2b2220ec00b12e62b8416288730f4a1f3c3a981af034a046c56c80a922921304958839900ca2b248f194670c32051a1b1cae109a610741b144d38236002c4b988ab07322b7c2698ad921ce2b22269c1a50e3e02a42f3914921fa44043e687d10af61e9c439943d058a1adc96f8ae4883b22ac1cc8669001625cc57081af083a2b6421691491b961f441628984883b1cb40d78f93082e107424e436386c62e12260c1a50152165486f88530dda1d3c57187c9238222aa187c30f238512e69c98c1f090a30a225ac0f901fe288224cc0f901f62a4a240c1f9280a2f6a0f8cccd104d071637d8705109645a2062c0c5083e1202062c1c504a62d840f8856903ee092406282b2838b093c12981f70be61024206916903fe07120f8c1ff049e07c40fb842b081210340e241f18df61c14100825303e24e6c3468690838b338c100841f0be6002c0e284b50ffa433c24c862f1032526c24f44b5a75e456448e90028933433c47e84f6838b071443e91e1026a21b2240c24904a607dc2b485fd0b720314159842b019a094c0ff85690bfa16e4384824f27320d1ca2090cf0db613d4652906a88d32c7c1014411a4b61a4a1f4c42512020fa21f9c02927a10f567fc902d20a22792028c40b00a10ed61468ba086170ae40ca42ff835e242a0e3c2cf1066005c23e846882bb4cac49340bd909645a430340b791ea014204bc24f012e18c4657800b012e092405b82f1055a2df40668310816f07cc02a82b2812f015431886870e460b941368909002e0c2a02ac6310db6015417f80bd1636071c04b9317222e0dcc07290c9029229ba04bc1c7017a18c498c815d0932015454e85d105fe0ed436d86cf068e4b0413283d504aa425c03c94e91a5a519446680b7258e1c14662809687ab057402a82ff038e02f421081eb226a01fc53741c783fa02f636c86310932015454e82ff0caa155c29886db017a0dbc0f492c105c60f540e343d79d560ffc75643d5820e09842308d6d07f63b120e3c10721164b042e582611f364bcc0a988d508c235b205ec63100aa2a7424c815d07960bfc32a8557038e1b6c36786d907e6080c0ed82b7017a07e21dac07d07960334064841b00b63f040ca42ff8db61264208405582ba18c4240864d093205743678631038e0f5c1da8ced068a12e431886cf02ba12641eb83b504da00240e886c30db2193467682fd00aa005c1a290e326023de436d81c703f22f6c47f82ff07aa095217fc41905fd0f5603f81eb048a05fc28883d480ab) (ReplayFast.packedGroup 6 0x1dc039826f0042099447b426f802e1dbc137444588d20c8436e81030dae104c07584378c1a2e5a209c5a10d1d0c8636283210dba1b4436b8413031e253486787ff001628ca209c321031e1b744a686d10826147c28b85af00164ec4477891c8827045443c432184a602f20c7c413136e1b744a68c7d0016104c36b818f0d26186c3b581910da2465c51b93b110d204549b488ef02ca23c431b914b13460c82209c61b01790fe65ba888d16f50f662098066831f18540c743c9820e30fc052418f817a063a1cbcafd10362b020c7c6d10d8a1fbc2a38d470c2a063c2188397001647dc41f4397818a315a110cfe304423e020c7c9b70dae1b7408182530322063c8cb8723107e19a44348d0102c90df62ef866b08a21a3a1b6c2c51aee52a2145d3c307950a26145828900ad02de00985f9016d0426421861b017a10b4218946529560952079c129019e03cc08480a486c3186c05c919681a3034439b435599e233b447280550a0d0c8e20b83c88127164c04994231b720c8a01ac037299100ce01a803326250d4e85b8cd48603147c6c1426b8fde351a088cd6d1cb20874738404f85320ed40884027809e171c0134267884a0c04419425f8e2e0d52092c12516ed08fe149829500ad075e03e841b0bbe075c1df823f0492097a11fd269047e3bec7e7425f8172177c08a85dd0b66182c3b5800b017a05641338a6f0016093c7f7810d11de09ac369825e821b04345e38949230628e2135c1e52269099e0ac8bd483af02f405c807d0796075c18d85a10af604542ee85b30bbe05644cc824f001609247f78a6f14a24c6c9d191f10ea204320ebc1d700fa02e41e581150bba16cc2ef80b9017a097c4cc41d780fa02e40fb83ca817335945ef93ff16b2045405e8159003e075c2178b3927fe177c3b58b350b620eec5ac86e90172099c294819120ba0f0c5d882db05d6195466c4267a986099c36586d301d5075e00f8b350b6206449ff905d022a1a345ed8654830722cc537401f87864174a6781d30ed6177c5ef83bb27fe2d6408a80bd02b2170c0eb842f16721ba40c3817f075a24948c08807228a0dd458b916b18161b640c188df132e310400f86230e2e0fe20ebc3c320ba533c0c885df17be4ffc05e81590016093c06680c904d61b6465b8f8b03ae4b4c1a3888f02c20d4c1e9824d098a40321a9ca1b0cea29ba135d05d01920334127800b299e2cd42d88bdf07764ffc08a80bd02b2373c13585db06a645ec192845d06c10d4e00581591f1653aa135c1910bbe287407a81d706b63e6446f845116ed075e15b84f083631fbc42a83ca817b02f403e90050d1a02f40058107017a1e1480281d71f1605640c8876b001606c40fb94e4836334340d88c7d02b213bc94d81150c162f6403e841b079608fc7c5800b02b22d4c0028009099e09bc33a8a1b134652ba11fc203049208fa0ebcf8b1a1a06c463e815909de4a6c1e192d31aca2ddc3c340bd82b240140eb81151a1a02f43348f8b0bba16cc3058d0d04862ce42b3818717ed0566210836d02b2108c1be912504aa07ac1a9826a86fb07f40ac436d82b207f41b686dd236d0db621194ab02b2108412a81eb04d7108408a91b726121c9c5944159884609ac08a861b17be46dc3058cb90ed606442ee87271096056436c86dd222e144412a817b02fe4d0c6c392130d2619dc1b683bb06f90db634983cb099211120acd1b70e4e108c08a861b0bba212c0c88cb917be004c1358159224a0d4c8dc851106da05fc12d436da29e1c9c288817b2276449420b8203212e252c1b6917b07963f3c1cb8fef063e3dfa1cbc25f10e10db6393851102f644ec892836c86fb35741cb436d864a040422e8dce86a7108c13581d7200a1a4a0acc423022a46dc30d8cb90c162f7c1218159222e0bac0eb415980261dac47287270bba05642de81f30322361c0c3817f268614446ae8dc325a640a46fa42a780fe44aa135c6150a8e09ac211927f22d20a9c88b851102fe0c6612a81ed0be90a9e21186150b42075a135c6150e4e177a11fd16f08e6162a0ebcb0f0bbd069e23f847b024609aa00ec1a7003905e611588d482230294088845d2021044608883c3078a0eec80a8e2302f235947884179814a04bc7fe804d0392009c1be874507a61ce41318b3d2015044608892151c45044668d8065232e405c052812f02961a4c52a8a5f1f6a402c64983f72001029605281111d1205e4749861b242e075a0bcc11106a63a22088c1111d2602940bc836d1c964e940ebc7851cd6088474341798222186c749411182220c646f4411183ae3a441fe80310a7a0dec64792f304561eac3d88e4b21561d2c27b81e50186030472f81bb0ac23f0c025923f2496348403581110cbe08bc99282051baa4484745877f0f06021c3c781790e6e036415341d784561302052c3191bd2029474984fd1d1200c427d81d71d22389c3d6873d0f5642ac29e8e8f07f62cbc0f284f71cbe02fc2b0924b0b0e08bc33c82550cf6015c3298225047e4114735431983ea13ea0ebc1f709f5029627d84b509f6154c65c8e8b086e37a42e184fd1d123a3c64784d3010e51843d8874d014a1eac3d990ab0a6e00c41fd856100963f0c990923f03ae348425287170182044432f85e90632368c2d583d889fb359427dce4b06db08ac1b68e9289f3348c92444f783ca)) (q (ReplayFast.packedGroup 6 0x2041e3922320e2421c239921d0fea1ce485581eb1ee64374253887508da10fc84044738a7e5002182caef090e2b9a0adcc45185d048e091807d0d1a01f412980b908ee0f2c18286d90dae236422881910ed6040c2988903250e056c2398d0e8a630c1436c86d7084631f40f99108860b094c182447783fe048a1ecc56d19fd0b6660482d9178904360058253021a21c21e9c1ff29b10f461ec85310a6d0a461b9825484ef0f4c13b828f052103067b5824c8127024c01d80c119ea07d41d640c1990a024e083809311a5026604c80c08127359420b81f703ea091c0da87330a224494a55825107961694349847707a2024c254882688ef07dc34981f5048e4494a5583330b56029402b813111c608941a290450eaa11da2d5c94500cd169665f8fd68127024c04245a3843a0444233826085ff44ac1d682fe8b3b1f9435486970bde20c21e8c3891d9e400c1e88e108b0716742c1458b99a60bc22c1cb8d1c7d15be2af85611edd05c6625817084b335dc12c8206843b24d4115821c888351bc2b742c188820b022c0c5551e7d15be403856f03c515fe24d903c882720bc06b41d7845a4fc2091c25303ad031e172841280a3031c02840638246018a0a2c117028915f629a8d588ad3199c6af4567846a320223ec08d08f90fce01b83f2838b18240e245658aaa4d620c4c17b031115463078b60856f061c15b446985c611a2268c63309a110f665f852e827b04f421e41c1838225522a6c9210849151618d895280a7023c02945418a92290229ec72310b90ade0bd8d3c84cf24fc15b8266852309e41488e4884ef015c034827707a514ee04e89cb0b9a273a29bc09d131914c605183d88a470284051897c8a3b4ceca0a45078472085c352842489c31c4c9744343818a10b20cec343033a13842e68d950de243da073c0e700cd0cce1998a5489ff019c083851c8667019c27f842314ca288c26d824f148e0ccc8d444ff8966257a073c10701cd12ce04e8066893f04bc052428b907a149a0b4cd1b09fe0a2c7d68665162a0f14349917b0296141c0b48dab0db6019c892852282d3052c88b806707d202940b484b28517346c27f869322f60f140a583bb0516127a294c493148d149e2e591e1025a0442291c3e90a3b25140524513848e078a283ca0925be0fc227fcce329121a4a27eccb10456089c71644fb88c2029227bc0a7034a1c7ca1e87510f3a15ec8838523040513c60e9889e88cb2f9c9b18a2b05aa29f2220d15d0cde36621fdc19b034a25b21f4c80f0e6a28d21b6ca0105a62b1210ec21d1f2d0d769ca8d0486531cb42cb87970ef9088620483e884133f4c756846320d1074609d8141032906fe018802f004a37f20dec5150a42199c23c418f8b1e31ba0b3c62f204d00b6018802d211648ec0b38d8b006200b4208908a82cf00c401683c5211503ce6b08350805b00bc0168e4e81cf251408040d586da059a068c1c9243608744218e0c818710948988c0d0d2103065d4844081334d44073408587c63e3c1f240238c3610b40ac842e803f021444280850046186c0608099003e030c73d835d0df9030e04280230c36026400f92750182030c10e84651f05030e06080851e16008c30d8099003e49d42ef86d908ca39ea00fc551003e0e4a04cc0230c36030c2ef86d9010a39ec011861b0131030e0528085018249d4061821d08ce3e0a061c08524ea030478583fb1276019a042c0230c36030c29d80c319d60294011861b010a03040688467044103467748fe68187008c30d80850182154c8df8e8c8183008c0c78c62813302e423191a70149021605c862480d700ac29e877921561ebc3fa838d0b9e4b52011d1e100d60ca46558d6503a233ac0fb81e52466002401180a51e9a515c8f680851f0a0894809408586f6012c04c90ab247e0a7c5d68085044a1c3c06a8fa481331d1427b4085809606ec1bd8f871eea29cc71380d50132456a035d1e100d63594919406b89e247841bd8031037e07dc0608e211f0e404c0de808508d6512c01f820903ca1de47a68749009601ac079873e818347840df81f709e20ff41128e0d1f0a4bcc3d590ab041202941fe92f30f5a1cf43d590ab0a8200c41bd91e103ca3d340dd8a73009648fc46080c3013203040684209a3c2328414f81e5247e3d320dfc54100620dec27891e104120ff41128e0d1eea06fc31381f71f0a4bcc3d581e51e9a15847e185c50fd9082627891e11f4a07dc3138f87037a38842a0803106f6478480981e51e9a4bfc025856104121da43f6874b09ef1eac40f80a1071913c60fa91e089a73e34113854c899f431c2df8d0287ff0ffc03344c599fa1a4c59944c182023e7c14682771de512d6a0c822d044e3d1a039c07311c112668928731161500ee01d803f0295111631880550cad060601285330301095e12b8781046110de294851d0bb910ce35f849882bf002c0af427f976209fa084c10904a20c8436e84528213042407586d70d26286c0c74109864207b408440eb8dba040c36280eb0bae175421940eb86421b7436b844501d6114c21b83210dba1b5c22280eb0b3e063a222c6d10d8a1b5c86787fe886f1b7408186d708d210dc2228b130d1d111625a84450dba22d4190927f04aa425ca32842c896b11142d186dd116a0c8408185190bae154c84b82552332457410187052552) (q (ReplayFast.packedGroup 6 0x18f42bd8a39059e3fdc19a86db19de444425842cf9472204c9d98c290bb62e6a0cfc0dd016a030c53480c301ba007405a8a510c3e030c05a80dd2636030c06e801d033e0c6c2bd918d0f46200c2e7860083330d0c061c0b50ca602d42a49209003a187c41786db0d9e108c2c88511068e180c0098e30803b091c00e81990e66030a0ccc343049e187c00e8013016a02c42a483a281831494316863125f50076123824f002602d430f80b103fe152400e8345228a44940bd817f085e527489d86311baa3e8a00ec247049e02d430f80b101821b6c88b842f003a0b3c0468210803b030436d911703fe037405a861f049e07dc045824705da15ec00e91e0818307fc05a861f0162093c009912508622df40cc401d92a24c9c99480c1003a04d45f140c18182175c04e89fc868702d406e8a6e85db07fc2a480b503da093c009920916fa3b7a15ec84900f50a1650d82e116fa18c42ea4199816a03742a481990c5e21dc53740d7891212544ee40c38c3e02d42a4864f01ae105c65f40b58c3e030c15e80b503ee08042d0808b03fe152419a828502620bb42f69117224a522436d84450cae18bc5c88b6e866b0374083428583fe0a12061c2bd0026337c3fe86310c5e07fc2c786890d0a030c0fb85a101ba50ac00392db289e2e4426542bd81ba041c15e43018b9604d48f042bd816a163c0fb82010b42022c0ff80c5181a149a0cec10702b502d62c7868501ba15242bd80b50a120d0c1278249078e4e8c0ce82bd10d627c40b684db06010af61a689ed13d60cc441a419d8a124e8c2cd819d106a0af419a419d94a606744f843c7949e0d344ff436b89ba0cca1a6c4db12510d0e05a850905db168421842bd833a27aa0b6c8fd0fb502d62d080b5057a05b4127843082db168406e80b5057a29dc43f831b0b1e07dc100868503fe15242bd8a4d05da09240628a150f2e1a640ab816d14850bb653b8a4d0e3e21fc4b184f7287a28543d185e11006507453d42bd857a0bb219aca7f0ea22862176c5a10d0a1a24a06842d06861b6c127834c857b163c045868901ba107c00983331a360af440c840905d90af606e81070db6346c19985a1011607fc27a83c70f2e10241528ece816b0f4c05a85250a8202fc2c785a10d0a152468e810328c61f6a05ac5410a7e040c0ff9125097a163c0f681f70d0a1a2406e85490af629643fe82bd016a18c42f2836b066a41dc08384c0866b1c7c1638605147e202419a8db086d728bc1b58a1e8a8312f40ff91250206163c0f685a10d0a1a2406e85490a820af405a80c50ac515060458cdf0a8117b612a8905085915060fb82b28a7f12f40ff91250b1e07b42d080dd0d0a07fc2a48a3b128e243415e818512b6337c8dd44bd83fe07dc0458f3287a707dc04581ff1e66168406e84bd07a6197225ec0dd097a093c26a44bd81ba27f404e8962803b17a4053801c81f34e2c07c80fb15310c06508913c850b127c29f418f81763dea06ec1f703fe2e74142800b01ba187c180818f26d50c0614280dd097a0c043528796897b037430f82850016004c2a0914f0861037610081ff22560a1430f81ed01ae350406e85ed097903760f6861f01ae35047ff858f0d0a1a240ff83ad2256002c0098549035a126406e834f0d5a51f443d45ed8e02022c7ff8351062a0b3c15944bd8c3e035c3448825125d0a161e184bd0bda07fc14285a1040244148ed81ad054e1644123808b0016004c2a48dd5023a181c30491170971182689488b509e9181e40c912917ee14341bc44bd8b42194c2f682850b4208040ff82a70016004c2a48591220a476c04581ad228a1ca44729129229a12f42fcc4cd043917ce7b084471ec50a162fc85f30b42002c00981ff0a921d5c045920916fa468468a8c53050a453c2a08239056517e62f681ff0bf244ac06f85008bf3002c2f986cf0d861fbc2fc86038026314c1a38239041a02d22fcc5a10a92482444745db8cbe176a2f9c5a10ca517be3288ab50c5a0c522f6c1ff08ad1786325832f0fb5176e34188111b110e8e67783a28bb3105ca0145d785ae281a2eacedf1435171e0d2819b12f516ce2f390ff232900ce0198e4e8b5f23ac9a3453f83ee03446fc418f802629640c785f3068505be129801302de1e5a0a2d06102890226329808888a31684175905a886f22e422640918c360242219c0ed1065090e473843283bf46441a340918a7e090c21880890a9e048c1218249049e002c21b85df08a24da436580970d0e0bc40ef80908b4b15848e2456d82a62012121c115048615b42ef87270dae4eaa2b6c0890487169412185df24fe10b45d882eb286615b22d2c53f232d15b612782dd05d215b40da81f304a20dbc1238191130e242408388d1099515b61278251086114fe05c82428a6f0ddc0db4531a2e60f9a253c3250d522a7a243c72314e21fda0e2c10713f6029204acd651e1d023604680950829022e30f85490116071430f85a118d21b2c2214477828206da121c123048510fe5798b03090a2bda1e3c6ab0d5e2192040c22b040d01f690a820100fa421c04080cb03fa488c34980a11385020683481f51e9600dc0a7838d0f5a1cf40f58f7324f6020203ec07d03ea3d2a040c1fd202d01f603f807d0402421a03ec07d20d207f480b857b0782488c838846118ea015c6bb8079257d01f60fe901700fa) (ReplayFast.packedGroup 6 0x38847fd90170a6a0ac40148094821b04c468d815b01961a3434980ad049e09240d988b30219017e02f80ad0016094c6d3405f82b604c468d805f0d2506862e68c1682b7056c12781310776106c09180ad03420c6c16c8723094e0c943728e75083a13ba16cc1a105b2093c00580ad274604c420d825314a229bc98d83371166173c449941104924fda16cc1a10636056c127831f0d5202b40058a69215a001c0ad8d650aaa04c40918d1b02d22f6c45f832f27220aca0d0c15b019604c4091917b1aca068419086cf00aa1b6c12780ad05b20c341a38687215a001c43d906b0bf10c86080812f09f90686127800b015a4e8c098841b04a60ccc0d08321098646a452789f107662922190d17b0642040409880ad0836093c00593a3066606840058253250230fc410886113ed0c8605681310836093c00593a3066606840ad83bb1a360b641868687117e42b40038cbd03be4d1c26691a90f290c3612783bb00160bc48f881b285b3056c36186cf1aca1554098841b1a36032c1298249299e32fc2b8821b85c240ba0adc24f06a2056a0d0c00b04a6293453b882114d9056e056824f22f604c41dd81231a36032c00581a102b60cec249859a82b71d1c0ad86ba836702b41ab41a182061554098841b04a6194c68e8c730d16092421e41318262032ca44868c8263346c056800b291228da056c24f084602b412481311646107c5f5825317e62efc005806725f21e7488391c3040a2cec00f4131815a04c45b8832106e104c6056841f034204c410d82490016108c16c8a0d083e295c05581b304a6093c522939d14ba068405680cb061a0f343a184f10b650c36211800b03660b6452f824f148a0b5409881a10492107c0658f3904320c3440a834c85b304c405680cb070a032c20f81a1015a431c18041318366068405682490846093c20f80cb04a6346c10181d328d60d341c182d90b9e4844098438384a602fc1c185cf26910e0e8098e211ff63c3c29c8025263a123c158434d8016094c5228a5714ba28349ce877a861b053c1429258836706cc0568423049e002c51982d1962a19ac00e922c83670684056841f0366086e80190c723c106ce0568d1b069a1a4a0d0c21b0342108c056824f001607dc58a8a328343032410d81a10a1a108c31280ad0366107c0059003074212a416888588437108c312824f015a107c005821b123a097680190c7003d086e21180ad083e51a48f886388343108c06580ad0366510431285830436002c0fb905f026a1a0452f40ad88460e8c00593b1083e093c211824901961a341d181a1078e52242868091058a06cc00582e50d0e02b41c1830d04ba002c1298a4514ae297419894308707002c12983830b9e29721c1c00b04bb041c27440ad801633142dd83e71b6a02b20d0c2c50016094c1998bed1236247c5918beb177e2fcc0d08383091e17a405594110f421e945fa87630a661e3c3e782e5080646945ca8b570b4e157c8f5825d18d90f1e0d9944106e2194c34643a38746108c065868d049e107c00582f123ca025c32943a381961a3412481b30846107c129872d0d0e51041d18425273232fc45685af120d0e8e34682530e5a06cca20868703fe4d741d184ab289a241a1d1c68d18e625021d0c593164a0f9417c8db9032a003c00b854c86db37ac9fa417991aa05e446b434d884652221a1ca7f0926312219ac36f25810bb602087c6859b068428e42979e661a0425a4289969e2e7c4238b1084873fdc1d08fee84373fdc63e801e833f229c7874157839208ac709813f851a09d474141398ca602de1738fff001604fc01c814302161fcc00b80df02ae4efca20813909d6192c3268f3d0dae1b046dc80b70ad220c423e85c082af067c09cc0390216005c83082e71ffe33ac005813f0272050c0098156833f00e408580e301be005c09f87f305ce3ffc6938ceb0016050c009864b0c9a3cf405b8325033e1b5c1219477099a3e441e8419f827e33ac1738fff00721fcc08580df05663cf423e41579a3a067c1598311042e055c498419f9a3a292c9b94199833244940cf821b0512366c96d80411aca28f4a754289833e086c6b28199224a53940cfc199224a06b424c819f00fe440c1d690eb1a5e34d434d843f21260cf4871890e8437041c0cf912314d60a240cc9125295d067e22b8498817b02f421841998d260376175893d0b42187c22940c38186015c14a8de481870a4c14b8e06816b02d454889ed059a2a3205ac0b513e20b1c4f740b585a60b2455040b189b212bc16b836c803b152405a861f003a030c08180b1011719545be862f10ed00760cf81c90332022c0618103003a152405a81ed01ba07fc5378417277e19542218b7d0c6215442ea821a859f25844b342858332037405a842314de07fc05a81ed226a06642118249033e072404580c3003a0434799419f866a067c0cc83c303fe07dc27d8f06833f03740ff80c3016a15240cc8103003a07b41424199833202d430f808b0a92351c2b587a9018602c406e861d2762222c9a34199816a037491040c3816a187c20981ff016a07b40cc9135003a037450d82cf033e106c061801d0c3e02d406e857b05da0ccc9d99425092e2112176c1ff01ba0b3c1e1808b018602d418d801d1fee130c8d48a50859f07fc2a480b50c3e07b40cc91350786022c061801d01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x4a4115803125ca1ec43a58c65040e14cc1fe84a5008e1eb439e87ab2156002c78a82630b1215dc0f185ff21d6425a103c1e51e0905ce80b82831f490206103808102e50a2639284191b490a1620c899a84fb186c18d859d15510256083809484e707a480b4257803a3bba129cad3013a017c4e0424f80be10c2124c01d0405088e2998025134d009e01383611e3d009e0139489004e484468d8248804f48546fd83c303ae14cc01283bb1e2a1f7478282530ff2009c1118f18804f07a40eb92151bf63b5480d80271e4245ec0804223a42a37ec1e181d707763c54129877904c6093c2ff80250a66088c02f8c931e2e0fdc04385a709f21004217850d0a1e095c04c925709360d4a131c22f044a492c77082351da9095e0eb8489141d094e111921507860eec78a81d71bf61eec3a0925704c611b478c8c931e2e35c41fb857e849f0f0c0eb83bb1e2a14cc3fc8d2884473c6c127917d0445093e2aa845b1e41092679081d7242a37ec08084c51a4a07a476a42239e3620ec1ff41d784463fa4048904303e6075a111c1e10202088c23090208467069418642238446189411181e1058a522426242238446032c8214223a42a38ac1dd902b009a078408082f51aca3c720f0c2231c560784119904303ca3d94025824920420ff409a88ae849335940f04233a5460782111c1f503c1084e097810083c312d442184d283bf3bfc0e0c22b1fb906ce1158ec882b70bf40e3407780aa194a039c077035e01ca035c06b2495048e5be81c0821b0d6412b40f98b3e002c07c8ab705aa10e207cc59f0016132a069c52103c21962066c8cf22dd032e30d80b88193130413980a5052609f4778404f809e0292063c54308e5031617780c70b420312063c0c50b021a4a062c0c50d264f3c2aa8395029503162a58393029648ec20840bf815a3ac4231906c815b112c2248056812f1d5471b84631bd90256152810081130d2c55a810080e30ab4616405f8016017c04a83330926025c02fc05f011201c412780c5015a002c16281230e46358426180bf2352135406382f70d1e043436340bf8636129c5d14095812a025e02f80ad0196002c34680cc812b1cec044405f8112034c064873b0192034c0058071012a041c044824f018a017c05680f90366033408080970d0e1b6c1a381f907da02fc17c40c981a6093c00580ad00e202549d181070112056c26a80f90366032433581010b9e07e42f2941482b7034c044815b066222020adc0d3001602240ad849313d9056e19b886081a7093c056800b0666034c24987ca81a701c404a80670112093c056800b09fe34dc04b868716da06cc3ad80e718461b6c1a381f903be02fea16906a812b0afc09180890016094c04a80bf1046137c583849713fd02fe12980ad188e02b4129800b092a29da04ac123012a106c04480ad02b602fc2e7943106ce092459340bf82b6048c04a841b0112093c056800b04a6173c19880d3017d06ce198908282b7048c04a841b011201c412780c50016208c16c84df02b60c6c73a832482b706a441089f7092e2bba091c089049e02b40058223102e02c443080fd866e02c2066c10701f20292044c24f015a141400584930666124c005824f014627c2038c071049e02b40058089019a1f2c127800b0a5103360448071019a0b4c5b980cd067202241698071049e02b41d340cd80e2002c19940c9815a002c129880c8113002c0568071049e204c199808904a6124c5f88bcd184e444420d94150bce304a044c08900e2093c5e9408980e2093c05684d7011102fe1fc8b4e8113138c5a3833916e501c603880ad001602245bf8493145d0226038825316de092412780ad0016034c12980bf01122d3c5a88b0d09ba17a46ca4089867203f4144407180e2093c0628089019a174c19f80c8819b0224038824f018a017c0669003003e431c20d8bc8819b02b4005825306860cc40448071049e03142e780c986a23faa044c0ad0016094c04480c905a60cc435d8a7b14fe46a4124815a8193002c12780ad03662f92044c24f015a094c04482d3019a2f84158808905a6094c12780ad019a2f84388833f0ba60322066c4930113093c056800b04a6022452780cd0bd2092450540cd949a1374323836281130cfc2e980ad0016094c38a80fd14ee0224064d19f1002202c35e4089801617a41248a1480e3022433c80c500be02b4065800b04a602fc0389111019a07cc064833b0d1a0a1412481e9069a375466b88191b76048c109821506220f2c350847504650d360bc82611f360edc2e5433b85ca0222166c20b10f5032606680c901960b94616868c8247093c056800b04a6296c5e18c0718062d941664071824601c20d9c49314a501c6129824f00e2028c0d98ac282470b1439d40c582460244056800b018a0cec4318a3686770314048833b049e31f409180ad0016094c1be92df0699031619d8b710e4602442a3801d024603141278c7d015a002c2c78ef7199219a41a6c63f003d0cee0918094861b4f6430042d980be36ea15fc0ad17a90ac62f48249163906ce12988b1001602b49d182bf0a1645443f086f10bd2202c0d9847104922a0a0d9c2491641056e00581a9108e0dac50c414da61640d2098cf4307fa3c9a086c0c512210256056814c80bf032c05f8d1b0262048c1dd815b00be1a34911810d2026) (ReplayFast.packedGroup 6 0x74c07280bd0c36094c074909304ee041c08ad12b111d03a63498b89049a2d1420d8b31034a4f9c3d0878f244a28848958545111e33f2011c0230176154c30d8091017249fc0c8809309a90396065818f0171032e06588630d961b5c2a7861b017249fc0c8851102fe1352065c8630dae032c18180b8819702f404888630db203241e840bd8172318c04880cb02b207d407282ff017a2c54074863b219a4ec2074c7270122032c0ac81f501ca0bfc049861b021214440bf825a81cb032c2a9852d0196154c30d85250bb9032e06580e504da186c0c840e5886e07b408a84370196186c048927f01ca1a4c898863107362872072c61b24fe038404880e5017205641ec814b001251140c780e90022438c50d84690a3e14942d881e3143a0d543c2844e88d3038404880e507b2052c00b800909b64ec221bc0e101ca024407583d9086e151c10144378172063c07280e101d60f6430d8091086e080c93f890509f110de30d82b487b3024405c91531a7d032e06580eb82b202e2065c0b901d606d4065418f812252aa075c0910172318c39380ea8197032c63180b901221c9c0c780eb81d614420c7c0b9012244d405e8b15035e4ec2065c61b09b102f604882d119fe11a41ec80f5276102e630d85df031e186c12780cb01223e2c05e8843017211c400f8091086e1a045bc4437a01a1a0433f9084831f186c12780cb012204543058cb9032202f415880b903ee07b40c78f7b04aa061c454918107a2133406a8d99086d11c62918067070702741be40b98c3602e412740cb8c36093c30d854f24fe007404885df11b240140c886f70db22a0496f80cb02ce43bc8848ceb00350d5e238852b05a60b241ab405f80be0e0a283c0271e25084628382108a77174c1c145398c5a1ac41ff4537818a0f2a077c0ef004114d60d682e900fe440a27bceb7026215641fe828107ad0c9e1938bb287e7536c02d83ca80e7069419d40358dc613da019c03507e600ca02fc05f0fcd004e00980728a5f017c2e340bd80be02f2295c05f0ac5022e009808a82db004c0b6447780be11da294c05f0a6d071602f81c48133017c04c443d802610f2148c05f0521043e02f810e87f7017c1fd435d80be0d72011c05f0045148e02f85228a3b017c29d432980260ca2110c01304410e5e02f83968a0b017c9a8450180261df21e8c05f07a109fe02f827e86ab004c1aa431980be0c6227cc05f18a512fe02f84be84b7017c12d439f80260e7a27bc0130af105ae009816a89e3017c5c3419780be065a274c05f0fd1138e0098ca689bb004c8c744db8026178a26cc05f212d0b6e02f82da89af004c86b43ef80be0fba26ac05f1231134e009869c8997017c96e44c580be2ec209ec01302790f5602f83d480b3017c02c44c18026345225ec05f12e112c602f89b6895f004c356411d80260472241c0130905035e02f80d68957004c6ef449b80262d3224cc05f2485123e009884e88e7004c470447180be2f5a236c05f13f5119e02f881a801b004c006445d802616321d5c0130755116e00988fe88a7004c47e444b80be517a222c01311f5110e02f92788873017c9384431802623d2217c05f265110b602f8a2c8853004c473442380262392090c0130241095602f8254836f017c0db441f80be259220ec05f1311106e02f898a8833017c4c8441380be2652208c05f12b1008600980208807017c4d243ff802614ba1fcc05f12d50fb602f898287a7017c4c043c780be26aa1dbc05f12d10ece02f89e2874f017c4cf43a380be27621d0c05f13b50e5602f89e08727017c4d8438580be27121c1c05f13910df602f89cc86e3017c4c7436b80be26821b1c05f12ed0d8602f896c86b3017c4f4435780be26721a9c05f12dd0d3602f897a8697017c4ab434380be25f219dc05f12f10ce602f89e6861b017c4e542f780be257217ac05f135d0b6602f89b2859f017c4ba42bf80be25fa15ac05f08590ac602f842e854b017c4d4425d80be279212bc05f1369083e02f899283df017c4d6401380be004a0ecca9f094e1b920cfca2501fe27da0c5c2570545040e53793b102b2105c3bb810304b904fe052885908ba13ec3178ff303de400a081d3b114de05648bd8d6507e20294258844b04563c2206bc0d7059d011e709813f033d00de8bd814a8003072400082a503ae07f490a82b1006e00e490a8275008e2c6c2238faa808f153c30d853902063d847d48d311ffe4b3495d87f5053e42ac0ec80471266062c107852b0d690ac690a82b080030a940f582b503ae48541588091000200de7f284471fc5000629c8681006e3d8469893db0fea000485581d9053e0a847ff8fa8806f00dc9ed85f2856b485478984471e310ac6811844720710a960718500806300c471282a506c238b2152c2a50b8613f2152c2b1006300c415f81f31bf50676094819c80630afc6fd80311c1e0894716861b25460404152900508ce38a2152c10108d638ba018ce1b057e37ec01882a503ae0794704856105b20ad471642d9857e37ec0f2838b01364e9215fc1c909fa210c21442b19aca3892156c05f17010a961528d1b1c490a9600e8e2f0716117c71242639336094a103c37b0ece4b92005c53325ca1eb439e822b0016386c6fd8d3103ca3822005c129029608ac1fe8533094a012c0058ed519d6117c7b4400b83ca)) (q (ReplayFast.packedGroup 6 0x44c401b83ab20fa006c1dd8034806f1b0c2538094801b032c00987230dca010c01b802d001a42b4003809b10f609543438b628137004c391809b0dc902de04f80b50e1a27dc07d8a968137004c02887230a2205ec042c055111d00360098051010a010c029802d0e4606c4006809b0b72168a04dc42517b619a4a238248810b004c0298043006e00b432682b5071e114c5ed82ad0b45014601b82b108a602e40298043006e00b4009864b0c9a1c8c02886e517b6109422d8085055a0ef4547824e810b2f6c0de814b043606dc212845b17b602e405d90ad144e06546d683bd07ba17e2028c0370e461bfc354913100a212ec10884c4806b07a401a405180a600b444191310c9a108c02981e90bee014432e4053820e014c37f8b9880a7010c016810705de092400994430172418439186e500aa45b4729824716c60452021c64d2152004c0048043007e014c334808480a71c8c0f98694806f192c32683f502de00b439180371aca42b4002805326c2123c5ed84ac80a7193401b838f0c960fd40b783bb0c36004c39186e5006a07a489840378c9619341fa816f04a2186c01680130e4619e494c80530dca473427186a90d4e157426680370512206418f81d70062348480f4037a532004c30d872300a61b9435384cd239a094401b40538c9619341fa816f005a4d840fc8bdb0cd2026c7a8899a806f09f453c91ca805b00b40fe8036805b00740fe802c80a3004c1d5907d003500b667d81f50c96193423c866b03d6014c00980bd239a116c96f91310e4602dc1e0807f020e00b40648345048e0dcc68c85c100a22f0400d40c9873a041c05e84fb117900b6083802d002602f4325864d08f2473402a866b25be19e488b80c9027e13fa064c0b507d2139427b905f026215bc8de40b7a5be004c1279443020e34fc042cd0f0035014e00980bd0c96193423c91cd00aa19ac96f82512532092c67d83470dea50ec37e899b00fe0e72009c64b0c9a1c8c36d86d70d820374009825107ea05bc3ff842517b619a402992152532266c03f80e7073a415a029c19d0cce092c5958249095a323483080c902964cd2009c64b0c9a004c1978053034a4974175825480a7004c2dc80370db60c1a01bc01d24b9004e00980dd0d821b5c36d8bdb0f2e014c0428037020e0eec0b481010e8e173c94040858d821e5c39187ff0c9a1b5c0098bdb084a199c334845b00a6021481781dd105608d41de40858dae004c3608bdb0f2e1c8c212866900a6037436d82491aca0f2c05b8a8f056213ac04240b7a06a23e407340538c9a1b04391842508b619a43ff801301ba1b6c90a86d700fe02dc90a80e7056240d4275850f00a60f9205bc41709de039c1ee90348027037436086d70db6192c3268723056a114c2128bdb08b602540ae8149016e1e4c127841507c2004a0aecbdb084a19a404a845b11060eb483091470626093c4768415035e497c69782b282931c8c42a92fd253a05b206ec0dd0c9619340a483f508624d9415a40dd81ba05740c2849315320274209418581ba1934325814907ea057419784c3082228ac5148a0522361c748e7415d81ba4cd436d891309120374325864d02920fd4218815d030a0d8454d8a9700ce0c54386418589120cdc0aec4eb01ba0574548809f083905760a487050db6192c18f8bcb02ba11fc6458fb681bb0cf406e864b0c9a05241fa832f0db6065c0d38185066227c20c2c49315822abc568833b15120b4c1708185240d069e4ff84931601065e326864b029210c41fa80dd0dae041c19787050cf213ac0339423032e2ac457d89ff15da2a2c45d9281116e05741e784891d6a3ae4a17874315ea10d40d385ad0a6616a4689419780ce13ac325864d02920cbc0cb8431062a08841fc8363059e0d4c8e4937d27cd0886326864b029210c419781070db608844fb8abb150e03ec18e9207014a2ab410282e516d50c5616282d10169088603384eb0db6130c325870d07922afc54182e5079e1d7ca178aa7030b08145b540dd8c9619340a487050db60374175847882931b045ed86db029244946938723084a19a41a0833d281e121424989f8829319343608723084a116c3348bdb0ffe1b5c36d864b02920c945b585bf291e50ec0c280c502960bcc0fa822909cd06163608723084a19a436d83250c9a116c3ff864b16d616fca47943b029206145ed86d7044202d44a183370912287a110c8591aca3cca10dc38f1aca086c1244149820e1b045ed87230ffe088436d8149062a0c920c2c331072d05260bd8185030e052422a912a872f19343608723084a116c33487ff0db6192c1928b6b041a0cf455e848504aa4a64560435d82fe0d721aac33126810056048801482db19340b6432985ca23a218cc055254d0c1e048830680a3023c028407d80fa390a17fd1b7017109b605e848a830306ec0c0425b8d0e1202129cb3704ed0886070892a83c708843ec41a38c3e0c6208fc11f03450716051851c834b0e7c54e4191918e35aa0c7c11108d60202084cbc10a0a3392039c46715fa01cc1cb40e988720712072c843003d02f605c80238046039430d815903da063c12a820111960564048889b219e0ca42da85f502fe0eb4a2081092479008e011861b0172063c12a4023908603ac30d802328ca0ad2011c1eb01d60244011820316c6091c0ed80910406) (ReplayFast.packedGroup 6 0x2e3c12381f7051502d603280b500fe041a07ac0f5013a048a15ac0a50cfe015a158d1e1051a0442157d26d046106f6a328174834b06942e682be827f06f404e8a030b9a04fa0dec3b70b9a06f2156c22f038509ae2a4826a80bb017429742a580ba2eaa04cc05d01310a4602e843c85130174148410f80ba043a0e2c05d03890a1602e846484ff0174940427d80ba09fa0afc05d02bd095e02e842684ab01745b7425180ba13c2127c05d09d1092e02e84d88463017416d422980ba132a110c05d0989086e02e8b6883f301741aa407b80ba01ea0f7c05d1839078e02e888683bb017451d41d380ba17f20e1c05d04a906f602e841e835f01741d041a980ba0e520d3c05d0725069602e834c833b0174561413f80ba27fa091c05d067103d602e8b0680eb1b6c36b807509d6497c15981f300ba063c091807509d636e492f82450db6449412a407580ba06940ce82b10816101c127801d0246063c09b86db001a04fc12a943f048a3cf407a820300fe01e403a81b7168103d615780f5189504fe0d3805d049e0ac400e86cd001a2df42e8813f03fa2a3a0d3c05d0db645140be88b50562101c00684ef0952253a0d2c05d0562093c00e81f51aca2a3a0cec18f0d9a20948598517001a1952091c6cd0db600340c781230dae066e46182b2831f0174204818f05f104fe2aa90ad085204fa0cbcdd7020d063e27582b0830b2c241ac417580ba0ac20b7c121057505b612b809d158d05ae13d8068823b047424d85250385058e0068162824f236c1d88f7081f72094091801328b503b66d681d081a30c6c07d40c9a2522df4298408f9bee00c2007c00f002e023c0938194816b13ec068406f960a433202ec05d00bf0284259405da532017c02e828504962cac03787df0fd6441c3d3920d06360cdc30d82cf061e0fe2037c05d0e4206a428482850a16130c21583d50156124403740ab801a02d2037c37d09be0d0a02ec25101760a1402e80a1078d017612880bb0bfe0174037809f04c61084560406f84a24a6417a405d84a202ec142850908560284039825100ba01fc03787df09c2095c055871905b20bbc06440ab8a16137c1a9406f849609441e980ab0bd6184431091070f924fac118911d2392471c201820503a607bc1e691a320d601bc41680ed29790176128849305ed016602c805d0616394a0b4c67b0101057690c807c82870d4454f8030826300349a5411f80b6008207dc013153d034606880fb01cb039445e40fb83ea021a068d215010f021c70e80d11aca37e2043c087017a3882043c38b01f6047c0fb8086823f079407dc5c32435021e1018087014a33ac16f8e1e810f03c427d8e1c807f013401f8143058a12c41e584170732021c1c280fb05d20a9207dc4b108420c342f3806701e2066c9f387a50eba1f3c2028175038a458c261914e810f00fc259404d83d2050c25881ff007e019c16280eb0252013401793fd010e03ec8328f6d0b0a0ba4113809d01760d9c8eb40fb813a4432043c0eb039200bc71a8e0b1c82169427e867b05d20d4403e88f3229d013602681f31c09013602681f31db1013602581f324b21294795403f896203ec0268087007e07fc07583891c22117c06781e91ed9033e0508d32807f12c4075804d103207fc01f8f3905de44a40984087896203ac08f804d81f612c402683f722f6499c6b2808704560eec79740878b5a0fdc012812924ee08ac79d404d808203ec25880eb0252499c6b2815d02d241e47a3837f010e0eec837804d037200940674169818a009407581290cf649dc12682ed07763cc41418fc682bb3594020917b004a41ec7a5837f010e06e41dd9071009a033e1c380cf0215047e0ff811f071200fc79c82ef103244a40a4c229206900fe0a181af007e155c16f8d2f05de19540c385d10cda0fca098c2272069047e07581ff02860f2c40c850d1c2219ec31e881906da117c40e934b03e63ce4171824d21c64f8207dc4b101d6050c10c80c522f603ec03e92671c7219ec29140fb828603ac10c83f71aca08ac6ff40dd801a1a4a065d12914ce0932064c00d1f1502d607580c90025022607580b50112004c00680c9a8a611749b04089816a51040bd80c9020e30fc05d80eb013602246b580570786191c3b080fa8113022463980cb0aaa4af429c938281970f5c22c83fd1d8902d606480bb0b42032c58a83c906ae027c05a40cb8b42032c0648107187e02ec396809b01ba13d404486b3023e31cc3438bdb02620fc48568555234604fe00381e2826303ac76781fd29b60f2c210800f0579047e02b864701f7294c2448bdc81bb168406580c9020e30fc05d80eb0e5a026c009800d117e13ac9ae934b00ae10ec4138d6520fe0a0c06e8107187e16f417e811081bb156417d40cb819230fc05d85a1082e19a408380eb0ec2003427a8089023e0ca45d6949120d615d46798a091d9d032620b8421084d02ee25982a4813710745a3809f152102564cd824e80a7266c15a4051800a003c6cd81af0889010e006816a806f092c1274035831e0982016c00d0e461b7c22e853c8027003400980910fae29c46c74013801a02f4243400d803a00b43268043001a2c5c0098035037a080c123902e806b0bac0064013801a0bac029802d001a004c88b814b25be1972006c0530026192c326872300a2510c00686c30d7e))) (q (q (ReplayFast.packedGroup 6 0x15ec00a800f0012005c00c917b005a00fc0834035a496012c688402d802a002400b80670af6004c14b83828033006c00782b30a1e0cac165847d1a69005e0078d6519d607cc049890f06560c7a00ac0c909610026007801506560db46b28041056600240854015a2f633ac0a48f388013002400b92b3215d003e00d8727001e00b400a8019001a1b6c360826b006a040200cc06d005a0054052801b001e080468d8019017a1c9c4138097007a3b3c09a833280db0054016801b001e080468d8019017a13ac28787270dfe1c140bb882709a2340465d82a31b723b3c145402d803201c42d5401583fe003e00784bd001e00641998015001a1d842448bec802b00645d2800f8032105c00780dd002a4494074803501ce040461f806d005900d600c912501d200d40528075894201b604f80b0806b449407484170b5630fc07e802d84fe02d4043870d025e067a00ac00f01ba006400a802d014203a2016c00f00361b6c20b850f0e4e024c1a283d104ee091c128401580361b6c06e801909d616ac03384ff08960ad402b84a1049a0d1413c400f882e006400d84eb0a1e1c9c0168035001e005436d8827265602641b7858b0eed005600c800f01ce005453180ba802b0cdc033400f806a006400780bd019202f40388ece801f00d401684170032006c275850f06361b6c036818f06462c9486383e51b72003c0ca867519820bc40fa801480db02f41c48ecf1c2219ec167403580ea0dbc00d80750db601b41dd9215005a105c00c84eb05e247c46b881e9011209fc01a408981ae0b140f48035187e027c386830480eb01b41dd802d082e006404482f123e201d2044c01b003202f4275850f0e4e091c04c807508f61f5c2aa808a80eb028406b4071814211b2036c02d003201b44598a6305e101b600c8776805b00640068761005a019c04e83ee805b006c016921509d61c9c098800d0ec2340420b8019265e19ac175808903d200d413f80b708d900d602b84491cc63afc0678dee805b006c2758727026200343b0806c803300d42f8801b006a485400c802d0db613ac393806d9a02209a01ac01b09d600640168c550a1e051c01a80530536497c0a5836f044100d600c801b029600d4845850f028e46d4275919b10721c9c016863518aa1b6c18d84c3082e232403680c51a3602f483f80c7017e052c162812905d201c49488de1257101c6126809b039e0fec38d83690ee21e943a4879b18ca093c038820f08320dc41b083cf094501c604f8595152d01b600d850f028e00640168c55082e23249d0814a805b00b40fa803583e6052a016c02d00361c1400c86db017a143c0368b2d23de01c4448803480e3006c00c86db09d6143c0c68839104d01b600d818f0a1e052c0a3813d0472043a016d2150296057c11c801b0a1e48540a38117236a4eec275919b1072006468d86db0252422c05e907f017e031c7cd85cb02d2450200cc129003602f42878013005a006490a8d650296466c8da8147225a01b41dd807516fa42b403880071e7a085c15940758036143c27588391a36359490a80bd0e4e06ac092907f017e031c056406d8e4e014ca4485fb00da1b8200cc02d0026006c275850f0e4e006402985fb093a01d48da8147023205c44134075805a006c28784eb0e4e0064029849d104e014c2fd8075026e0a6ca1a4019802603cc03f801881e7006c05e84eb0e4e1f5c37086a3104e06444e3847510b63e72064c01b00ea063c3eb83228033006c896850f236a174400c83f2805b006c05e872701921b84351802d1aca143c0fa919b236a07c2064c01b005a359400984eb0e4e01d43608b7d0ba203ec2ab85e503a60ffc24184170c6207d48968f3d017a03249e080ff02023b3c19340c984c609345498b5b16ba097c59f402d80261c9c01680c929122df42e88555082e0a42064c01b0a1e00b490a91b509d6466c41c912d017a1c9c37081ab024a01b41dd80bf017a346c83f80c7242a04a4056d07f2116073c3b8874918ca02b46f9406d8036143c029838f072214540038c4f187900b600c801b017a13ac39380c900da01d40b3943b005a02f40798f38805b00b40b3807f00262f420b3c5f1005903ce0a482f28193004c05e85d10fae03248aa91ef075e014a064c0bd0e4e004c2e881910dc100b6009801b09d6143c8cd91b5107200b42e88826805b006c2878147236a44b40a580bd0e4e01b41f9807500e23cf40168101206a0f6a016c5031551006e05e82bd00361b9c39386e50d46473400985d109c6155412381d914f2453c073401b817a00b40f4801b001a0b62021c36f01e5006e016836f005a010c393914d082e0c0c178851102fa006c5d786df1b8e0b0c35484331111006e9de86c300aa3b8c16184dd0e0a155400d83e3218e0f9c0648829002e0a9200dc1670035040e382823926e1010e016914f00860bc43938d6100aa09c2021c36f005b1c9c8a6802d0206010c083872703b60aec0c9802d226a0b6a0edc193005a015488b94dd1435064e01684ff0486040e68d9215032500b6258802d0e4e45340ed82d902060afc16dd1171435040e393914d0aaa0eec88b808b1436040a16cc7270dbe1aa488b8346859f474c12642bf848613fa0edc1db057b445c0e142bb8dbe41f422642798c8a09e46128799177501c60c680708517041c19984ff0942) (ReplayFast.packedGroup 6 0x6a079c5a105ce23e403f82af0a6d03a609a849e8087024402140e78012194a06bccf10bdd035611f8efc809f0ed402740d3809a12340d740cb83ae032c01840cf810e0f4202dc05b0771021e0438331125a0cf486c40cd817a37f41158e34804b07dc0fa822f03ae00c40128d65019500960fa803103ee075c01281f3045e14cc6b280cd25fe008c01a886f005a4aba066cd6503ee075c0fa8031044a0324009800903e6003c7b08f4f046e0334094812d036e286c08091f52265033600586810859032606481f706a22a7c0eb81f5028635941e884b1045e032c2e6816d05a60b5409f88f90309032e05e800f062d03261e880c9034e02740ce40c989620b4c16a805311f203d2062c0250069030600d80a5025e014a05fc0bd1afa3a0a05bc0bd27ba3d22054c0bd001e13f4845803516be02a2058c0bd001e2d7c76a40ad859a083422d409f817a35d47de4037806e070a04dc53b04b902660078248812f02f4113822d1e5500b6007802c812b08ac7d8408b83860cd42c54089817a141c1159022810f0cc419e8ac480f702f40078f5f0046404a034c0bd001e3e6c011817880c335dc0b94059851a0402011c1c3045e1584684401599d61d143a590ab0ff648fc7ca829f05423284034400f80c2002463180230c7a07a40f2800f0112005402c84b0801f07ac01181e903ca0184004800f056601ec0e1823b25060c0422f826109a6014a03dc061036a12c40f581e903ca003c18081ed00f6014c0458145075a418c0208472804707a40f280610012008c043808105660d44046c009002e194a043c061001208d40e180170ca601841e88089010e023401181e50012078c7a58d7704e50236030800900b20bfc046405980c208d40e18733036a4494825818917d2355496d887b082e0162046c1e5010200748bd81eb01170794030944706024bdc0294087810e0224045808d00f707940f5845700f50236045815900c1022e043808903ca022c05e808081175224043808903ca022c96c826108c20442045c08701120794030800918c60aca044c061046a022489281c28113018400482fd0ace4b12043c0bd03d60f440ab81e50296215c02940238046018203dc52700a501c6875810680c3021c03d8061046a070c2b382fd019a49b4144840f081a316c15c8c5e80c307940438095077605d41d2800f077e0f0403d857700c202e40388f9b058a0c04340805301120374173851306a1022616280b909723ce413680cb103101ee05c8089010e02e411a81e503d2070c93681eb1e6613f4875807a8113079415940878172003c0ba84010dd2070c0f481ed03d60794043808b01120a241ba904b03120d1417e857117d20f44868808d04a643ac96d925510f6145c15c811d022613cc06a408d817205d4200800f0dd207a40f681eb03ca021c04580890512070c1ba818920962fa41a2808d24ba194a046c4150ffe333c8bb4089801e1ba40f481c30112025c20a808d030e05fc8bb8fd1228a0de428b872f19e1025e00786e90116022406081e503d23ccc0f584fd03861bec21883790aaa06b4029812d07a2041c76780f700cd022600786e903ca07a479981ed096a022c0e1806d065a19f404484150df61c042dc942b06f24bec00381ad257d022664b889508e1021e2e584b7003e3e6c043924901120202045c00f048211f420a407b826a014a00ac27707a1003e00781e500f6022c0ba800906a20054329408b83ca003c05e81eb118601c42008087080e12da043c01d017a172c7cd855f24921ef439c874b0fea34ac088917b24b206fc1e8858705ae319203dc1e5017a066a007c1e5118602f400781eb0b9607b403882c5049602047cd808707a20964147865921c6149428c8ee700f612dc3498a1b09821db203dc46f02a9003e05e88c303da3e6c043807101020acc1ba81eb048e172c1e8825901c2099c06985b7001e01ec20084b72492022685f857c810f07b40f580bd11863e6c03882c50b96149c349814b00a24262038c1e923c101b65bb83d080a70ccc028c0a1009b0d2c0518332807b0e94a33402d99d6092200dc0b5010d005e1758093002b1ccc1758247224a0b4400a80172262080c34982af1ca600148568019879612c200bc2eb222e0b4489294a70316002468d801d245a199400b914721c609dc12a8208802f445c1758733003a168402980150b2e140468d818b104e002402884f50d7223b200ac201002a105c2584015a22e002417586930e661a543158dab24ba06d41689125294e091c0c5810904ae041c1798255172230b4282893e801f08f40e94009817a006c00784eb0012005436d8019002e00b410093f5254a4bdc083402d81ba488c2384017802a006400d8009001e13ac08384b111ba105c1f2804c802b00240078015005a45ec00b804d020d005e00b802d003a004c14b8470805b003c00b82b30e4e0cac3eb88dd0421005e393801b09d6003c01e80130012359467581f303ee024c487832b24462aca004c0090036003c275850f0e4e1b2436d801700320b2c952914b179e00b408d8891007f020422f8260805b041c0074019801e041c00d800f22fa145c17692150a1e010446e8d35088a061c8bb836f112d005e08381f303ea5352004c01b001e13ac3938015007a00240168017096a007400c403da29648e435186e0805b)) (q (ReplayFast.packedGroup 6 0x3cf2014c15f000207cc09481e907a208bc014802701520352014c001211608bc094802b258200a2015c351001206f2014d2b9252200d472284631db5000e0008507006200ac0014005800202bc09780051c8a1dd402b401189fa08b42b94005800202bc0978702800700040eb8031006a3b52000c3d1000600a400280bd000200b40084005800a072413b801d01e500a60018001039215ec03e4011800a0182001c3d1000202440ff81e9002200bc123836f000600c413d8068800702440e48039096a02440e492590052019c1e88005037200fc5af82b306f6012c102806904f6053410f84a5261a4bd42f481330256029c3d8810d02a203647e88083000501a61138005012900e68bd809107a2001400081c9291201bc028402f807207a40ff80910002072403684fd01220f44002802f03ae09ec0e0402f805e02440e4925900d22d7a036c039002207a40ff806d00e2023c00080910b060b140e481c30962172c1e58239046e0e6412d80ed0116025a047c09103fe07a4008803900da01c418d82c5000a00040e4808f20be070c2588f9b079608e411b839904b603b42c580bb190e07bc24c82331be2002420b81a0811f07fc0f48039002201b40388091000200bc0e49259058a070c25883cb073201a40bc8239046e096c076808b23b6023c40c80978176321c0f784991be21762047ca8f07d501a60e1822f00d101c636d819680db02441e8806d0122072492c83d1000a023c03881df050206ca047c00504563992038c1c3045e00bc034c035092a008a01cc01103fe01a48bd809107a2001400081c91f5e00e40e1822f015201be190812f04f602fa034c01122f602441e8806900db08ac00280011c2d01a6008855503fe0f4400281c900da070c0e6806f0cf200343458069015a0d22037c1c30b16039c537406d8022000402cc3510386028c1a34039800a0004018829304f6379a008c09107a200441b78039000a0724196822b00b1004604881ff0022031c0f48001039212c41e5808100da342c9328e11024e03bc10c406d800200bc04880c707a2072403680b702ba01bc1c6815304563dca037c22b20d101b6017800503920a0c04f81df0cf616941158f5680230f4401c809103fe031c0f480050002072400884b5011e0aac077832c8073001414a816a8023004401c8106809f1be437d876f09ad00e60e18041000a00040a08351068e1e44050945880230f4400280390392015c14180be800b01bc00281c9002201b400883d1000a024417680708023004412383d1000a346c00081c906e60dbc1ba82311ab6013c875835a80230044037c631000a36ac00691d0802301bc002801105da02441e88071839208fc115934e80df00440f4807105c60b940028d1b0122031c00081c901020bf4962806f011300245374071800207240028d1b0122031c04082fd04d101b6176806c80230f4400282ed009d001e1098030800b0f4405e8007003a00140ff8010800f001c1178005019a07a40488001039200fc25a84fd25fe2d7a00cc2b3046e0c22003c00701220724038801921c63ffc1654071800e0f4400280710c62006498081c306ee0bac5be865306220c62038c23f2245006600382dd038500460e48018800f001c00280111ffe06640e1403f812e022200cc32d051e3cca008c007000201c40e14007800a0724036800103920262002c01101c2001c1ef800103fe07a407b865923e6438c29082fd007e51943e38005020e44bc1dc801881ef004400380eb85c6041a01fc10f000f00443e38007007e0bf49db8216807f033400e81c9007d03360e4800100fb003c10140538b4212c2008c05300aa194c03e805303fe18c400082e5175a43c457f801117b63014258407d8002072404c805280ef371c1144065848e0142029c05303fe014c1b781c90122053c00092c10101014e3aa80010296019488a805280cb072400080cc80b30a0c7d840478aca003450440398532359a000c1fd0962019400d83d100720164143820103d60a3c023822b0001011e0758065045601f201cc4b1078a12c403f8047007203dc1e884b100ca006c0f580fb048e014416b82c9163601dc217809d154901de01c807681f70f4451887c700ef4b6c0b74047896201fc258806500360f44023837506e60a3413a80eb03920ac40ad80be808f12c40f5806500360f441da801d01ee0a3413a80eb03920a140e58077008e03cc73c8e5d0b9e0d7a07bc4b100fe041c25885a101ba0f44032801b051a09d407581c9056202fc96282fd0e5e0dcc0e340618456018202cc28700b103ce0e48ba71e1901761b292ad00b902062e580811f3619ec03440ef8cf6008a031c36f1b5a0b3410582370c5642f4264867703a2018c02280ee81470154367855501425164166820d085102860bd81871a6a44b2046c24700cd0146029805101e6349a028c0510a6a0e8c04e843e80a3028402881b505d214d46aa807f224a115c049808d04621104a23408d811a0ba4892807f075a0a9c6aa8417001216642c8834f036a1ccc10d84ae811b0ba4892808d054e024c6aa8733036a005c8258dd517d2079c13640a1801e0ccc0af807f0126079c12480a1007f02f401f40a182be4494049800f00fe08c422b8d550a6a1ccc00b8c9111ba0852033c0a100ce02741f640a18142028c1fc40f5825e) (q (ReplayFast.packedGroup 6 0x16000805f017a004400980050012024c01c81c50349001600084b10022004c05a800b000a00b424b808d00be02f4007836b000e07dc911801f01362e3c01f40138962004c1e840118002004400b8470802312c402f8011016a002c002802d1f16124c1d940118962003402f83d1009a0b2400a800107a2017c02682c909621234007842f08a20e9a007c00100be003c89a801108850056000805f076600441b5401385ae002a008c053162d0036094800b80ca0002003c001016a02f400780390066001c10185c50b9206ec0ea8d1b1e66478445e837306ea056c10386270069001e05a8249006100061e88001001233841a8800703ee00740144007801a00040048351017a000c003814b00220794005401187a20034000800919c20d4405e8003000e052c013803a800f0f440068001001233841a880bd000607d403f803b002203e2000c0b907a2003409482ad0006001c68d81fb003a08040f6814f02960eb401b85990b42000400c811916920b0401e81a2800f02e400182ad001a12c403f8007054e115c00d81e51aca33ac00587d7252e328479e8325004a004a005c3d11aca0034670814303ae004c0058045002a306200dc003001a01fc03e401183ea003434980dd06a204e40688046801b00bc0068d1b03ee007425885a10042012a006c2ad017a00340f28d65005612c400380210036008c67580a501d20042011c789244e01ec11681d700463d6a015c00d1aca0794156869301ba33ac258804300360294002801188c20042006c02b0962003c006820280570f4405e869301ba497425880070082013c0ee80490b9a0cfc015404f99c200ea020c2ad0496243428d82490c62010403c81208097039422f8030809301241698b928093294c1638a3e805f0244001c1ff0005000600d80e5006600042764029805e117c01440478202118401440458446408a005cf6700163d82021c0c900cd0096012806680030004701404184de019a01fc22f208900f6106806680770004782403980023c3a01ac0011de100ce0008ed280630004788402f80023c82015c0011e3d00a60008506804f00040f0850700163c7a009c1d71fd6002c7f140078006001c06e8350800f001c03f8003001b008405a4007800e0d4400180dd00260034010c075087100361e881e5029646fc28c800d2582457400cc4c7013a43d4870401380060d4400480070026041c06040139aca0f2c0e181e5029600ec8df8ceb068e1464006820b00260084071816480270ea40ba40119fea03147ae400d875a052c0e18115048a12fc32c4007800601f2002c0f50149000e25881fd03e6000c1b7824705d20144083800700020042001c005004e00cc00484770006041c07083df079607cc92c82e31e8a3ffc8718521225e00ac15b801903a1000e002810700020014019800908ee01cc0148013006a130c01383cb073207cc0df925903d20f44162812902760b8c00684cf11323ce401786cd0d822df40e180b3285608bc49381371a8a000c018865b007a0cc449681f90e3a142c3f187df0f1e1f2401c910d094a13b48a4804905522e2a01cc4471c0100be0008b551fb253342b6802e806b00a4002803500661b9c0758ffe806700140198106806b00140838001004e0f2c014800503e607a41e8812905de00cc37388dd16fa00340e180b3045e5244001917f06623ce405d400d83e6457c0064033825200a40f981e90065009e00280410f8e07cc014800507a2041c0008027028200d469a81871e7a0c9201ac00119c2009a014c00506a2002401480e107be0bb41e5803518aa10340ba403580aa4b0400484771b8e041c07083df05c63d148718521225e09f2014c0050052041a017c001005d00a601a81f324b200140148071007236b4040403983a2530401c835c805300041a880090636001407881f307a20b140148dad007e18f414e878b0f42017402181050439010e0b08346807f00a46d6818700ee0d42014c03506a20024002802903a100e611b888e806b0d440028041001211dc08587f3006a08dc0e14035800a037c44b4031800237f47948f2b1dae3c9477a8f23070218a406d81808033530402d400d83860c940184005801a00140f981e907a200d40048013007214a417881c3045e00640008fcb233a3b8c27e80cf016201ac0654039800200d4006800503e607a4094908f225a070c1178003064a3cf487184e6806b00340f981e9153e001c019c1c3153e00c61178002805707cc040400d800a0f2c0f4802b06a2003402a803105e23b8c006808880631b0c36781b100aa00340f9908f0062070c0318346806344b4042402b83e6001402283cb24b207a42ad83510056070c1a386a900621b540408239041a02b425582f080630d1c0e180090a5202ac6e38baf00860bc43b794bf009e099408f402b800207a40f9800500660f4409481c3045e00ac96092b90f1a4a4401a802f88be3b6a015d259010100a6a608174800b00041e88005008e00a40f9802b004e034454f82f100124334043402b800a00a40f481c306a20d1c00686c30d9e0154178810318d5001600081f303d20f44015802701aa030c0e1822f000a02a2015c00103e60d4400481c3077600ac0ba86e9192641fa015c02906a200240b1818305e100a600081f3110644b4014855500b2009c06b83252412) (ReplayFast.packedGroup 1 0x17a000c02f84b1000a000409184950015000600080050962017c00b872f00a6217c00680d30351)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31592 : (runProg 6 (evenMask 217) (s31592,get4 s31592 0) p31592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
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
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h6 h22 h36 h42 h44 h78 h84 h86 h88 h90 h102 h104 h106
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3827,Z7664,(R u1 Z3 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z4919 u78 78),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨Z1977,(R Z5779 u36 36),Z1977,Z1977⟩,⟨(R (R Z2882 u24 24) u40 40),Z6758,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z189,Z4108,Z7842,Z189⟩,⟨Z1296,(R (R Z5088 u78 78) u90 90),Z1296,Z1296⟩,⟨(R Z2240 u108 108),Z6102,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u44 Z3091 44),Z7104,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z480,Z4502,Z480,Z480⟩,⟨Z1480,(R Z5187 u78 78),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6302,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3254 127),Z7225,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4802,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5584 u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2668 u36 36),Z6564,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3540,Z7424,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,Z7694,(R u65 Z34 65)⟩,⟨(R u22 (R u6 Z1084 6) 22),(R (R Z4969 u36 36) u90 90),(R u22 (R u6 Z1084 6) 22),(R u22 (R u6 Z1084 6) 22)⟩,⟨(R u104 Z2073 104),(R Z5806 u102 102),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6827,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u22 (R u6 Z263 6) 22),(R (R Z4153 u78 78) u102 102),(R u22 (R u6 Z263 6) 22),(R u22 (R u6 Z263 6) 22)⟩,⟨Z1343,(R Z5116 u78 78),Z1343,Z1343⟩,⟨Z2304,Z6148,Z2304,Z2304⟩,⟨(R u63 Z3140 63),Z7125,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4556 u36 36) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1503,Z5463,Z1503,Z1503⟩,⟨(R u113 Z2531 113),Z6348,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3274 63),Z7247,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4834,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1789 u36 36),Z5648,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u84 Z2693 84),Z6599,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3616,Z7574,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4008,Z7729,(R u65 Z70 65)⟩,⟨Z1168,(R Z4993 u102 102),Z1168,Z1168⟩,⟨(R Z2134 u106 106),Z5860,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u42 Z2977 42),Z6881,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u6 Z354 6),(R Z4184 u78 78),(R u6 Z354 6),(R u6 Z354 6)⟩,⟨Z1392,(R Z5144 u78 78),Z1392,Z1392⟩,⟨Z2347,Z6194,Z2347,Z2347⟩,⟨Z3209,Z7161,Z3209,Z3209⟩⟩,⟨⟨Z603,Z4676,Z603,Z603⟩,⟨Z1519,(R Z5529 u90 90),Z1519,Z1519⟩,⟨(R u49 Z2549 49),Z6480,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3326,Z7282,Z3326,Z3326⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4865 u36 36),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1851 104),(R Z5711 u36 36),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2750,Z6667,Z2750,Z2750⟩,⟨Z3663,Z7597,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4052 u78 78),Z7764,(R u65 Z130 65)⟩,⟨Z1254,(R Z5021 u102 102),Z1254,Z1254⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5991,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨(R u63 Z3031 63),Z7057,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4418 u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1427,(R (R Z5162 u78 78) u102 102),Z1427,Z1427⟩,⟨Z2364,Z6246,Z2364,Z2364⟩,⟨Z3225,Z7191,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z660 79),Z4745,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5548 u36 36) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6534,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3462,Z7343,Z3462,Z3462⟩⟩,⟨⟨(R u84 Z952 84),Z4898,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1913,Z5747,Z1913,Z1913⟩,⟨(R (R Z2804 u86 86) u102 102),Z6710,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3759,Z7632,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3832,Z7676,(R u65 Z21 65)⟩,⟨(R u22 Z1027 22),Z4954,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R u104 Z2006 104),(R Z5786 u36 36),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2886,Z6768,Z2886,Z2886⟩⟩,⟨⟨(R u1 Z212 1),Z4116,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1300,(R Z5098 u78 78),Z1300,Z1300⟩,⟨(R u44 (R u42 Z2246 42) 44),Z6111,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨Z3108,Z7108,Z3108,Z3108⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4518 u102 102),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1490,(R Z5192 u78 78),Z1490,Z1490⟩,⟨Z2454,Z6312,Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z7232,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4815 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5599 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2673 u20 20) u36 36),Z6570,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3563,Z7433,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,Z7701,(R u1 Z38 1)⟩,⟨(R u22 Z1094 22),(R Z4975 u90 90),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5812 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u49 Z2932 49),Z6835,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4158 u78 78),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1366,(R (R Z5128 u36 36) u78 78),Z1366,Z1366⟩,⟨Z2326,Z6159,Z2326,Z2326⟩,⟨(R u127 Z3154 127),Z7131,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z565,(R Z4576 u36 36),Z565,Z565⟩,⟨Z1507,Z5495,Z1507,Z1507⟩,⟨(R u113 Z2536 113),Z6414,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3294 127),Z7254,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4850 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1798,Z5658,Z1798,Z1798⟩,⟨(R u49 Z2707 49),Z6615,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7578,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4016 u102 102),Z7733,(R u1 Z90 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5004,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u44 (R u42 Z2139 42) 44),Z5870,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨Z2987,Z7040,Z2987,Z2987⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4326,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1397,(R (R (R Z5148 u36 36) u78 78) u102 102),Z1397,Z1397⟩,⟨Z2351,Z6210,Z2351,Z2351⟩,⟨Z3213,Z7170,Z3213,Z3213⟩⟩,⟨⟨(R Z614 u108 108),Z4698,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5534 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u113 Z2569 113),Z6491,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3357,Z7291,Z3357,Z3357⟩⟩,⟨⟨Z864,(R Z4872 u102 102),Z864,Z864⟩,⟨(R u104 Z1863 104),(R Z5716 u36 36),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u22 Z2766 22),Z6691,(R u22 Z2766 22),(R u22 Z2766 22)⟩,⟨Z3680,Z7604,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4076,Z7768,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1282 u90 90),(R Z5027 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u42 Z2155 42),Z5998,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3050 127),Z7069,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4446,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u84 Z1437 84),(R Z5167 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2368,Z6256,Z2368,Z2368⟩,⟨Z3229,Z7198,Z3229,Z3229⟩⟩,⟨⟨(R u6 Z689 6),Z4750,(R u6 Z689 6),(R u6 Z689 6)⟩,⟨Z1629,(R (R Z5553 u90 90) u102 102),Z1629,Z1629⟩,⟨(R u113 Z2621 113),Z6539,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3467,Z7352,Z3467,Z3467⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),Z4903,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z1922 u102 102),Z5751,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),Z6736,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3763,Z7640,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,Z7684,(R u65 Z25 65)⟩,⟨(R Z1070 u86 86),Z4958,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2015,(R Z5791 u102 102),Z2015,Z2015⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6783,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4134 u78 78) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1304,(R (R Z5104 u78 78) u90 90),Z1304,Z1304⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6122,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R Z3120 u108 108),Z7115,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u15 Z518 15),Z4536,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1494,(R Z5427 u90 90),Z1494,Z1494⟩,⟨(R Z2503 u108 108),Z6328,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3266 63),Z7237,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4820 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5606,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u84 Z2683 84),Z6587,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3579,Z7443,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3976,Z7708,(R u6 (R u1 Z42 1) 6)⟩,⟨(R Z1153 u24 24),Z4980,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5823,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u113 Z2947 113),Z6840,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4172 u78 78),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1376,(R Z5135 u78 78),Z1376,Z1376⟩,⟨Z2330,Z6166,Z2330,Z2330⟩,⟨(R u127 Z3165 127),Z7139,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4592 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u22 Z1511 22),(R (R Z5511 u36 36) u90 90),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2541,Z6442,Z2541,Z2541⟩,⟨(R u127 Z3299 127),Z7263,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4856,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1812,Z5662,Z1812,Z1812⟩,⟨(R u113 Z2731 113),Z6622,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3641,Z7586,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4030,Z7744,(R u65 Z115 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5010,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u42 Z2143 42),Z5963,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3013 u90 90),Z7044,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4336 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1404,(R (R Z5153 u36 36) u78 78),Z1404,Z1404⟩,⟨(R u42 Z2355 42),Z6219,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3217,Z7175,Z3217,Z3217⟩⟩,⟨⟨Z618,Z4722,Z618,Z618⟩,⟨(R (R (R Z1552 u78 78) u86 86) u90 90),(R Z5539 u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90),(R (R (R Z1552 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2573 113),Z6499,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3395,Z7305,Z3395,Z3395⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4877,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1874,(R Z5723 u102 102),Z1874,Z1874⟩,⟨(R u22 Z2771 22),Z6698,(R u22 Z2771 22),(R u22 Z2771 22)⟩,⟨Z3688,Z7619,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z172,(R Z4085 u102 102),Z7796,Z172⟩,⟨Z1287,Z5044,Z1287,Z1287⟩,⟨(R u44 Z2197 44),Z6015,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u127 Z3061 127),Z7080,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4462,Z459,Z459⟩,⟨(R Z1443 u90 90),(R Z5178 u78 78),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R Z2397 u78 78) u106 106),Z6272,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u63 Z3238 63),Z7215,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4758 u36 36) u78 78),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1645,(R (R Z5557 u90 90) u102 102),Z1645,Z1645⟩,⟨(R u113 Z2633 113),Z6548,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3495,Z7375,Z3495,Z3495⟩⟩,⟨⟨(R u84 Z1006 84),(R Z4910 u78 78),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u6 Z1931 6),(R (R Z5757 u36 36) u102 102),(R u6 Z1931 6),(R u6 Z1931 6)⟩,⟨(R u127 Z2840 127),Z6746,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3773,Z7646,Z3773,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,Z7688,(R u65 Z29 65)⟩,⟨Z1075,Z4965,Z1075,Z1075⟩,⟨(R u104 Z2062 104),(R Z5802 u102 102),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u88 Z2900 88),Z6817,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u22 (R u6 Z250 6) 22),(R Z4146 u78 78),(R u22 (R u6 Z250 6) 22),(R u22 (R u6 Z250 6) 22)⟩,⟨Z1308,(R (R Z5111 u78 78) u90 90),Z1308,Z1308⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6135,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3124,Z7119,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z544 79),Z4552,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1499,Z5441,Z1499,Z1499⟩,⟨(R u113 Z2527 113),Z6342,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),Z7242,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4824 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1765,(R Z5619 u102 102),Z1765,Z1765⟩,⟨(R u84 Z2689 84),Z6592,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3595,Z7485,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3994 u90 90),Z7721,(R u65 Z63 65)⟩,⟨(R u88 Z1159 88),Z4987,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2122,Z5833,Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6860,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4178 u78 78),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1387,(R (R Z5139 u78 78) u102 102),Z1387,Z1387⟩,⟨Z2342,Z6176,Z2342,Z2342⟩,⟨Z3200,Z7150,Z3200,Z3200⟩⟩,⟨⟨Z593,(R Z4608 u102 102),Z593,Z593⟩,⟨(R u22 Z1515 22),(R Z5518 u90 90),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2545 49),Z6455,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,Z7270,Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4860 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1817,(R Z5676 u102 102),Z1817,Z1817⟩,⟨(R u113 Z2739 113),Z6660,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3647,Z7591,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,Z7755,(R u65 Z126 65)⟩,⟨Z1236,(R Z5015 u36 36),Z1236,Z1236⟩,⟨(R u44 (R u42 Z2147 42) 44),Z5983,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R (R Z3017 u90 90) u106 106),Z7051,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4388 u90 90) u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1413,(R (R Z5157 u78 78) u102 102),Z1413,Z1413⟩,⟨(R u42 Z2360 42),Z6228,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨Z3221,Z7186,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z656 79),(R Z4737 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5543 u36 36) u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2577 113),Z6520,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3434,Z7331,Z3434,Z3434⟩⟩,⟨⟨(R Z941 u20 20),Z4890,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1896,Z5740,Z1896,Z1896⟩,⟨(R Z2800 u102 102),Z6703,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3739,Z7628,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4098,Z7815,(R u84 Z183 84)⟩,⟨Z1292,Z5052,Z1292,Z1292⟩,⟨Z2235,Z6020,Z2235,Z2235⟩,⟨Z3071,Z7097,Z3071,Z3071⟩⟩,⟨⟨(R u42 Z472 42),Z4472,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1470,(R Z5183 u78 78),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6286,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),Z7219,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4764 u78 78),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1655,(R Z5577 u90 90),Z1655,Z1655⟩,⟨Z2645,Z6559,Z2645,Z2645⟩,⟨Z3505,Z7413,Z3505,Z3505⟩⟩,⟨⟨(R u84 Z1011 84),(R Z4915 u78 78),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1941,(R Z5762 u36 36),Z1941,Z1941⟩,⟨(R u127 Z2850 127),Z6752,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3799,Z7651,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7665,(R u1 Z18 1)⟩,⟨(R u84 Z1020 84),(R Z4920 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R Z2001 u40 40),(R Z5783 u36 36),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6761,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z4110,Z7849,Z194⟩,⟨Z1297,(R Z5091 u78 78),Z1297,Z1297⟩,⟨Z2241,Z6103,Z2241,Z2241⟩,⟨Z3093,Z7105,Z3093,Z3093⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4510,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1481,(R Z5188 u78 78),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6306,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3256 127),Z7226,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4804 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5585 u90 90),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2669 u20 20),Z6566,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3542,Z7430,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z35,Z3881,Z7695,Z35⟩,⟨(R u22 Z1085 22),(R (R Z4970 u90 90) u102 102),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2074 104),(R Z5807 u102 102),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨Z2912,Z6828,Z2912,Z2912⟩⟩,⟨⟨(R u22 (R u6 Z267 6) 22),(R (R Z4154 u78 78) u102 102),(R u22 (R u6 Z267 6) 22),(R u22 (R u6 Z267 6) 22)⟩,⟨Z1361,(R (R Z5118 u78 78) u102 102),Z1361,Z1361⟩,⟨Z2317,Z6155,Z2317,Z2317⟩,⟨(R u127 Z3151 127),Z7126,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4560 u36 36),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,(R (R Z5464 u36 36) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2532 113),Z6402,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3291 127),Z7249,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4836,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1791,Z5650,Z1791,Z1791⟩,⟨Z2694,Z6600,Z2694,Z2694⟩,⟨Z3617,Z7575,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u36 36),Z7730,(R u65 Z71 65)⟩,⟨Z1171,Z4998,Z1171,Z1171⟩,⟨Z2135,Z5864,Z2135,Z2135⟩,⟨Z2978,Z6883,Z2978,Z2978⟩⟩,⟨⟨(R u6 Z364 6),(R Z4186 u78 78),(R u6 Z364 6),(R u6 Z364 6)⟩,⟨Z1393,(R Z5145 u78 78),Z1393,Z1393⟩,⟨Z2348,Z6195,Z2348,Z2348⟩,⟨Z3210,Z7162,Z3210,Z3210⟩⟩,⟨⟨Z605,Z4680,Z605,Z605⟩,⟨(R u22 Z1520 22),(R Z5531 u90 90),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2550 49),Z6482,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3327,Z7288,Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4866 u36 36),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z1856 104),(R Z5713 u36 36),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2753,Z6670,Z2753,Z2753⟩,⟨Z3665,Z7599,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z139,(R Z4066 u90 90),Z7765,Z139⟩,⟨Z1260,(R Z5023 u102 102),Z1260,Z1260⟩,⟨(R u44 (R u42 Z2152 42) 44),Z5992,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨(R u63 Z3037 63),Z7062,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4423,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u84 Z1428 84),(R (R Z5163 u78 78) u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u42 Z2365 42),Z6250,(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3226,Z7192,Z3226,Z3226⟩⟩,⟨⟨(R Z669 u78 78),Z4747,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1606,(R (R Z5549 u36 36) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2608 49),Z6535,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3463,Z7347,Z3463,Z3463⟩⟩,⟨⟨Z969,Z4899,Z969,Z969⟩,⟨(R Z1918 u102 102),Z5748,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6711,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3760,Z7633,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,Z7677,(R u65 Z22 65)⟩,⟨Z1063,Z4955,Z1063,Z1063⟩,⟨(R u104 Z2007 104),(R Z5787 u36 36),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2888 104),Z6777,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z213 1),Z4118,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1301,(R Z5099 u78 78),Z1301,Z1301⟩,⟨(R u44 Z2248 44),Z6112,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3110,Z7110,Z3110,Z3110⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),(R Z4520 u102 102),(R (R (R Z510 u78 78) u90 90) u106 106),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1491,(R Z5418 u90 90),Z1491,Z1491⟩,⟨(R Z2478 u40 40),Z6314,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3261 127),Z7234,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4816 u36 36) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1712,Z5600,Z1712,Z1712⟩,⟨Z2678,Z6578,Z2678,Z2678⟩,⟨Z3566,Z7440,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,Z7702,(R u1 Z39 1)⟩,⟨(R u22 (R u6 Z1095 6) 22),(R Z4976 u90 90),(R u22 (R u6 Z1095 6) 22),(R u22 (R u6 Z1095 6) 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5813 u102 102),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u113 Z2940 113),Z6836,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4160 u78 78),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1369,(R (R Z5129 u78 78) u102 102),Z1369,Z1369⟩,⟨Z2327,Z6160,Z2327,Z2327⟩,⟨(R u127 Z3162 127),Z7133,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4580 u36 36),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u22 Z1508 22),Z5497,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2537 113),Z6426,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3295 127),Z7255,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z789 79),Z4851,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1799,Z5659,Z1799,Z1799⟩,⟨(R u49 Z2717 49),Z6616,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3632,Z7582,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,Z7739,(R u1 Z91 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z5006,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u44 (R u42 Z2140 42) 44),Z5958,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z2992,Z7041,Z2992,Z2992⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z4328,(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1398,(R (R Z5149 u36 36) u78 78),Z1398,Z1398⟩,⟨Z2352,Z6211,Z2352,Z2352⟩,⟨Z3214,Z7171,Z3214,Z3214⟩⟩,⟨⟨(R Z615 u108 108),Z4706,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R (R Z1549 u78 78) u90 90),(R Z5536 u90 90),(R (R Z1549 u78 78) u90 90),(R (R Z1549 u78 78) u90 90)⟩,⟨(R u113 Z2570 113),Z6494,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3359,Z7292,Z3359,Z3359⟩⟩,⟨⟨(R u22 Z881 22),(R Z4873 u102 102),(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R Z1868 u108 108),(R Z5719 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2767,Z6692,Z2767,Z2767⟩,⟨Z3682,Z7606,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4078,Z7774,(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1283 u90 90),(R Z5028 u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u42 Z2156 42),Z6000,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3051 127),Z7070,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4454,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u84 Z1438 84),(R Z5168 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2377,Z6258,Z2377,Z2377⟩,⟨(R u63 Z3232 63),Z7199,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z694,(R Z4753 u78 78),Z694,Z694⟩,⟨(R Z1630 u24 24),(R (R Z5554 u90 90) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2622 113),Z6540,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3488,Z7354,Z3488,Z3488⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z4906 u78 78),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1923,(R (R Z5753 u36 36) u102 102),Z1923,Z1923⟩,⟨(R u63 Z2826 63),Z6737,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3764,Z7641,Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,Z7685,(R u65 Z26 65)⟩,⟨(R Z1071 u86 86),Z4960,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2019,(R Z5792 u102 102),Z2019,Z2019⟩,⟨(R u104 Z2897 104),Z6791,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4138 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1305,(R (R (R Z5105 u36 36) u78 78) u90 90),Z1305,Z1305⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6130,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨(R Z3121 u108 108),Z7116,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4540,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1495,(R Z5429 u90 90),Z1495,Z1495⟩,⟨(R u49 Z2524 49),Z6336,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),Z7238,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4821 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1761 u102 102),Z5607,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2684,Z6588,Z2684,Z2684⟩,⟨Z3585,Z7451,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3978 u78 78),Z7709,(R u1 Z43 1)⟩,⟨(R Z1154 u24 24),(R Z4981 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2084 42),Z5824,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u113 Z2952 113),Z6844,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4174 u78 78),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1377,(R Z5136 u78 78),Z1377,Z1377⟩,⟨Z2338,Z6168,Z2338,Z2338⟩,⟨(R u127 Z3166 127),Z7144,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4600 u102 102),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1512,(R (R Z5512 u90 90) u102 102),Z1512,Z1512⟩,⟨(R u49 Z2542 49),Z6446,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),Z7264,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4857,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1813,(R (R Z5663 u36 36) u102 102),Z1813,Z1813⟩,⟨(R u113 Z2732 113),Z6623,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3642,Z7587,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4032,Z7745,(R u65 Z116 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5011,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u42 Z2144 42),Z5966,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3014 u90 90) u106 106),Z7047,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z411 1),Z4354,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1406,(R (R Z5154 u36 36) u78 78),Z1406,Z1406⟩,⟨Z2357,Z6220,Z2357,Z2357⟩,⟨Z3218,Z7176,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z621 15),Z4726,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5540 u90 90),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2574 113),Z6503,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3397,Z7321,Z3397,Z3397⟩⟩,⟨⟨Z917,Z4878,Z917,Z917⟩,⟨Z1886,(R Z5724 u102 102),Z1886,Z1886⟩,⟨(R u22 Z2773 22),Z6699,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3729,Z7620,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(R Z4086 u102 102),Z7806,(R u84 Z175 84)⟩,⟨Z1289,Z5045,Z1289,Z1289⟩,⟨Z2229,Z6016,Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z7081,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u42 Z463 42),Z4464,(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1447,(R Z5179 u78 78),Z1447,Z1447⟩,⟨(R (R Z2398 u78 78) u102 102),Z6278,(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u63 Z3239 63),Z7216,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4759 u78 78) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u88 Z1646 88),(R (R Z5558 u90 90) u102 102),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2634 113),Z6555,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3496,Z7397,Z3496,Z3496⟩⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R (R Z4911 u36 36) u78 78),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1932,(R (R Z5758 u36 36) u102 102),Z1932,Z1932⟩,⟨(R u127 Z2846 127),Z6747,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3774,Z7648,Z3774,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,Z7689,(R u65 Z30 65)⟩,⟨(R u22 Z1081 22),(R Z4966 u90 90),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2063 104),(R Z5803 u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6818,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u22 (R u6 Z259 6) 22),(R Z4148 u78 78),(R u22 (R u6 Z259 6) 22),(R u22 (R u6 Z259 6) 22)⟩,⟨Z1311,(R (R Z5112 u78 78) u90 90),Z1311,Z1311⟩,⟨Z2295,Z6139,Z2295,Z2295⟩,⟨(R u63 Z3127 63),Z7120,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z545 79),(R (R Z4553 u36 36) u102 102),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1500,Z5443,Z1500,Z1500⟩,⟨(R u113 Z2528 113),Z6344,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),Z7244,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4825 u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1786 u36 36),(R Z5621 u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2690,Z6594,Z2690,Z2690⟩,⟨Z3613,Z7486,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3998,Z7722,(R u65 Z64 65)⟩,⟨(R u88 Z1161 88),Z4988,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2130 u106 106),Z5853,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6861,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4179 u78 78),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1388,(R Z5140 u78 78),Z1388,Z1388⟩,⟨Z2343,Z6182,Z2343,Z2343⟩,⟨Z3201,Z7151,Z3201,Z3201⟩⟩,⟨⟨Z594,(R Z4612 u102 102),Z594,Z594⟩,⟨Z1516,(R Z5519 u90 90),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z6459,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3319,Z7271,Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4862 u36 36),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1845 104),(R Z5678 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2743 113),Z6662,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3649,Z7593,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,Z7757,(R u65 Z127 65)⟩,⟨Z1238,(R Z5017 u36 36),Z1238,Z1238⟩,⟨(R u44 (R u42 Z2148 42) 44),Z5986,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3018,Z7052,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z426 1),(R Z4402 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1418 u20 20),(R (R Z5159 u78 78) u102 102),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u42 Z2361 42),Z6230,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨Z3222,Z7187,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z657 79),Z4738,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5545 u36 36) u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2593,Z6522,Z2593,Z2593⟩,⟨Z3452,Z7332,Z3452,Z3452⟩⟩,⟨⟨(R u84 Z948 84),Z4891,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1897,Z5741,Z1897,Z1897⟩,⟨(R Z2801 u86 86),Z6706,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3741,Z7629,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4100,Z7817,(R u84 Z184 84)⟩,⟨Z1293,Z5053,Z1293,Z1293⟩,⟨(R Z2236 u108 108),Z6022,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u44 Z3085 44),Z7098,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4480 u102 102),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1471,(R Z5184 u78 78),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6290,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),Z7221,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4765 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2647,Z6560,Z2647,Z2647⟩,⟨Z3536,Z7419,Z3536,Z3536⟩⟩,⟨⟨(R u84 Z1012 84),(R Z4916 u78 78),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u6 Z1942 6),(R Z5774 u36 36),(R u6 Z1942 6),(R u6 Z1942 6)⟩,⟨(R u127 Z2852 127),Z6753,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3800,Z7658,Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3830,Z7666,(R u65 Z19 65)⟩,⟨Z1023,(R Z4952 u90 90),Z1023,Z1023⟩,⟨(R Z2002 u40 40),(R Z5784 u36 36),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6762,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u6 (R u1 Z200 1) 6),Z4112,Z7850,(R u6 (R u1 Z200 1) 6)⟩,⟨Z1298,(R (R Z5093 u78 78) u102 102),Z1298,Z1298⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6106,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨Z3099,Z7106,Z3099,Z3099⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4512,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1482,(R Z5189 u78 78),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6310,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3257 127),Z7227,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4813 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5596,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6567,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3543,Z7431,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3882,Z7696,(R u6 (R u1 Z36 1) 6)⟩,⟨(R u22 (R u6 Z1086 6) 22),(R Z4971 u90 90),(R u22 (R u6 Z1086 6) 22),(R u22 (R u6 Z1086 6) 22)⟩,⟨(R u104 Z2075 104),(R Z5809 u102 102),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u49 Z2920 49),Z6829,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u6 Z269 6),(R (R Z4155 u78 78) u102 102),(R u6 Z269 6),(R u6 Z269 6)⟩,⟨Z1362,(R Z5125 u78 78),Z1362,Z1362⟩,⟨Z2318,Z6156,Z2318,Z2318⟩,⟨(R u127 Z3152 127),Z7127,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4568 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u22 Z1505 22),(R Z5477 u102 102),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u113 Z2534 113),Z6406,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z7251,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4838,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1796,(R Z5653 u36 36),Z1796,Z1796⟩,⟨Z2700,Z6608,Z2700,Z2700⟩,⟨Z3618,Z7576,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),(R Z4012 u36 36),Z7731,(R Z87 u70 70)⟩,⟨Z1181,(R Z5002 u36 36),Z1181,Z1181⟩,⟨(R u44 (R u42 Z2137 42) 44),Z5865,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u42 Z2981 42),Z7037,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4188 u78 78),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R Z5146 u78 78),Z1394,Z1394⟩,⟨(R u42 Z2349 42),Z6198,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨Z3211,Z7168,Z3211,Z3211⟩⟩,⟨⟨Z612,Z4688,Z612,Z612⟩,⟨Z1530,(R (R Z5532 u36 36) u90 90),Z1530,Z1530⟩,⟨(R u49 Z2551 49),Z6486,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,Z7289,Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4868 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1857 104),(R Z5714 u36 36),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u22 Z2757 22),Z6671,(R u22 Z2757 22),(R u22 Z2757 22)⟩,⟨Z3666,Z7601,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z141,(R Z4068 u90 90),Z7766,Z141⟩,⟨Z1273,(R Z5025 u102 102),Z1273,Z1273⟩,⟨(R u42 Z2153 42),Z5994,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3045 127),Z7066,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4426,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u84 Z1429 84),(R (R Z5164 u78 78) u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u42 Z2366 42),Z6254,(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3227,Z7193,Z3227,Z3227⟩⟩,⟨⟨(R u6 Z686 6),Z4748,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R Z1627 u24 24),(R (R Z5550 u36 36) u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2609 49),Z6536,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3464,Z7350,Z3464,Z3464⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),Z4900,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z1919 u102 102),Z5749,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2806,Z6731,Z2806,Z2806⟩,⟨Z3761,Z7637,Z3761,Z3761⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,Z7682,(R u65 Z23 65)⟩,⟨Z1064,(R Z4956 u36 36),Z1064,Z1064⟩,⟨(R u104 Z2009 104),(R Z5788 u36 36),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u88 Z2889 88),Z6781,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z232 65),Z4120,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1302,(R (R Z5102 u78 78) u90 90),Z1302,Z1302⟩,⟨(R u44 Z2249 44),Z6118,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R Z3118 u108 108),Z7112,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4524,(R (R (R Z511 u78 78) u90 90) u106 106),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨Z1492,(R Z5420 u90 90),Z1492,Z1492⟩,⟨(R u104 Z2494 104),Z6319,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u127 Z3263 127),Z7235,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4817 u90 90) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1735 u36 36),Z5604,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2681,Z6579,Z2681,Z2681⟩,⟨Z3572,Z7441,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3895,Z7703,(R u6 (R u1 Z40 1) 6)⟩,⟨(R u22 (R u6 Z1096 6) 22),(R Z4977 u90 90),(R u22 (R u6 Z1096 6) 22),(R u22 (R u6 Z1096 6) 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),(R Z5814 u102 102),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u113 Z2943 113),Z6837,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4168 u78 78),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1370,(R Z5130 u78 78),Z1370,Z1370⟩,⟨Z2328,Z6163,Z2328,Z2328⟩,⟨(R u127 Z3163 127),Z7135,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,(R Z4584 u36 36),Z579,Z579⟩,⟨(R u22 Z1509 22),Z5504,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2538 113),Z6436,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3296 127),Z7256,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z790 79),Z4854,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1800,Z5660,Z1800,Z1800⟩,⟨(R u49 Z2719 49),Z6618,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,Z7584,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4020,Z7740,(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),Z5008,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u42 Z2141 42),Z5959,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3002,Z7042,Z3002,Z3002⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4330 u36 36),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1400,(R (R Z5151 u36 36) u78 78),Z1400,Z1400⟩,⟨(R u42 Z2353 42),Z6212,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3215,Z7172,Z3215,Z3215⟩⟩,⟨⟨(R Z616 u108 108),Z4716,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R (R Z1550 u78 78) u86 86),(R Z5537 u90 90),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u113 Z2571 113),Z6495,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3380,Z7295,Z3380,Z3380⟩⟩,⟨⟨(R u22 Z882 22),(R Z4874 u102 102),(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1871,(R Z5721 u102 102),Z1871,Z1871⟩,⟨(R u22 Z2768 22),Z6695,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3684,Z7609,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4082 u36 36),Z7786,(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1285 u90 90),Z5032,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2189,Z6006,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z7071,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4456,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1439,(R Z5169 u78 78),Z1439,Z1439⟩,⟨(R (R Z2395 u102 102) u106 106),Z6262,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3234 63),Z7200,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4754 u78 78) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1631 u24 24),(R (R Z5555 u90 90) u102 102),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2623 113),Z6546,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3489,Z7360,Z3489,Z3489⟩⟩,⟨⟨(R u88 (R u84 Z1003 84) 88),(R (R Z4907 u78 78) u90 90),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1929,(R (R Z5755 u36 36) u102 102),Z1929,Z1929⟩,⟨(R u127 Z2834 127),Z6738,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3765,Z7642,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3868,Z7686,(R u65 Z27 65)⟩,⟨(R Z1072 u86 86),Z4962,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R Z5794 u102 102),Z2029,Z2029⟩,⟨(R u88 Z2898 88),Z6814,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4142 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1306,(R (R (R Z5106 u78 78) u90 90) u102 102),Z1306,Z1306⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6131,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R Z3122 u108 108),Z7117,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4546,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1496,Z5431,Z1496,Z1496⟩,⟨(R u113 Z2525 113),Z6338,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),Z7239,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4822 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1762 u106 106),(R (R Z5608 u36 36) u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2687,Z6590,Z2687,Z2687⟩,⟨Z3589,Z7459,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3980 u78 78),Z7710,(R u1 Z44 1)⟩,⟨(R u88 Z1156 88),(R Z4982 u102 102),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u42 Z2089 42),Z5827,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2953 113),Z6846,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4176 u78 78),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1381,(R Z5137 u78 78),Z1381,Z1381⟩,⟨Z2339,Z6170,Z2339,Z2339⟩,⟨Z3195,Z7146,Z3195,Z3195⟩⟩,⟨⟨(R u44 Z585 44),(R Z4604 u102 102),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1513,(R Z5515 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2543 49),Z6450,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3316,Z7268,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z794 79),Z4858,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1814,(R Z5672 u102 102),Z1814,Z1814⟩,⟨(R u113 Z2733 113),Z6624,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3644,Z7588,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,Z7746,(R u65 Z117 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5012 u36 36) u102 102),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u42 Z2145 42),Z5970,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R (R Z3015 u90 90) u106 106),Z7049,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4374 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1407,(R (R Z5155 u36 36) u78 78),Z1407,Z1407⟩,⟨Z2358,Z6222,Z2358,Z2358⟩,⟨Z3219,Z7177,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),Z4730,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5541 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2575 113),Z6510,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3399,Z7322,Z3399,Z3399⟩⟩,⟨⟨Z935,Z4879,Z935,Z935⟩,⟨Z1893,Z5726,Z1893,Z1893⟩,⟨Z2781,Z6700,Z2781,Z2781⟩,⟨Z3732,Z7622,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4088 u102 102),Z7807,(R u84 Z177 84)⟩,⟨Z1290,Z5047,Z1290,Z1290⟩,⟨Z2230,Z6018,Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z7095,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z465,Z4466,Z465,Z465⟩,⟨Z1452,(R Z5180 u78 78),Z1452,Z1452⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),Z6280,(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u63 Z3247 63),Z7217,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4760 u78 78),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u88 Z1647 88),(R Z5562 u90 90),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2635 113),Z6556,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3498,Z7411,Z3498,Z3498⟩⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4912 u78 78) u102 102),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R u6 Z1933 6),(R (R Z5759 u36 36) u102 102),(R u6 Z1933 6),(R u6 Z1933 6)⟩,⟨(R u127 Z2847 127),Z6749,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3793,Z7649,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,Z7691,(R u65 Z31 65)⟩,⟨(R u22 (R u6 Z1082 6) 22),(R Z4967 u90 90),(R u22 (R u6 Z1082 6) 22),(R u22 (R u6 Z1082 6) 22)⟩,⟨(R u104 Z2064 104),(R Z5804 u102 102),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u88 Z2903 88),Z6819,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u22 (R u6 Z261 6) 22),(R (R Z4150 u36 36) u78 78),(R u22 (R u6 Z261 6) 22),(R u22 (R u6 Z261 6) 22)⟩,⟨Z1314,(R (R Z5113 u78 78) u90 90),Z1314,Z1314⟩,⟨Z2300,Z6146,Z2300,Z2300⟩,⟨(R u63 Z3128 63),Z7122,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4554 u36 36) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,Z5460,Z1501,Z1501⟩,⟨(R u113 Z2529 113),Z6346,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3272 63),Z7245,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4827,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1787 u36 36),(R Z5623 u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u84 Z2691 84),Z6595,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3614,Z7488,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4002,Z7727,(R u65 Z65 65)⟩,⟨(R u88 Z1162 88),Z4989,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2131 u106 106),Z5857,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2965,Z6872,Z2965,Z2965⟩⟩,⟨⟨Z349,(R Z4180 u78 78),Z349,Z349⟩,⟨Z1389,(R Z5142 u78 78),Z1389,Z1389⟩,⟨Z2344,Z6186,Z2344,Z2344⟩,⟨Z3203,Z7159,Z3203,Z3203⟩⟩,⟨⟨Z599,(R Z4616 u102 102),Z599,Z599⟩,⟨(R u22 Z1517 22),(R Z5521 u90 90),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u49 Z2547 49),Z6470,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3320,Z7279,Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4863 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1848,Z5681,Z1848,Z1848⟩,⟨(R u113 Z2744 113),Z6663,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3651,Z7595,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,Z7758,(R u65 Z128 65)⟩,⟨Z1239,(R Z5018 u36 36),Z1239,Z1239⟩,⟨(R u44 (R u42 Z2149 42) 44),Z5987,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨(R u63 Z3024 63),Z7055,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4408 u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u84 Z1425 84),(R (R Z5160 u78 78) u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2362,Z6231,Z2362,Z2362⟩,⟨Z3223,Z7189,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z658 79),Z4740,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5546 u36 36) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,Z6526,Z2594,Z2594⟩,⟨Z3456,Z7333,Z3456,Z3456⟩⟩,⟨⟨(R u84 Z949 84),Z4892,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1911,Z5742,Z1911,Z1911⟩,⟨(R (R Z2802 u86 86) u102 102),Z6707,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3756,Z7630,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4104,Z7839,(R u84 Z186 84)⟩,⟨Z1294,Z5054,Z1294,Z1294⟩,⟨(R Z2237 u108 108),Z6026,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3086,Z7099,Z3086,Z3086⟩⟩,⟨⟨Z476,Z4492,Z476,Z476⟩,⟨Z1478,(R Z5185 u78 78),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6292,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3252 127),Z7223,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4766 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5582 u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2652,Z6562,Z2652,Z2652⟩,⟨Z3538,Z7422,Z3538,Z3538⟩⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R Z4917 u78 78),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u6 Z1943 6),(R Z5775 u36 36),(R u6 Z1943 6),(R u6 Z1943 6)⟩,⟨Z2855,Z6754,Z2855,Z2855⟩,⟨Z3823,Z7659,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3831,Z7674,(R u65 Z20 65)⟩,⟨(R u22 Z1025 22),Z4953,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2004 104),(R Z5785 u36 36),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6763,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u6 (R u1 Z201 1) 6),Z4114,Z7852,(R u6 (R u1 Z201 1) 6)⟩,⟨Z1299,(R Z5094 u78 78),Z1299,Z1299⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6110,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨Z3101,Z7107,Z3101,Z3101⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z4516 u36 36),(R (R (R Z508 u78 78) u90 90) u106 106),(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1483,(R Z5190 u78 78),Z1483,Z1483⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6311,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z7228,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4814 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5598 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6568,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3553,Z7432,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,Z7697,(R u1 Z37 1)⟩,⟨(R u22 (R u6 Z1093 6) 22),(R Z4973 u90 90),(R u22 (R u6 Z1093 6) 22),(R u22 (R u6 Z1093 6) 22)⟩,⟨(R u104 Z2076 104),(R Z5811 u102 102),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u49 Z2921 49),Z6833,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4156 u78 78) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1364,(R Z5127 u78 78),Z1364,Z1364⟩,⟨Z2319,Z6158,Z2319,Z2319⟩,⟨(R u127 Z3153 127),Z7129,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z562,(R Z4572 u36 36),Z562,Z562⟩,⟨Z1506,Z5484,Z1506,Z1506⟩,⟨(R u113 Z2535 113),Z6410,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z7253,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4849 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1797,(R Z5654 u102 102),Z1797,Z1797⟩,⟨(R u49 Z2706 49),Z6614,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,Z7577,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z88,(R Z4014 u102 102),Z7732,Z88⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5003 u102 102),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u44 (R u42 Z2138 42) 44),Z5869,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u42 Z2984 42),Z7038,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4314 u90 90),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1395,(R Z5147 u78 78),Z1395,Z1395⟩,⟨Z2350,Z6199,Z2350,Z2350⟩,⟨Z3212,Z7169,Z3212,Z3212⟩⟩,⟨⟨(R Z613 u108 108),Z4696,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R Z5533 u90 90) u102 102),(R (R (R Z1547 u78 78) u86 86) u90 90),(R (R (R Z1547 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2568 113),Z6490,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,Z7290,Z3352,Z3352⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4870 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1860,(R Z5715 u36 36),Z1860,Z1860⟩,⟨(R u22 Z2762 22),Z6672,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3668,Z7603,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z152,Z4072,Z7767,Z152⟩,⟨Z1274,(R Z5026 u102 102),Z1274,Z1274⟩,⟨(R u42 Z2154 42),Z5995,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3049 127),Z7067,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4436 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1430,(R Z5166 u78 78),Z1430,Z1430⟩,⟨(R u42 Z2367 42),Z6255,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3228,Z7196,Z3228,Z3228⟩⟩,⟨⟨(R u6 Z688 6),Z4749,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨(R Z1628 u24 24),(R (R Z5551 u90 90) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2610 49),Z6538,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,Z7351,Z3465,Z3465⟩⟩,⟨⟨(R u84 Z999 84),Z4901,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1920 u102 102),Z5750,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3762,Z7639,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,Z7683,(R u65 Z24 65)⟩,⟨Z1069,(R Z4957 u102 102),Z1069,Z1069⟩,⟨(R u104 Z2010 104),(R Z5790 u102 102),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2892 88),Z6782,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4130 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1303,(R (R Z5103 u78 78) u90 90),Z1303,Z1303⟩,⟨(R u44 Z2252 44),Z6121,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3119,Z7114,Z3119,Z3119⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨Z1493,(R (R Z5421 u36 36) u90 90),Z1493,Z1493⟩,⟨(R u104 Z2495 104),Z6326,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3265 63),Z7236,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4818 u90 90),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5605,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u84 Z2682 84),Z6580,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3575,Z7442,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3974,Z7706,(R u6 (R u1 Z41 1) 6)⟩,⟨Z1129,(R Z4978 u90 90),Z1129,Z1129⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5816 u102 102),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u113 Z2946 113),Z6838,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4170 u78 78),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1371,(R Z5134 u78 78),Z1371,Z1371⟩,⟨Z2329,Z6164,Z2329,Z2329⟩,⟨(R u127 Z3164 127),Z7136,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u44 Z580 44),(R Z4588 u36 36),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1510,(R Z5510 u90 90),Z1510,Z1510⟩,⟨(R u113 Z2540 113),Z6438,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3297 127),Z7257,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z791 79),Z4855,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1808,Z5661,Z1808,Z1808⟩,⟨(R u113 Z2727 113),Z6619,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3639,Z7585,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4028,Z7742,(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5009,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨(R u42 Z2142 42),Z5962,(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3012 u106 106),Z7043,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨Z406,(R Z4334 u102 102),Z406,Z406⟩,⟨Z1401,(R (R Z5152 u36 36) u78 78),Z1401,Z1401⟩,⟨(R u42 Z2354 42),Z6218,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3216,Z7173,Z3216,Z3216⟩⟩,⟨⟨(R Z617 u108 108),Z4720,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5538 u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u113 Z2572 113),Z6498,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3392,Z7296,Z3392,Z3392⟩⟩,⟨⟨(R Z888 u20 20),(R Z4875 u102 102),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1873,(R Z5722 u102 102),Z1873,Z1873⟩,⟨(R u22 Z2769 22),Z6696,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3686,Z7611,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4084 u36 36),Z7794,(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1286 u90 90),Z5043,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2191 44),Z6008,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u127 Z3057 127),Z7072,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,Z4458,Z455,Z455⟩,⟨(R u84 Z1440 84),(R Z5170 u78 78),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),Z6270,(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u63 Z3235 63),Z7201,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4757 u78 78),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u88 Z1643 88),(R (R Z5556 u90 90) u102 102),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u113 Z2632 113),Z6547,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,Z7366,Z3493,Z3493⟩⟩,⟨⟨(R u84 Z1004 84),(R Z4908 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1930,(R (R Z5756 u36 36) u102 102),Z1930,Z1930⟩,⟨(R u127 Z2837 127),Z6742,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3767,Z7644,Z3767,Z3767⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,Z7687,(R u65 Z28 65)⟩,⟨(R Z1074 u86 86),Z4964,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2061 104),(R Z5795 u102 102),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u104 Z2899 104),Z6816,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z244 u70 70),(R Z4144 u78 78),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1307,(R (R Z5107 u78 78) u90 90),Z1307,Z1307⟩,⟨(R u44 Z2261 44),Z6134,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R Z3123 u108 108),Z7118,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4550,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1497,Z5432,Z1497,Z1497⟩,⟨(R u113 Z2526 113),Z6339,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),Z7240,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z759 15),(R Z4823 u90 90),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5615 u36 36),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u84 Z2688 84),Z6591,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3591,Z7484,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3990,Z7711,(R u1 Z45 1)⟩,⟨(R u88 Z1158 88),Z4985,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2121,Z5828,Z2121,Z2121⟩,⟨(R u113 Z2955 113),Z6847,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4177 u78 78),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1382,(R (R Z5138 u36 36) u78 78),Z1382,Z1382⟩,⟨Z2340,Z6174,Z2340,Z2340⟩,⟨Z3197,Z7148,Z3197,Z3197⟩⟩,⟨⟨Z586,(R Z4606 u102 102),Z586,Z586⟩,⟨(R u22 Z1514 22),(R Z5517 u90 90),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2544 49),Z6454,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,Z7269,Z3317,Z3317⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4859 u36 36) u102 102),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1815,(R Z5674 u102 102),Z1815,Z1815⟩,⟨(R u113 Z2738 113),Z6627,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3645,Z7589,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4038,Z7747,(R u65 Z118 65)⟩,⟨Z1235,(R Z5013 u36 36),Z1235,Z1235⟩,⟨(R u42 Z2146 42),Z5982,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7050,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4384 u36 36) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1410,(R (R Z5156 u36 36) u78 78),Z1410,Z1410⟩,⟨(R u42 Z2359 42),Z6226,(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨Z3220,Z7178,Z3220,Z3220⟩⟩,⟨⟨(R u15 Z634 15),(R Z4733 u78 78),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z5542 u36 36) u90 90) u102 102),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2576 113),Z6518,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3418,Z7330,Z3418,Z3418⟩⟩,⟨⟨(R Z940 u20 20),Z4889,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1894,Z5739,Z1894,Z1894⟩,⟨Z2790,Z6702,Z2790,Z2790⟩,⟨Z3735,Z7627,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4092,Z7813,(R u84 Z181 84)⟩,⟨Z1291,Z5051,Z1291,Z1291⟩,⟨Z2231,Z6019,Z2231,Z2231⟩,⟨Z3068,Z7096,Z3068,Z3068⟩⟩,⟨⟨Z471,Z4470,Z471,Z471⟩,⟨Z1464,(R Z5181 u78 78),Z1464,Z1464⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),Z6282,(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3248 127),Z7218,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4763 u78 78),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u88 Z1649 88),(R Z5573 u90 90),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2636 113),Z6558,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3503,Z7412,Z3503,Z3503⟩⟩,⟨⟨(R u88 (R u84 Z1009 84) 88),(R Z4913 u78 78),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R u6 Z1934 6),(R (R Z5760 u36 36) u102 102),(R u6 Z1934 6),(R u6 Z1934 6)⟩,⟨(R u127 Z2849 127),Z6751,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3794,Z7650,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3879,Z7693,(R u65 Z32 65)⟩,⟨(R u22 Z1083 22),(R Z4968 u90 90),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2065 104),(R Z5805 u102 102),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6823,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u6 Z262 6),(R (R Z4152 u36 36) u78 78),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1341,(R (R Z5114 u78 78) u90 90),Z1341,Z1341⟩,⟨Z2303,Z6147,Z2303,Z2303⟩,⟨(R u63 Z3136 63),Z7124,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4555 u36 36) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u22 Z1502 22),Z5462,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2530 113),Z6347,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),Z7246,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4832,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1788 u36 36),Z5641,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u84 Z2692 84),Z6598,(R u84 Z2692 84),(R u84 Z2692 84)⟩,⟨Z3615,Z7567,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4006,Z7728,(R u65 Z69 65)⟩,⟨Z1167,Z4990,Z1167,Z1167⟩,⟨(R Z2133 u106 106),Z5858,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2972,Z6879,Z2972,Z2972⟩⟩,⟨⟨Z353,(R Z4182 u78 78),Z353,Z353⟩,⟨Z1390,(R Z5143 u78 78),Z1390,Z1390⟩,⟨Z2345,Z6190,Z2345,Z2345⟩,⟨Z3208,Z7160,Z3208,Z3208⟩⟩,⟨⟨Z602,(R Z4620 u102 102),Z602,Z602⟩,⟨(R u22 Z1518 22),(R (R Z5522 u36 36) u90 90),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u49 Z2548 49),Z6478,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3325,Z7281,Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4864 u36 36),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1850 104),(R (R Z5708 u36 36) u102 102),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2745 113),Z6664,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3661,Z7596,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4048,Z7763,(R u65 Z129 65)⟩,⟨Z1241,(R Z5019 u36 36),Z1241,Z1241⟩,⟨(R u44 (R u42 Z2150 42) 44),Z5990,(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨(R u63 Z3025 63),Z7056,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4410 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1426,(R (R Z5161 u78 78) u102 102),Z1426,Z1426⟩,⟨Z2363,Z6242,Z2363,Z2363⟩,⟨Z3224,Z7190,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z659 79),(R Z4742 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5547 u36 36) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6530,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3458,Z7341,Z3458,Z3458⟩⟩,⟨⟨(R u84 Z951 84),Z4894,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1912,Z5743,Z1912,Z1912⟩,⟨(R (R Z2803 u86 86) u102 102),Z6708,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3758,Z7631,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4106,Z7841,(R u84 Z187 84)⟩,⟨Z1295,Z5055,Z1295,Z1295⟩,⟨(R Z2238 u108 108),Z6027,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u44 Z3087 44),Z7101,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u42 Z478 42),Z4500,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1479,(R Z5186 u78 78),Z1479,Z1479⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6298,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3253 127),Z7224,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4767 u78 78),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5583 u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2658,Z6563,Z2658,Z2658⟩,⟨Z3539,Z7423,Z3539,Z3539⟩⟩,⟨⟨(R u88 (R u84 Z1014 84) 88),(R Z4918 u78 78),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u6 Z1944 6),(R Z5777 u36 36),(R u6 Z1944 6),(R u6 Z1944 6)⟩,⟨Z2859,Z6756,Z2859,Z2859⟩,⟨Z3826,Z7663,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31592 ok31592)
