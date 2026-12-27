import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s28703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375485) (lf 57349) (lf 57349)) (node (lf 127005875314855) (lf 1117024657037197328) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535523139655) (lf 1062972116733624328) (lf 44535523139655) (lf 44535523139655)) (node (lf 1974385) (lf 7748515293456293724172) (lf 1974385) (lf 1974385))) (node (node (lf 1384585) (lf 1134996726765027356) (lf 1384585) (lf 1384585)) (node (lf 1369129474180055056) (lf 7600923341861002149928) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 103366625961301253300994070) (lf 122610311200804) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16846250171) (lf 801731996492808228) (lf 16846250171) (lf 16846250171))) (node (node (lf 10537312403) (lf 927848738507571264) (lf 10537312403) (lf 10537312403)) (node (lf 16711622825) (lf 981884780365381686) (lf 16711622825) (lf 16711622825)) (node (lf 16980353181) (lf 1062972120760156228) (lf 16980353181) (lf 16980353181)) (node (lf 3227913) (lf 765703201487142950) (lf 3227913) (lf 3227913))) (node (node (lf 121508719730843) (lf 1135043458626453624) (lf 121508719730843) (lf 121508719730843)) (node (lf 1614019) (lf 9150566958536455831630) (lf 1614019) (lf 1614019)) (node (lf 16712081639) (lf 6789167505832317108232) (lf 16712081639) (lf 16712081639)) (node (lf 3244363) (lf 7969903268128231079992) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597579) (lf 89620666875920) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 9297942725255005323292) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192783) (lf 1004393986301149204) (lf 62128917192783) (lf 62128917192783)) (node (lf 1126035163082014898) (lf 945837291111481364) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 7453250302387237781643) (lf 1080956280485314600) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094058517) (lf 8265105207707556298792) (lf 4094058517) (lf 4094058517)) (node (lf 1549304248486510676) (lf 93464864358442) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 1139548160517701820) (lf 990885382684229668) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 10134659209) (lf 963883580894396494) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029098) (lf 8265006138411358617658) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 106390194929471084095471648) (lf 120952655151184) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3522847) (lf 972868784883367974) (lf 3522847) (lf 3522847))) (node (node (lf 270359) (lf 1008898681950502928) (lf 270359) (lf 270359)) (node (lf 12027736550504384708614) (lf 1117015860944044116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315742795) (lf 7969822176946659196936) (lf 7315742795) (lf 7315742795)) (node (lf 3359063) (lf 972880879511273532) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 13086916624) (lf 10000343173) (lf 10000343173)) (node (lf 129204361715851) (lf 981870486714220572) (lf 129204361715851) (lf 129204361715851)) (node (lf 1089990970954113218) (lf 972882532805312532) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 7969795161945964691476) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301723147) (lf 1135002774548742190) (lf 5301723147) (lf 5301723147)) (node (lf 65424633258023) (lf 8264979110216524578862) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357895706) (lf 1062972119552196658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2023615) (lf 990893079265738788) (lf 2023615) (lf 2023615))) (node (node (lf 972878685320429716) (lf 123158389325908) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 106115557187741) (lf 8855365002464456196160) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 6936606350433440595976) (lf 1876163) (lf 1876163)) (node (lf 3506485) (lf 6936804531906789441586) (lf 3506485) (lf 3506485))) (node (node (lf 1826967) (lf 1080963973643681808) (lf 1826967) (lf 1826967)) (node (lf 1777801) (lf 9150666047623862812768) (lf 1777801) (lf 1777801)) (node (lf 13429788193594314408036) (lf 7969885227341442498568) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3318163) (lf 8117513256112264724548) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 819744752848519196) (lf 11208417415) (lf 11208417415)) (node (lf 131403384971407) (lf 6715398561528040243240) (lf 131403384971407) (lf 131403384971407)) (node (lf 51133264076821) (lf 107764957872164) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712130745) (lf 882786896194338836) (lf 16712130745) (lf 16712130745))) (node (node (lf 5570453523) (lf 878307492936286266) (lf 5570453523) (lf 5570453523)) (node (lf 8120639543) (lf 8855401021365870575662) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 122608163618876) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249050849) (lf 108857020432420) (lf 17249050849) (lf 17249050849))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14698111115) (lf 14698111115)) (node (lf 1564847) (lf 9150593972437638709312) (lf 1564847) (lf 1564847)) (node (lf 827461) (lf 828737101985251336) (lf 827461) (lf 827461)) (node (lf 3522881) (lf 8117477217419641045042) (lf 3522881) (lf 3522881))) (node (node (lf 319523) (lf 1117005965339246608) (lf 319523) (lf 319523)) (node (lf 15906463941) (lf 860290892048072712) (lf 15906463941) (lf 15906463941)) (node (lf 1941733) (lf 828739301008506892) (lf 1941733) (lf 1941733)) (node (lf 3309933) (lf 8117540285406610391122) (lf 3309933) (lf 3309933))))) (node (node (node (node (lf 90119) (lf 3539325) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 6862945485923151052828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 100949364644900102929465414) (lf 1004403881369075724) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194349) (lf 945832893065330700) (lf 16175194349) (lf 16175194349))) (node (node (lf 2885787659) (lf 837761900606865448) (lf 2885787659) (lf 2885787659)) (node (lf 102816619585683) (lf 8265006128515753967656) (lf 102816619585683) (lf 102816619585683)) (node (lf 135804116164807) (lf 860285396503117862) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615725) (lf 891803990382395428) (lf 8389615725) (lf 8389615725))) (node (node (lf 3691175955) (lf 981890282822516800) (lf 3691175955) (lf 3691175955)) (node (lf 67623924949035) (lf 1135007169977679926) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 990900776048754758) (lf 778331) (lf 778331)) (node (lf 3195149) (lf 7231952430489609371686) (lf 3195149) (lf 3195149))) (node (node (lf 121508719763613) (lf 927827290380009488) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 9298167932724164952142) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 7969759126551875895304) (lf 16712081637) (lf 16712081637)) (node (lf 3359055) (lf 7969939296925250109496) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 107214061027344) (lf 1089541) (lf 1089541)) (node (lf 12416524425) (lf 8855274910680699322396) (lf 12416524425) (lf 12416524425)) (node (lf 1513271053890756686) (lf 1004403881905946644) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 8389599317) (lf 7231871355800711905300) (lf 8389599317) (lf 8389599317))) (node (node (lf 1206980094170578948) (lf 878301994572759086) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 417813) (lf 8265123222106065813544) (lf 417813) (lf 417813)) (node (lf 1777879) (lf 882803389875388466) (lf 1777879) (lf 1777879)) (node (lf 115457138689183988937637950) (lf 882803388063301668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14564139159) (lf 1008919579315667022) (lf 14564139159) (lf 14564139159)) (node (lf 1548349) (lf 981886979388637242) (lf 1548349) (lf 1548349)) (node (lf 9445746397716005191840) (lf 1004421478253002834) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3260709) (lf 6936777505910978658346) (lf 3260709) (lf 3260709))) (node (node (lf 516111) (lf 819750793317302288) (lf 516111) (lf 516111)) (node (lf 15503909063) (lf 1135043453861691476) (lf 15503909063) (lf 15503909063)) (node (lf 16040960235) (lf 7453331357280361742344) (lf 16040960235) (lf 16040960235)) (node (lf 3178841) (lf 8117540273311982485564) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221666949) (lf 119859854393360) (lf 13221666949) (lf 13221666949)) (node (lf 15906201741) (lf 1134992876326518812) (lf 15906201741) (lf 15906201741)) (node (lf 8929206034056095482002) (lf 1062930883168428052) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130803) (lf 7305739396888977145876) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 927841589735833654) (lf 11745222791) (lf 11745222791)) (node (lf 101717107957927) (lf 864786791604420654) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439131) (lf 1004413779926663224) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 909830483788398628) (lf 2105473) (lf 2105473))) (node (node (lf 1269787) (lf 136352529055828) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 981890277923520576) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 666607514057605128) (lf 1892547) (lf 1892547)) (node (lf 3522871) (lf 8117396152626348228658) (lf 3522871) (lf 3522871))) (node (node (lf 4362346525) (lf 1008908577555300368) (lf 4362346525) (lf 4362346525)) (node (lf 12175328519692063694914) (lf 14965792804) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441600868452) (lf 990866690986868744) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3473761) (lf 945864778902536262) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 878307490923020316) (lf 1122313) (lf 1122313)) (node (lf 1071961176664227982) (lf 783718699776720936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820741) (lf 111063492804644) (lf 6241820741) (lf 6241820741)) (node (lf 2056315) (lf 8707745989688981749780) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 963872585778118714) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 9150593962542034059310) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 1004411581708681284) (lf 68725987057749) (lf 68725987057749)) (node (lf 17248952545) (lf 972888576092618788) (lf 17248952545) (lf 17248952545))) (node (node (lf 33537050976269) (lf 1135026963804553306) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557171361) (lf 9298276011418640646208) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876165) (lf 909801896485879816) (lf 1876165) (lf 1876165)) (node (lf 3227973) (lf 846777890384609336) (lf 3227973) (lf 3227973))) (node (node (lf 1466531) (lf 123151745450000) (lf 1466531) (lf 1466531)) (node (lf 15906463885) (lf 1004411577682149384) (lf 15906463885) (lf 15906463885)) (node (lf 7584210991) (lf 990868890009763852) (lf 7584210991) (lf 7584210991)) (lf 3457393)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 8264898035527627112476) (lf 1384489) (lf 1384489)) (node (lf 131405532717255) (lf 76972189941772) (lf 131405532717255) (lf 131405532717255)) (node (lf 942163) (lf 747678904554389524) (lf 942163) (lf 942163))) (node (node (lf 10403029131) (lf 927833893154439208) (lf 10403029131) (lf 10403029131)) (node (lf 837769598262853778) (lf 927833887852838952) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9076798002144061472918) (lf 1004410480183771174) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 1062940778772611108) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1237127) (lf 1080969474624847936) (lf 1237127) (lf 1237127)) (node (lf 94905178124558541550600218) (lf 9298140897932261146678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 972888576562495562) (lf 1827035) (lf 1827035)) (node (lf 3457297) (lf 8117414160427787976742) (lf 3457297) (lf 3457297))) (node (node (lf 121508719730829) (lf 1134992876326060048) (lf 121508719730829) (lf 121508719730829)) (node (lf 11953940565910645915652) (lf 1008923970718318676) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2040049) (lf 801715505831755784) (lf 2040049) (lf 2040049)) (node (lf 3211601) (lf 8707854095871248138296) (lf 3211601) (lf 3211601)))) (node (node (node (lf 4630585349) (lf 107214866432016) (lf 4630585349) (lf 4630585349)) (node (lf 10994736874783047434250) (lf 8265006121918684200988) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1728595) (lf 1004410478975811604) (lf 1728595) (lf 1728595)) (node (lf 991317) (lf 6567806583544469602324) (lf 991317) (lf 991317))) (node (node (lf 1155211) (lf 927848737299611694) (lf 1155211) (lf 1155211)) (node (lf 466981) (lf 9298167911833444024360) (lf 466981) (lf 466981)) (node (lf 16711950553) (lf 1004413779524010034) (lf 16711950553) (lf 16711950553)) (node (lf 2105567) (lf 990889780730806308) (lf 2105567) (lf 2105567))) (node (node (lf 12416360585) (lf 1135020366734786638) (lf 12416360585) (lf 12416360585)) (node (lf 4094124061) (lf 8265105217603160948794) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 1062972121699680338) (lf 876645) (lf 876645)) (node (lf 3211559) (lf 846770193803214890) (lf 3211559) (lf 3211559))) (node (node (lf 1319055) (lf 963865983540641808) (lf 1319055) (lf 1319055)) (node (lf 14564253893) (lf 8855446079352376918102) (lf 14564253893) (lf 14564253893)) (node (lf 16040943819) (lf 8117414143935113560072) (lf 16040943819) (lf 16040943819)) (node (lf 3359067) (lf 8117459212916736180292) (lf 3359067) (lf 3359067)))) (node (node (node (lf 4764803079) (lf 131954482479120) (lf 4764803079) (lf 4764803079)) (node (lf 15839084684) (lf 8855419025868775440412) (lf 15839084684) (lf 15839084684)) (node (lf 48933972369429) (lf 105014769303588) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880279) (lf 8707691946493453205524) (lf 16577880279) (lf 16577880279))) (node (node (lf 1140957193) (lf 963877534855512118) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 9150449847353957941294) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 1004423675531460664) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658067521) (lf 1062952873400696868) (lf 8658067521) (lf 8658067521))) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 6107389979) (lf 6107389979)) (node (lf 1135012671898730652) (lf 1135012667535818816) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1925283) (lf 6936642379230459625480) (lf 1925283) (lf 1925283)) (node (lf 3440955) (lf 7969840214434912895026) (lf 3440955) (lf 3440955))) (node (node (lf 6510092321) (lf 963875879145439248) (lf 6510092321) (lf 6510092321)) (node (lf 14698537163) (lf 1004384089891045384) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 8707836055084459556872) (lf 16980484331) (lf 16980484331)) (node (lf 3162467) (lf 8707836089169320017990) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1188972292462395396) (lf 963859940924637212) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 7583686697) (lf 9297942731852075089960) (lf 7583686697) (lf 7583686697)) (node (lf 102762089264516544363790356) (lf 6375997476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8255135803) (lf 945837291111841812) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161240211) (lf 1008908582051905594) (lf 14161240211) (lf 14161240211)) (node (lf 106115288719529) (lf 9298276001523035996206) (lf 106115288719529) (lf 106115288719529)) (node (lf 12839492374438441861204) (lf 945863680263340100) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3162371) (lf 120952453726244) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736280084) (lf 1117015863829921888) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9445602264933595545760) (lf 1080977167783460942) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1958119) (lf 1062924286098178056) (lf 1958119) (lf 1958119)) (node (lf 3162439) (lf 882806687403638840) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 1008923970718318608) (lf 1368103) (lf 1368103)) (node (lf 15906611341) (lf 1004418174752014344) (lf 15906611341) (lf 15906611341)) (node (lf 16175194319) (lf 7231952416195958210572) (lf 16175194319) (lf 16175194319)) (lf 3252619)))) (node (node (node (node (lf 1204359) (lf 105564055560256) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 7084333436405832597532) (lf 2751782921) (lf 2751782921)) (node (lf 999912930287337614) (lf 105013292859412) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880243) (lf 846758097832935444) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 981877088682983464) (lf 13624270987) (lf 13624270987)) (node (lf 8929061901273685835922) (lf 1008898681950863400) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 1004423674323501094) (lf 66526426882133) (lf 66526426882133)) (node (lf 139104127525053) (lf 882798990016725028) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14429642899) (lf 1135012670153392192) (lf 14429642899) (lf 14429642899)) (node (lf 138001394393259) (lf 9150666024534118629430) (lf 138001394393259) (lf 138001394393259)) (node (lf 53332555800657) (lf 1062960569982378058) (lf 53332555800657) (lf 53332555800657)) (node (lf 3522845) (lf 891803991053746214) (lf 3522845) (lf 3522845))) (node (node (lf 8117414157133615939724) (lf 864783491727163408) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630279) (lf 1080983764853276756) (lf 1630279) (lf 1630279)) (node (lf 1117024664420122792) (lf 7305739390291907379208) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3162451) (lf 891816085681651772) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 107215269134352) (lf 2483200005) (lf 2483200005)) (node (lf 15772016811) (lf 8265069172313467502620) (lf 15772016811) (lf 15772016811)) (node (lf 133605361377491) (lf 122605479264276) (lf 133605361377491) (lf 133605361377491)) (node (lf 2023543) (lf 6936777493816350752788) (lf 2023543) (lf 2023543))) (node (node (lf 1286285) (lf 1080959579020197934) (lf 1286285) (lf 1286285)) (node (lf 303125) (lf 7084369475098456277038) (lf 303125) (lf 303125)) (node (lf 67626206978123) (lf 972882534818578482) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056415) (lf 891813885987192868) (lf 2056415) (lf 2056415))) (node (node (lf 14564139169) (lf 117660831105108) (lf 14564139169) (lf 14564139169)) (node (lf 8389140541) (lf 9298239979323086733370) (lf 8389140541) (lf 8389140541)) (node (lf 106994141370981130044981282) (lf 5460866824533992112136) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3309867) (lf 909820588586516522) (lf 3309867) (lf 3309867))) (node (node (lf 1269903) (lf 1135002771930857488) (lf 1269903) (lf 1269903)) (node (lf 1630345) (lf 8855446081551400173658) (lf 1630345) (lf 1630345)) (node (lf 9224444023324234301610) (lf 7969876220142187741192) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178845) (lf 972885277557784644) (lf 3178845) (lf 3178845)))) (node (node (node (lf 11208302727) (lf 138551552344080) (lf 11208302727) (lf 11208302727)) (node (lf 3154468903) (lf 9298167905236374257692) (lf 3154468903) (lf 3154468903)) (node (lf 46734814781461) (lf 105015708942372) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 7969840197942238478356) (lf 16577650871) (lf 16577650871))) (node (node (lf 82209907356971112272592904) (lf 1116999922186387510) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9076653868811560468630) (lf 1080959575597416494) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1004410481660166204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657969249) (lf 945863679390810148) (lf 8657969249) (lf 8657969249))) (node (node (lf 14698127515) (lf 1117010368419266646) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 8265123235300205346880) (lf 516143) (lf 516143)) (node (lf 1876069) (lf 7969660047360073564168) (lf 1876069) (lf 1876069)) (node (lf 3375425) (lf 8117450195821876772914) (lf 3375425) (lf 3375425))) (node (node (lf 1581217) (lf 1116998268757737488) (lf 1581217) (lf 1581217)) (node (lf 14698504331) (lf 1004393985495842824) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 7231790286609372577804) (lf 16980517101) (lf 16980517101)) (node (lf 3178861) (lf 972892974139195472) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1122439) (lf 1008913529384468508) (lf 1122439) (lf 1122439)) (node (lf 4362412049) (lf 9150404808059149271080) (lf 4362412049) (lf 4362412049)) (node (lf 65426781003847) (lf 118760074313764) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980598971) (lf 7969939277134040809492) (lf 16980598971) (lf 16980598971))) (node (node (lf 1946329107) (lf 1116999922454822970) (lf 1946329107) (lf 1946329107)) (node (lf 16711622839) (lf 8855301946572114755638) (lf 16711622839) (lf 16711622839)) (node (lf 14832853149) (lf 990899676537126980) (lf 14832853149) (lf 14832853149)) (node (lf 3293443) (lf 1062964968028782628) (lf 3293443) (lf 3293443))) (node (node (lf 86322065875085) (lf 1117024659922944112) (lf 86322065875085) (lf 86322065875085)) (node (lf 565315) (lf 8855401038958056620110) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 747672310303211528) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 8707746009480191049784) (lf 3293511) (lf 3293511))) (node (node (lf 100617059377319) (lf 1135026961187029008) (lf 100617059377319) (lf 100617059377319)) (node (lf 129757137682572) (lf 990866691188293640) (lf 129757137682572) (lf 129757137682572)) (node (lf 16040911055) (lf 8117396131735627300876) (lf 16040911055) (lf 16040911055)) (lf 3506553))))) (node (node (node (node (node (lf 90117) (lf 3391869) (lf 90117) (lf 90117)) (node (lf 100617059360903) (lf 1135039055815114768) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028331806795) (lf 105012755988492) (lf 61028331806795) (lf 61028331806795)) (node (lf 8657969261) (lf 7969876222341210996748) (lf 8657969261) (lf 8657969261))) (node (node (lf 1138699) (lf 1135014318951071772) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 864783493069537320) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 129755190755364) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16846119099) (lf 828753594659684388) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 105564055699520) (lf 10537312389) (lf 10537312389)) (node (lf 1116998273120780456) (lf 1008906378532257846) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 1135030266232520860) (lf 108858027147334) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3293449) (lf 6936777503711955402790) (lf 3293449) (lf 3293449))) (node (node (lf 103914654638229) (lf 756690501989793808) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 9298140911126400680014) (lf 1630403) (lf 1630403)) (node (lf 1974503) (lf 7231889363602151653384) (lf 1974503) (lf 1974503)) (node (lf 3260747) (lf 945857082321141816) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335443) (lf 107212852920336) (lf 1335443) (lf 1335443)) (node (lf 3825541129) (lf 7084369465202851627036) (lf 3825541129) (lf 3825541129)) (node (lf 53331750412305) (lf 860285395295158292) (lf 53331750412305) (lf 53331750412305)) (node (lf 991347) (lf 972858889278357524) (lf 991347) (lf 991347))) (node (node (lf 1155085) (lf 1134999476013858856) (lf 1155085) (lf 1155085)) (node (lf 499763) (lf 8855401018067335692328) (lf 499763) (lf 499763)) (node (lf 15101272279) (lf 1004423674591936554) (lf 15101272279) (lf 15101272279)) (node (lf 1153060608667254972) (lf 1062942977795899428) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 12416376981) (lf 963883583041880142) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150620029082) (lf 8855301948771138011194) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471083827036192) (lf 122610311200848) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3178789) (lf 1062940778772955174) (lf 3178789) (lf 3178789))) (node (node (lf 778273) (lf 1080956277062172688) (lf 778273) (lf 778273)) (node (lf 14430101703) (lf 1135030259721961556) (lf 14430101703) (lf 14430101703)) (node (lf 7315742763) (lf 8117396129536604045320) (lf 7315742763) (lf 7315742763)) (node (lf 3408215) (lf 990895278289190972) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 117658683621392) (lf 13221568645) (lf 13221568645)) (node (lf 8633913991695749628042) (lf 1008892084881096732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 981902380672499858) (lf 1004421474092253204) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896951) (lf 8707664924895688933396) (lf 7986896951) (lf 7986896951))) (node (node (lf 5301985295) (lf 837769597188259894) (lf 5301985295) (lf 5301985295)) (node (lf 93694038668630720082395158) (lf 8855274920576303972398) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 104576584825607806998102042) (lf 1004406083345154104) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1958111) (lf 1062950674377408548) (lf 1958111) (lf 1958111))) (node (node (lf 972878684649324680) (lf 131948912214051) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 139101174472891) (lf 9150512907644345892928) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876131) (lf 7231754255613330292744) (lf 1876131) (lf 1876131)) (node (lf 3359031) (lf 7231952437086679138354) (lf 3359031) (lf 3359031))) (node (node (lf 1564815) (lf 1116992771199516688) (lf 1564815) (lf 1564815)) (node (lf 118760544960648) (lf 9298240000213807661152) (lf 118760544960648) (lf 118760544960648)) (node (lf 1639371844329750628) (lf 7969903241739952013320) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3375457) (lf 8707809066472044118084) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13355901063) (lf 878301993364799516) (lf 13355901063) (lf 13355901063)) (node (lf 855780147877691534) (lf 6862972514117985091624) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5973385285) (lf 107758515421220) (lf 5973385285) (lf 5973385285)) (node (lf 17249018041) (lf 7748515297854340235284) (lf 17249018041) (lf 17249018041))) (node (node (lf 10134659219) (lf 927843788759089210) (lf 10134659219) (lf 10134659219)) (node (lf 66524816023607) (lf 8265123225404600696878) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 1004418178241675324) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249050817) (lf 972886377069330468) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698373275) (lf 1080983768276009050) (lf 14698373275) (lf 14698373275)) (node (lf 1581121) (lf 9298167925027583557696) (lf 1581121) (lf 1581121)) (node (lf 827429) (lf 846751500763168776) (lf 827429) (lf 827429)) (node (lf 3547567) (lf 972875381953134642) (lf 3547567) (lf 3547567))) (node (node (lf 352291) (lf 1135020364117164048) (lf 352291) (lf 352291)) (node (lf 13624713357) (lf 1004406080123928584) (lf 13624713357) (lf 13624713357)) (node (lf 2072813) (lf 846753699786424332) (lf 2072813) (lf 2072813)) (node (lf 3342701) (lf 8707836095766389784658) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 7084306414808068325404) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100948774286038799349235726) (lf 1004406080392364044) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248952557) (lf 972854491232206860) (lf 17248952557) (lf 17248952557))) (node (node (lf 5033271307) (lf 878304193193394216) (lf 5033271307) (lf 5033271307)) (node (lf 133603213631667) (lf 8855301938875533361192) (lf 133603213631667) (lf 133603213631667)) (node (lf 9076798002144061571270) (lf 1004400584578973734) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389501021) (lf 91264834125860) (lf 8389501021) (lf 8389501021))) (node (node (lf 5838659591) (lf 981891934036115520) (lf 5838659591) (lf 5838659591)) (node (lf 67623924883483) (lf 8265105215404137693238) (lf 67623924883483) (lf 67623924883483)) (node (lf 778327) (lf 1004423676470984774) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 828753596270444582) (lf 3244301) (lf 3244301))) (node (node (lf 103914386137229) (lf 85767544340496) (lf 103914386137229) (lf 103914386137229)) (node (lf 1459221260487139394) (lf 9150666037728258162766) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1974501) (lf 8117333079141820743688) (lf 1974501) (lf 1974501)) (node (lf 3457359) (lf 8117513249515194957880) (lf 3457359) (lf 3457359)))) (node (node (node (lf 872488965) (lf 100066497314832) (lf 872488965) (lf 872488965)) (node (lf 101166412513416) (lf 9150422815860589019164) (lf 101166412513416) (lf 101166412513416)) (node (lf 1513262256791076880) (lf 1004406080929234964) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1024121) (lf 747678907372978196) (lf 1024121) (lf 1024121))) (node (node (lf 1206980094371930116) (lf 837765199141748782) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 4094107669) (lf 9298140890235679752232) (lf 4094107669) (lf 4094107669)) (node (lf 16711885015) (lf 1004410480989077554) (lf 16711885015) (lf 16711885015)) (node (lf 2105595) (lf 891810587452260388) (lf 2105595) (lf 2105595))) (node (node (lf 10805747849) (lf 1080977171206242382) (lf 10805747849) (lf 10805747849)) (node (lf 4362575931) (lf 1008908577555513402) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564941984) (lf 990907373118521426) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3309861) (lf 801734197529428010) (lf 3309861) (lf 3309861))) (node (node (lf 86441664369572614215221262) (lf 837765192095219728) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14430036103) (lf 8265123247394833252438) (lf 14430036103) (lf 14430036103)) (node (lf 16846266603) (lf 846751502105542664) (lf 16846266603) (lf 16846266603)) (node (lf 3211609) (lf 8707836083671761879100) (lf 3211609) (lf 3211609)))) (node (node (node (lf 882786900221427845) (lf 123156241842192) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 15906349197) (lf 8265105201110486532124) (lf 15906349197) (lf 15906349197)) (node (lf 51133264076883) (lf 1062972117538930708) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130791) (lf 828743700665794580) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 927848737836482614) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 7896071250339426730030) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733373595) (lf 101161445752888) (lf 121510733373595) (lf 121510733373595)) (node (lf 8658067577) (lf 103359462211620) (lf 8658067577) (lf 8658067577))) (node (node (lf 1946378251) (lf 138549404860500) (lf 1946378251) (lf 1946378251)) (node (lf 16980123837) (lf 1008911876090396736) (lf 16980123837) (lf 16980123837)) (node (lf 1892515) (lf 6124985639985762959368) (lf 1892515) (lf 1892515)) (node (lf 3277113) (lf 8707691962986127622194) (lf 3277113) (lf 3277113))) (node (node (lf 6509830173) (lf 1080966172666970128) (lf 6509830173) (lf 6509830173)) (node (lf 12175256455500754599946) (lf 129755190755423) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 139104396091627) (lf 1062924286098538504) (lf 139104396091627) (lf 139104396091627)) (node (lf 3490145) (lf 972886377069412422) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9740061023700435124228) (lf 927848736091652124) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8781505959233624260750) (lf 8264925063722461151272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51132995510293) (lf 122609103093796) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389615707) (lf 7748524305053594992660) (lf 8389615707) (lf 8389615707))) (node (node (lf 12013723795) (lf 963877535123947578) (lf 12013723795) (lf 12013723795)) (node (lf 8120639529) (lf 9298167915131978907694) (lf 8120639529) (lf 8120639529)) (node (lf 53332555767837) (lf 909834889686761540) (lf 53332555767837) (lf 53332555767837)) (node (lf 17248952513) (lf 1062960569982205988) (lf 17248952513) (lf 17248952513))) (node (node (lf 51129237020685) (lf 1135026965952036954) (lf 51129237020685) (lf 51129237020685)) (node (lf 141300197728441) (lf 963883575726997582) (lf 141300197728441) (lf 141300197728441)) (node (lf 15906676933) (lf 74772159692808) (lf 15906676933) (lf 15906676933)) (node (lf 3260741) (lf 7969840217733447778360) (lf 3260741) (lf 3260741))) (node (node (lf 2751766533) (lf 131948912214032) (lf 2751766533) (lf 2751766533)) (node (lf 15906611397) (lf 909801897895477256) (lf 15906611397) (lf 15906611397)) (node (lf 7449731119) (lf 765688907835981836) (lf 7449731119) (lf 7449731119)) (lf 3482023)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 8855193845887406506012) (lf 2751782949) (lf 2751782949)) (node (lf 113813078204559) (lf 945832893937762316) (lf 113813078204559) (lf 113813078204559)) (node (lf 942131) (lf 765693303332306964) (lf 942131) (lf 942131))) (node (node (lf 11476770955) (lf 927848736896958504) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322978) (lf 8265069178910537269288) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 1004411579695415334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 801734195516096548) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1499287) (lf 1080971125838446656) (lf 1499287) (lf 1499287)) (node (lf 103916399648939) (lf 8855446061760190873654) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 990902981514461258) (lf 1827031) (lf 1827031)) (node (lf 3375389) (lf 882796791798988838) (lf 3375389) (lf 3375389))) (node (node (lf 6936696433977169445004) (lf 783718697226534928) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 1080981565829988436) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712081577) (lf 8707664918298619166728) (lf 16712081577) (lf 16712081577)) (node (lf 3244369) (lf 882808886426894396) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1409392645) (lf 105557411520528) (lf 1409392645) (lf 1409392645)) (node (lf 10994736881380117200906) (lf 8855301932278463594524) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618231379) (lf 1004411578487455764) (lf 50033618231379) (lf 50033618231379)) (node (lf 1024101) (lf 6789167512429386874900) (lf 1024101) (lf 1024101))) (node (node (lf 10537246853) (lf 107214061338670) (lf 10537246853) (lf 10537246853)) (node (lf 466965) (lf 9150666016837537234984) (lf 466965) (lf 466965)) (node (lf 2040025) (lf 97862910869554) (lf 2040025) (lf 2040025)) (node (lf 2105535) (lf 1062947375842476068) (lf 2105535) (lf 2105535))) (node (node (lf 14563844233) (lf 1135020368882270286) (lf 14563844233) (lf 14563844233)) (node (lf 8389107771) (lf 9150566947541339553850) (lf 8389107771) (lf 8389107771)) (node (lf 876647) (lf 990910671653404760) (lf 876647) (lf 876647)) (node (lf 3309863) (lf 8117414162626811232298) (lf 3309863) (lf 3309863))) (node (node (lf 1564833) (lf 1008901980485435408) (lf 1564833) (lf 1564833)) (node (lf 1630405) (lf 9150593984532266614870) (lf 1630405) (lf 1630405)) (node (lf 16040943787) (lf 8707709954294892953608) (lf 16040943787) (lf 16040943787)) (node (lf 3391835) (lf 8707755023276515573828) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4765048839) (lf 136350381572112) (lf 4765048839) (lf 4765048839)) (node (lf 129754989936780) (lf 9298140883638609985564) (lf 129754989936780) (lf 129754989936780)) (node (lf 51132995625029) (lf 122606955348004) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880247) (lf 7231970434992514236436) (lf 16577880247) (lf 16577880247))) (node (node (lf 44531361882121) (lf 1008913531129298998) (lf 44531361882121) (lf 44531361882121)) (node (lf 9076653869361651925158) (lf 9298023799943902789678) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1062972119954849848) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034801) (lf 891820483057057828) (lf 8658034801) (lf 8658034801))) (node (node (lf 10537361555) (lf 1008923977362178134) (lf 10537361555) (lf 10537361555)) (node (lf 532543) (lf 8265105220901695832128) (lf 532543) (lf 532543)) (node (lf 1990851) (lf 7231790284410349322248) (lf 1990851) (lf 1990851)) (node (lf 3506491) (lf 8117414167024857743410) (lf 3506491) (lf 3506491))) (node (node (lf 1319069) (lf 981890277923356688) (lf 1319069) (lf 1319069)) (node (lf 15772278987) (lf 105012487553032) (lf 15772278987) (lf 15772278987)) (node (lf 1941739) (lf 8707854069482969071624) (lf 1941739) (lf 1941739)) (node (lf 3228003) (lf 972888576092667978) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1188972292932182022) (lf 963877533110681628) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 4362461201) (lf 6863008542915004121128) (lf 4362461201) (lf 4362461201)) (node (lf 1761367) (lf 14965932068) (lf 1761367) (lf 1761367)) (node (lf 16980599027) (lf 972858889278717972) (lf 16980599027) (lf 16980599027))) (node (node (lf 14161436819) (lf 1008913531397734458) (lf 14161436819) (lf 14161436819)) (node (lf 12953526455) (lf 864791189650931766) (lf 12953526455) (lf 12953526455)) (node (lf 15101305051) (lf 1004418178778546244) (lf 15101305051) (lf 15101305051)) (node (lf 3187075) (lf 129749620490276) (lf 3187075) (lf 3187075))) (node (node (lf 85837127663781805736280076) (lf 1117015865977405536) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1153027620231151776) (lf 1117005965339295822) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2023655) (lf 6567788562548890320904) (lf 2023655) (lf 2023655)) (node (lf 3211591) (lf 7748515317645549535288) (lf 3211591) (lf 3211591))) (node (node (lf 30239724216359) (lf 1080981565829988368) (lf 30239724216359) (lf 30239724216359)) (node (lf 129757137682628) (lf 972852292208812040) (lf 129757137682628) (lf 129757137682628)) (node (lf 16175194287) (lf 7305739392490930634764) (lf 16175194287) (lf 16175194287)) (lf 3375481)))) (node (node (node (node (lf 1335431) (lf 13086916643) (lf 1335431) (lf 1335431)) (node (lf 31338833174537) (lf 783712102706954268) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 81370236092436) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846315731) (lf 882786895388770324) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 981891932425502760) (lf 11476885643) (lf 11476885643)) (node (lf 3825623077) (lf 1080956277062533160) (lf 3825623077) (lf 3825623077)) (node (lf 66526963769431) (lf 1062972118746890278) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606910172) (lf 909820588183601188) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12282159239) (lf 1135014321366990912) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393243) (lf 9298276005921082507318) (lf 138001394393243) (lf 138001394393243)) (node (lf 106390194929471084095537232) (lf 115455096930384) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3359007) (lf 7969885243834116915238) (lf 3359007) (lf 3359007))) (node (node (lf 8117414155484147122316) (lf 927833887449874448) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 56630687948871) (lf 1117012562409111636) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 7453313342881852227592) (lf 1925227) (lf 1925227)) (node (lf 3227987) (lf 7969885255928744820796) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4630683653) (lf 113260637044752) (lf 4630683653) (lf 4630683653)) (node (lf 12550758539) (lf 8855364982673246896156) (lf 12550758539) (lf 12550758539)) (node (lf 120410953375891) (lf 945860935041040404) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147507) (lf 7231925398996240449556) (lf 8121147507) (lf 8121147507))) (node (node (lf 1171471) (lf 1080971124630487086) (lf 1171471) (lf 1171471)) (node (lf 11363464596172407341076) (lf 8855256906177794457646) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 51133398212635) (lf 1004421476105519154) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056383) (lf 909828284765110308) (lf 2056383) (lf 2056383))) (node (node (lf 14564139145) (lf 119857706909780) (lf 14564139145) (lf 14564139145)) (node (lf 68723839311901) (lf 9298276008120105762874) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892581) (lf 630578717038575624) (lf 1892581) (lf 1892581)) (node (lf 3326251) (lf 972870983906623530) (lf 3326251) (lf 3326251))) (node (node (lf 1826971) (lf 864791188308672528) (lf 1826971) (lf 1826971)) (node (lf 1777861) (lf 9150593986731289870426) (lf 1777861) (lf 1777861)) (node (lf 1941613) (lf 8117450172732132589576) (lf 1941613) (lf 1941613)) (node (lf 3244381) (lf 990899676335702084) (lf 3244381) (lf 3244381)))) (node (node (node (lf 13355786375) (lf 756694358065217564) (lf 13355786375) (lf 13355786375)) (node (lf 91277957943849737030778894) (lf 9150666010240467468316) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 5704933397) (lf 122607894986788) (lf 5704933397) (lf 5704933397)) (node (lf 2039929) (lf 8117414150532183326740) (lf 2039929) (lf 2039929))) (node (node (lf 5570207763) (lf 1135007172595253302) (lf 5570207763) (lf 5570207763)) (node (lf 1515577) (lf 1116988373153251374) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1004411581171810364) (lf 1810525) (lf 1810525)) (node (lf 8657838145) (lf 972885277557686308) (lf 8657838145) (lf 8657838145))) (node (node (lf 12550627475) (lf 1135024764781297750) (lf 12550627475) (lf 12550627475)) (node (lf 1581247) (lf 9150566950839874437184) (lf 1581247) (lf 1581247)) (node (lf 893029) (lf 8707529810309797806088) (lf 893029) (lf 893029)) (node (lf 3408193) (lf 8707746006181656166450) (lf 3408193) (lf 3408193))) (node (node (lf 1843361) (lf 1135012667535654928) (lf 1843361) (lf 1843361)) (node (lf 129207314800843) (lf 1004400582565707784) (lf 129207314800843) (lf 129207314800843)) (node (lf 16980517101) (lf 666609716033650700) (lf 16980517101) (lf 16980517101)) (node (lf 3195245) (lf 990907372917112912) (lf 3195245) (lf 3195245)))) (node (node (node (lf 11342520455) (lf 1080953531236483100) (lf 11342520455) (lf 11342520455)) (node (lf 7583834153) (lf 7084387486198430908456) (lf 7583834153) (lf 7583834153)) (node (lf 47834326425623) (lf 118753631862820) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846315739) (lf 8117513229723985657876) (lf 16846315739) (lf 16846315739))) (node (node (lf 46731190509587) (lf 1135009371618508858) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953526441) (lf 9150449851752004452406) (lf 12953526441) (lf 12953526441)) (node (lf 16980386013) (lf 1004423676336767044) (lf 16980386013) (lf 16980386013)) (node (lf 3318163) (lf 990910671452045348) (lf 3318163) (lf 3318163))) (node (node (lf 103914386186389) (lf 1117024662070427760) (lf 103914386186389) (lf 103914386186389)) (node (lf 581699) (lf 9150548944137946316878) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 7969741112153366380552) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 891813886658396216) (lf 3342663) (lf 3342663))) (node (node (lf 96218610196615) (lf 1080987063388209168) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970471896088716) (lf 1004423672310235144) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16040911023) (lf 846753701128798220) (lf 16040911023) (lf 16040911023)) (lf 3539321))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 1135043453861691408) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028331806791) (lf 122604942032908) (lf 61028331806791) (lf 61028331806791)) (node (lf 7584194641) (lf 8117450174931155845132) (lf 7584194641) (lf 7584194641))) (node (node (lf 1006739467) (lf 783718705078321192) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 7896071247040891846696) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 129749620613156) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9298289549712696230074) (lf 846767993437601828) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 85771907383428) (lf 107215269298240) (lf 85771907383428) (lf 85771907383428)) (node (lf 1531963) (lf 1080963973643927606) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 122608834707526) (lf 1826911) (lf 1826911)) (node (lf 3326217) (lf 801731998506172454) (lf 3326217) (lf 3326217))) (node (node (lf 121506840682645) (lf 783712100156669968) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 8855446074954330406990) (lf 1663171) (lf 1663171)) (node (lf 2040039) (lf 7453250292487068925960) (lf 2040039) (lf 2040039)) (node (lf 3293515) (lf 972878680488017976) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 92369915805712) (lf 1597587) (lf 1597587)) (node (lf 12416524455) (lf 7084387479601361141788) (lf 12416524455) (lf 12416524455)) (node (lf 62127843434513) (lf 1004400583371014164) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389550165) (lf 1062930883167944724) (lf 8389550165) (lf 8389550165))) (node (node (lf 1206973497100812292) (lf 1135014319756378152) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3422855189) (lf 9150548923247225389096) (lf 3422855189) (lf 3422855189)) (node (lf 15101272279) (lf 1004403883919212594) (lf 15101272279) (lf 15101272279)) (node (lf 1056891) (lf 828760191729549348) (lf 1056891) (lf 1056891))) (node (node (lf 14563860629) (lf 981897979403911246) (lf 14563860629) (lf 14563860629)) (node (lf 9224227824150619963546) (lf 9150449853951027707962) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564942040) (lf 129749620613200) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195173) (lf 8117513239619590307878) (lf 3195173) (lf 3195173))) (node (node (lf 221207) (lf 1116985074618007568) (lf 221207) (lf 221207)) (node (lf 15503843527) (lf 1117024657037197396) (lf 15503843527) (lf 15503843527)) (node (lf 8255266891) (lf 8707691939896383438856) (lf 8255266891) (lf 8255266891)) (node (lf 3424599) (lf 1062952873400860732) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 117660831105040) (lf 10000375941) (lf 10000375941)) (node (lf 12684976269) (lf 1080949679992766492) (lf 12684976269) (lf 12684976269)) (node (lf 1089988771729391762) (lf 990873288258060308) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986798647) (lf 6936804515414115024916) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222795) (lf 864791194952532022) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 9150422825756193669166) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510733439179) (lf 882810542673657912) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 882808885621522468) (lf 1958079) (lf 1958079))) (node (node (lf 972878685320429704) (lf 131952334995540) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12685107357) (lf 9298086860234290741312) (lf 12685107357) (lf 12685107357)) (node (lf 1925351) (lf 630578719991365640) (lf 1925351) (lf 1925351)) (node (lf 3424567) (lf 828760193340211250) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 864793387331960848) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1663051) (lf 9298276029010826690656) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868458) (lf 945830694042075144) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3408225) (lf 8117540277710028996676) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13356032135) (lf 837759151358033948) (lf 13356032135) (lf 13356032135)) (node (lf 1071961176664260774) (lf 7084333443002902364200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 48933972254741) (lf 122608700391460) (lf 48933972254741) (lf 48933972254741)) (node (lf 16711884985) (lf 7969876226739257507860) (lf 16711884985) (lf 16711884985))) (node (node (lf 10403094675) (lf 102265520816186) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 9298140893534214635566) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 1004421476776607804) (lf 51133398294557) (lf 51133398294557)) (node (lf 17249018081) (lf 1062958370958917668) (lf 17249018081) (lf 17249018081))) (node (node (lf 8043618171440365453450) (lf 1080983770423492698) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4362575929) (lf 9150666030031676768320) (lf 4362575929) (lf 4362575929)) (node (lf 6778560549) (lf 882780298319003656) (lf 6778560549) (lf 6778560549)) (node (lf 3178821) (lf 8117540267814424346674) (lf 3178821) (lf 3178821))) (node (node (lf 1368227) (lf 117653516222480) (lf 1368227) (lf 1368227)) (node (lf 15906611403) (lf 882810539452432392) (lf 15906611403) (lf 15906611403)) (node (lf 1957999) (lf 76971182948364) (lf 1957999) (lf 1957999)) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 1106053) (lf 1106053)) (node (lf 8486322021408760414342) (lf 756690504942682140) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 100949364644900102929465358) (lf 882810539720867852) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140753663541484) (lf 990868890010124300) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5033517067) (lf 864783498371137576) (lf 5033517067) (lf 5033517067)) (node (lf 133602945163411) (lf 9150449844055423057960) (lf 133602945163411) (lf 133602945163411)) (node (lf 8191327264458147414166) (lf 1004403883113906214) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389500989) (lf 972868784883023908) (lf 8389500989) (lf 8389500989))) (node (node (lf 5838921751) (lf 1008911880586788928) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 8855401025763917086774) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 778319) (lf 1062958370959122502) (lf 778319) (lf 778319)) (node (lf 3293453) (lf 7969822193439333613606) (lf 3293453) (lf 3293453))) (node (node (lf 121506572181645) (lf 1008892084880637968) (lf 121506572181645) (lf 121506572181645)) (node (lf 1459212463387459588) (lf 9298239990318203011150) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2040037) (lf 6789203534629336137736) (lf 2040037) (lf 2040037)) (node (lf 3490127) (lf 8707809059874974351416) (lf 3490127) (lf 3490127)))) (node (node (node (lf 1409359877) (lf 107214597963792) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 9297996768450533867548) (lf 1400875) (lf 1400875)) (node (lf 1513271052884099088) (lf 882810540257738772) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 8121000021) (lf 7748380189865518874644) (lf 8121000021) (lf 8121000021))) (node (node (lf 10537246859) (lf 864786796906020910) (lf 10537246859) (lf 10537246859)) (node (lf 499769) (lf 8855446054063609479208) (lf 499769) (lf 499769)) (node (lf 16711950553) (lf 1004411580500721714) (lf 16711950553) (lf 16711950553)) (node (lf 2105591) (lf 97861903990820) (lf 2105591) (lf 2105591))) (node (node (lf 12416458901) (lf 1080977173353726030) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026781) (lf 1080966172667183162) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564909216) (lf 1004423677276291154) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3326245) (lf 828755795293700138) (lf 3326245) (lf 3326245))) (node (node (lf 1319067) (lf 864786790262095888) (lf 1319067) (lf 1319067)) (node (lf 127008023109831) (lf 9150566962934502342742) (lf 127008023109831) (lf 127008023109831)) (node (lf 15906726091) (lf 7748479262460251439112) (lf 15906726091) (lf 15906726091)) (node (lf 3277145) (lf 7453376426261984362564) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1105927) (lf 123158389325840) (lf 1105927) (lf 1105927)) (node (lf 12617859212) (lf 9150548916650155622428) (lf 12617859212) (lf 12617859212)) (node (lf 48933972369477) (lf 105014500835364) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130775) (lf 7748461254658811691028) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 100066497560630) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 8265006131814288850990) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003407855819) (lf 122607895183416) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 972880879511109668) (lf 8658067569) (lf 8658067569))) (node (node (lf 3959660571) (lf 138551552344148) (lf 3959660571) (lf 3959660571)) (node (lf 139101174472861) (lf 1080969471202066496) (lf 139101174472861) (lf 139101174472861)) (node (lf 1990891) (lf 6567707497755597504520) (lf 1990891) (lf 1990891)) (node (lf 3359035) (lf 7231970451485188653106) (lf 3359035) (lf 3359035))) (node (node (lf 4362346513) (lf 927847081589604368) (lf 4362346513) (lf 4362346513)) (node (lf 12175328513094792527882) (lf 860264503768612872) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177963) (lf 7969939270536971042824) (lf 16175177963) (lf 16175177963)) (node (lf 3514795) (lf 990900775847329862) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1188959098322862084) (lf 89620667334684) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 4362461225) (lf 8855220874082240544808) (lf 4362461225) (lf 4362461225)) (node (lf 6241820693) (lf 5369225252) (lf 6241820693) (lf 6241820693)) (node (lf 8389615675) (lf 909808493958610964) (lf 8389615675) (lf 8389615675))) (node (node (lf 14161207443) (lf 981886984287633466) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023593) (lf 9150666020136072118318) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057693) (lf 909834883244310596) (lf 68725987057693) (lf 68725987057693)) (node (lf 17248821441) (lf 115454224498724) (lf 17248821441) (lf 17248821441))) (node (node (lf 85835946946058649289785356) (lf 1080987066810892384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 869299194305118368) (lf 981897974504915022) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798663) (lf 972852292208590856) (lf 7986798663) (lf 7986798663)) (node (lf 3293509) (lf 8117414170323392626744) (lf 3293509) (lf 3293509))) (node (node (lf 6778331173) (lf 136347495596048) (lf 6778331173) (lf 6778331173)) (node (lf 14832672909) (lf 74773166686216) (lf 14832672909) (lf 14832672909)) (node (lf 16175194347) (lf 6789203536828359393292) (lf 16175194347) (lf 16175194347)) (lf 3277173)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 22542605918217) (lf 9150341751067296202780) (lf 22542605918217) (lf 22542605918217)) (node (lf 131405532684431) (lf 972854491702034444) (lf 131405532684431) (lf 131405532684431)) (node (lf 7718199347) (lf 801722100888141844) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 107213658685480) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177395601554) (lf 8855364989270316662824) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1777753) (lf 1004418176765280294) (lf 1777753) (lf 1777753)) (node (lf 139105067049149) (lf 828755793682972708) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1761431) (lf 1116998271643877440) (lf 1761431) (lf 1761431)) (node (lf 103916399648923) (lf 9150593966940080570422) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 990902975072010314) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 7748515307749944885286) (lf 3391773) (lf 3391773))) (node (node (lf 8117288054694580748428) (lf 819747494782369808) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1876165) (lf 1135024762163740756) (lf 1876165) (lf 1876165)) (node (lf 1974441) (lf 6936804508817045258248) (lf 1974441) (lf 1974441)) (node (lf 3293521) (lf 7969876248729490063420) (lf 3293521) (lf 3293521)))) (node (node (node (lf 2483134469) (lf 105564055535632) (lf 2483134469) (lf 2483134469)) (node (lf 12550791339) (lf 9150449837458353291292) (lf 12550791339) (lf 12550791339)) (node (lf 102158438020456222141603906) (lf 1004413777510744084) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1024085) (lf 765693305882492948) (lf 1024085) (lf 1024085))) (node (node (lf 10537246853) (lf 963877534318641198) (lf 10537246853) (lf 10537246853)) (node (lf 499749) (lf 9298239969427482083368) (lf 499749) (lf 499749)) (node (lf 1794139) (lf 122607492530226) (lf 1794139) (lf 1794139)) (node (lf 2056439) (lf 846777889042399268) (lf 2056439) (lf 2056439))) (node (node (lf 14564139157) (lf 117653516222499) (lf 14564139157) (lf 14564139157)) (node (lf 68723570860061) (lf 9150593969139103825978) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 1004423677678944344) (lf 942187) (lf 942187)) (node (lf 3162411) (lf 7305793452179133595690) (lf 3162411) (lf 3162411))) (node (node (lf 1826977) (lf 1080959575597105168) (lf 1826977) (lf 1826977)) (node (lf 13356277897) (lf 9298167937122211463254) (lf 13356277897) (lf 13356277897)) (node (lf 16846250155) (lf 882780299124572168) (lf 16846250155) (lf 16846250155)) (node (lf 3490139) (lf 8707773037675025088580) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9597689991) (lf 136352529055760) (lf 9597689991) (lf 9597689991)) (node (lf 15839232140) (lf 8855446047466539712540) (lf 15839232140) (lf 15839232140)) (node (lf 6241820755) (lf 105015306240036) (lf 6241820755) (lf 6241820755)) (node (lf 16577781975) (lf 7453331363877431509012) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 1080963977066709046) (lf 5435957261) (lf 5435957261)) (node (lf 9076653869361651925142) (lf 8855364992568851546158) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 882810542942093372) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8658034785) (lf 909834881834975268) (lf 8658034785) (lf 8658034785))) (node (node (lf 10537361547) (lf 1080981569252753494) (lf 10537361547) (lf 10537361547)) (node (lf 516155) (lf 8855401031261475225664) (lf 516155) (lf 516155)) (node (lf 1990819) (lf 666607517010395144) (lf 1990819) (lf 1990819)) (node (lf 3522875) (lf 882803388868755506) (lf 3522875) (lf 3522875))) (node (node (lf 12953329821) (lf 1008911876090232848) (lf 12953329821) (lf 12953329821)) (node (lf 13893197963) (lf 74773166325768) (lf 13893197963) (lf 13893197963)) (node (lf 139104396091621) (lf 6789068428839538032652) (lf 139104396091621) (lf 139104396091621)) (node (lf 3309923) (lf 1062960569982255178) (lf 3309923) (lf 3309923)))) (node (node (node (lf 1188972292932182020) (lf 981874339434151964) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 7583834159) (lf 7084369471799921393704) (lf 7583834159) (lf 7583834159)) (node (lf 48934106587207) (lf 115461539381284) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980599019) (lf 990873288056635412) (lf 16980599019) (lf 16980599019))) (node (node (lf 7748434236364146507923) (lf 1080966176089964602) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639145) (lf 7896071254737473241142) (lf 12416639145) (lf 12416639145)) (node (lf 139103322218715) (lf 972885278027612228) (lf 139103322218715) (lf 139103322218715)) (node (lf 3219847) (lf 972892974139195428) (lf 3219847) (lf 3219847))) (node (node (lf 85837127663780156267462668) (lf 1135030262339436640) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1153027620231119008) (lf 1135020364117213262) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892551) (lf 6789149491433807593480) (lf 1892551) (lf 1892551)) (node (lf 3227975) (lf 7969876246530466807864) (lf 3227975) (lf 3227975))) (node (node (lf 88858040197222780681601030) (lf 1117010363385823248) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120959836651660) (lf 972852292678778888) (lf 120959836651660) (lf 120959836651660)) (node (lf 16040943823) (lf 828739302619283468) (lf 16040943823) (lf 16040943823)) (lf 3424633)))) (node (node (node (node (lf 1597575) (lf 117658683621443) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 8855220867485170778140) (lf 3825541157) (lf 3825541157)) (node (lf 1071978770998018190) (lf 122605478903828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 891794094777729044) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 1008898686447255592) (lf 13624369291) (lf 13624369291)) (node (lf 466995) (lf 1116985074618368040) (lf 466995) (lf 466995)) (node (lf 66526963769429) (lf 882810541734133802) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153060609606910140) (lf 93463857414180) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 14429642887) (lf 113260637093966) (lf 14429642887) (lf 14429642887)) (node (lf 102816351084699) (lf 7600923351756606799930) (lf 102816351084699) (lf 102816351084699)) (node (lf 106389051217826615441096736) (lf 122609640030288) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3440927) (lf 8707755006783841157158) (lf 3440927) (lf 3440927))) (node (node (lf 8117414157133615890572) (lf 92364614205456) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027664488512300269574) (lf 1135026961187029076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7449976939) (lf 828737103596027912) (lf 7449976939) (lf 7449976939)) (node (lf 3277139) (lf 909830484191166524) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 113262784528400) (lf 4630814725) (lf 4630814725)) (node (lf 15772115115) (lf 9298086840443081441308) (lf 15772115115) (lf 15772115115)) (node (lf 133605092909203) (lf 945837291984273428) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147495) (lf 7305712375291212873748) (lf 8121147495) (lf 8121147495))) (node (node (lf 3154255887) (lf 1116988376039227438) (lf 3154255887) (lf 3154255887)) (node (lf 1499191) (lf 7084387489496965791790) (lf 1499191) (lf 1499191)) (node (lf 104575551798932480008470554) (lf 990896933328093234) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023663) (lf 101160438923300) (lf 2023663) (lf 2023663))) (node (node (lf 828750302433935496) (lf 119859854393428) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 8389107741) (lf 927847081992372288) (lf 8389107741) (lf 8389107741)) (node (lf 1925349) (lf 6567671468958578475016) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 990885382684540970) (lf 3359023) (lf 3359023))) (node (node (lf 1237135) (lf 963870381587218448) (lf 1237135) (lf 1237135)) (node (lf 14564237449) (lf 9298167939321234718810) (lf 14564237449) (lf 14564237449)) (node (lf 68727060930661) (lf 8707745983091911983112) (lf 68727060930661) (lf 68727060930661)) (node (lf 3277149) (lf 1062957271447371844) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208351879) (lf 878294296783290396) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 9298239962830412316700) (lf 96218744414351) (lf 96218744414351)) (node (lf 51133264076869) (lf 105015977410596) (lf 51133264076869) (lf 51133264076869)) (node (lf 8120901689) (lf 8707709960891962720276) (lf 8120901689) (lf 8120901689))) (node (node (lf 5570224147) (lf 1135014320695902262) (lf 5570224147) (lf 5570224147)) (node (lf 4362543159) (lf 1135002771931168814) (lf 4362543159) (lf 4362543159)) (node (lf 53332555817045) (lf 105015977574460) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050873) (lf 990899676335603748) (lf 17249050873) (lf 17249050873))) (node (node (lf 14698111123) (lf 1135024766928781398) (lf 14698111123) (lf 14698111123)) (node (lf 1564859) (lf 9298140903429819285568) (lf 1564859) (lf 1564859)) (node (lf 7315693637) (lf 747672307484622856) (lf 7315693637) (lf 7315693637)) (node (lf 3440961) (lf 891810588123512882) (lf 3440961) (lf 3440961))) (node (node (lf 15101075617) (lf 113255335444496) (lf 15101075617) (lf 15101075617)) (node (lf 8634058124478159274122) (lf 860288693024784392) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974509) (lf 7748299120674179547148) (lf 1974509) (lf 1974509)) (node (lf 3244397) (lf 1062968266563715152) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1122437) (lf 1080971123422527516) (lf 1122437) (lf 1122437)) (node (lf 7583637521) (lf 8855274917277769089064) (lf 7583637521) (lf 7583637521)) (node (lf 65426780905495) (lf 122610042732580) (lf 65426780905495) (lf 65426780905495)) (node (lf 16846315707) (lf 8117540251321749930004) (lf 16846315707) (lf 16846315707))) (node (node (lf 1946329093) (lf 1135014320964337722) (lf 1946329093) (lf 1946329093)) (node (lf 136902151184553) (lf 9298023804341949300790) (lf 136902151184553) (lf 136902151184553)) (node (lf 15101304989) (lf 1062957277017636932) (lf 15101304989) (lf 15101304989)) (node (lf 3178761) (lf 1062968266563715108) (lf 3178761) (lf 3178761))) (node (node (lf 121506572230805) (lf 1135039058432458864) (lf 121506572230805) (lf 121506572230805)) (node (lf 614467) (lf 9298122896727891165262) (lf 614467) (lf 614467)) (node (lf 16577781927) (lf 8117315064743311228936) (lf 16577781927) (lf 16577781927)) (node (lf 3162443) (lf 7969885253729721565240) (lf 3162443) (lf 3162443))) (node (node (lf 127005338443943) (lf 1117015860944044048) (lf 127005338443943) (lf 127005338443943)) (node (lf 129757137633420) (lf 1062954524547579912) (lf 129757137633420) (lf 129757137633420)) (node (lf 16040714415) (lf 8117414146134136815628) (lf 16040714415) (lf 16040714415)) (lf 3187075))))) (node (node (node (node (node (lf 548869) (lf 3506557) (lf 548869) (lf 548869)) (node (lf 6715398561535624495238) (lf 6420223628153316507676) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 61028197556295) (lf 860285394758287372) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242064) (lf 909804095912099852) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1812045835) (lf 819747502097350696) (lf 1812045835) (lf 1812045835)) (node (lf 3691405331) (lf 8043645199630836695080) (lf 3691405331) (lf 3691405331)) (node (lf 119311441748167) (lf 129757338239012) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 882796790993436708) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 963877535526600768) (lf 1237015) (lf 1237015)) (node (lf 32439015923739) (lf 1116992771199762486) (lf 32439015923739) (lf 32439015923739)) (node (lf 794719) (lf 972886377539240006) (lf 794719) (lf 794719)) (node (lf 3178765) (lf 6936804525309719674918) (lf 3178765) (lf 3178765))) (node (node (lf 121506840682637) (lf 864776894657298448) (lf 121506840682637) (lf 121506840682637)) (node (lf 1728707) (lf 9150593980134220103758) (lf 1728707) (lf 1728707)) (node (lf 1892521) (lf 765686708812726280) (lf 1892521) (lf 1892521)) (node (lf 3342667) (lf 1062950674377605176) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 95668450738192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342766217) (lf 8264979100320919928860) (lf 11342766217) (lf 11342766217)) (node (lf 62128917192721) (lf 828743699524943892) (lf 62128917192721) (lf 62128917192721)) (node (lf 1024115) (lf 6936723450620822208532) (lf 1024115) (lf 1024115))) (node (node (lf 1206980094371930122) (lf 819750800632234030) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 417829) (lf 9298122875837170237480) (lf 417829) (lf 417829)) (node (lf 16711885015) (lf 882810542271004722) (lf 16711885015) (lf 16711885015)) (node (lf 1007735) (lf 846774590507466788) (lf 1007735) (lf 1007735))) (node (node (lf 12416376969) (lf 1008919577168183374) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 9298023806540972556346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714764448) (lf 972892974609006674) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227941) (lf 8707836071577133973542) (lf 3227941) (lf 3227941))) (node (node (lf 188431) (lf 1134999473395925008) (lf 188431) (lf 188431)) (node (lf 13893165191) (lf 1135039055815114836) (lf 13893165191) (lf 13893165191)) (node (lf 7181262891) (lf 7231970428395444469768) (lf 7181262891) (lf 7181262891)) (node (lf 3490135) (lf 7969939299124273365052) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 119857706909712) (lf 13221601413) (lf 13221601413)) (node (lf 15906349227) (lf 1116978477548601372) (lf 15906349227) (lf 15906349227)) (node (lf 1089990970752647314) (lf 1004423673115541524) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986667575) (lf 7231952420594004721684) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 878307492667850806) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 9297996778346138517550) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003542139091) (lf 1004411580903374904) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 891816085010481188) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 972878685320413320) (lf 131954482479188) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16980091067) (lf 963875879145603136) (lf 16980091067) (lf 16980091067)) (node (lf 1990887) (lf 7969624018563054534664) (lf 1990887) (lf 1990887)) (node (lf 3506487) (lf 7969822200036403380274) (lf 3506487) (lf 3506487))) (node (node (lf 2214830097) (lf 102260219002896) (lf 2214830097) (lf 2214830097)) (node (lf 50033081278475) (lf 9298276037806919712880) (lf 50033081278475) (lf 50033081278475)) (node (lf 1639378441399517284) (lf 972852292208951304) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3440993) (lf 8707836088069808390212) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7305658333200028598407) (lf 864780749122306076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664260750) (lf 7600842277067709333544) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 5973385237) (lf 122608834625572) (lf 5973385237) (lf 5973385237)) (node (lf 1153058410315055288) (lf 8117450179329202356244) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12013707411) (lf 107214866645050) (lf 12013707411) (lf 12013707411)) (node (lf 4362543145) (lf 8855446057362144362542) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 891820491177246788) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249018049) (lf 111056043720740) (lf 17249018049) (lf 17249018049))) (node (node (lf 1286173) (lf 1117012567442522202) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 9298239982621621616704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1941733) (lf 891787497707962376) (lf 1941733) (lf 1941733)) (node (lf 3195205) (lf 7231970454783723536440) (lf 3195205) (lf 3195205))) (node (node (lf 1400995) (lf 119852807913488) (lf 1400995) (lf 1400995)) (node (lf 14832722061) (lf 1004410478170505224) (lf 14832722061) (lf 14832722061)) (node (lf 7584211023) (lf 972854491231846412) (lf 7584211023) (lf 7584211023)) (lf 3375473)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 8486322024707295297670) (lf 8043537106642709839900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100949364644900102929432590) (lf 882782499154460684) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1990771) (lf 7969939272735994298380) (lf 1990771) (lf 1990771))) (node (node (lf 9597722763) (lf 878307491728326696) (lf 9597722763) (lf 9597722763)) (node (lf 133603213598867) (lf 9298023796645367906344) (lf 133603213598867) (lf 133603213598867)) (node (lf 9076798002144061571222) (lf 1004406082137194534) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389369917) (lf 990883183660941348) (lf 8389369917) (lf 8389369917))) (node (node (lf 1237139) (lf 1008913531800387648) (lf 1237139) (lf 1237139)) (node (lf 94905178124558541550665754) (lf 8265123229802647207990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843423) (lf 111057050402890) (lf 1843423) (lf 1843423)) (node (lf 3326221) (lf 846767994779959334) (lf 3326221) (lf 3326221))) (node (node (lf 121508719730837) (lf 1080949679992307728) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 981902372551442516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876137) (lf 7231925392399170682888) (lf 1876137) (lf 1876137)) (node (lf 3178833) (lf 8707836081472738623544) (lf 3178833) (lf 3178833)))) (node (node (node (lf 2483101701) (lf 102265520603152) (lf 2483101701) (lf 2483101701)) (node (lf 10994736881380318601250) (lf 864776895999770652) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513271053890756624) (lf 882786897200971796) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 991333) (lf 7969741118750436147220) (lf 991333) (lf 991333))) (node (node (lf 10537246859) (lf 878307492130979886) (lf 10537246859) (lf 10537246859)) (node (lf 3825508373) (lf 9150593959243499175976) (lf 3825508373) (lf 3825508373)) (node (lf 1843417) (lf 909832140035276850) (lf 1843417) (lf 1843417)) (node (lf 2105583) (lf 972875381952888868) (lf 2105583) (lf 2105583))) (node (node (lf 14563942549) (lf 1117005970372755534) (lf 14563942549) (lf 14563942549)) (node (lf 68723839311931) (lf 1135009369000935482) (lf 68723839311931) (lf 68723839311931)) (node (lf 843877) (lf 1062964968028889170) (lf 843877) (lf 843877)) (node (lf 3162407) (lf 7969822195638356869162) (lf 3162407) (lf 3162407))) (node (node (lf 1319063) (lf 95663149137936) (lf 1319063) (lf 1319063)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 7969840191345168711688) (lf 15906726059) (lf 15906726059)) (node (lf 3293529) (lf 891820483728162884) (lf 3293529) (lf 3293529)))) (node (node (node (lf 2617319431) (lf 131952334995472) (lf 2617319431) (lf 2617319431)) (node (lf 15839232170) (lf 8265123215508996046876) (lf 15839232170) (lf 15839232170)) (node (lf 5973385299) (lf 122606686879780) (lf 5973385299) (lf 5973385299)) (node (lf 16712130743) (lf 7969822183543728963604) (lf 16712130743) (lf 16712130743))) (node (node (lf 927837190347636870) (lf 107214598209590) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 135801968418983) (lf 8855301942174068244526) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1004418177973239864) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 990895278289027108) (lf 8658067553) (lf 8658067553))) (node (node (lf 6107144219) (lf 981902379597906006) (lf 6107144219) (lf 6107144219)) (node (lf 16980091037) (lf 1116998268757901376) (lf 16980091037) (lf 16980091037)) (node (lf 1925315) (lf 6789068426640514777096) (lf 1925315) (lf 1925315)) (node (lf 3391803) (lf 846774591849726002) (lf 3391803) (lf 3391803))) (node (node (lf 6509830161) (lf 105558753935376) (lf 6509830161) (lf 6509830161)) (node (lf 12175328519691862294538) (lf 666607518017028104) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 8117513223126915891208) (lf 16175177963) (lf 16175177963)) (node (lf 3539297) (lf 1062958370958999622) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740061023700435124228) (lf 107212853379100) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154452497) (lf 9150368779262130241576) (lf 3154452497) (lf 3154452497)) (node (lf 5704818709) (lf 12818448420) (lf 5704818709) (lf 5704818709)) (node (lf 8255332443) (lf 7748542319452104507412) (lf 8255332443) (lf 8255332443))) (node (node (lf 12013756563) (lf 981891933633462330) (lf 12013756563) (lf 12013756563)) (node (lf 11511308769138242404392) (lf 9298239972726016966702) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 68725718556701) (lf 107758515519556) (lf 68725718556701) (lf 68725718556701)) (node (lf 9482761497348356702400) (lf 118753162035236) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 85837127537679366701088780) (lf 1080987068958376032) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1153027620231151800) (lf 1008919572671791182) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 990866690986508296) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 8707709980683172020280) (lf 3342661) (lf 3342661))) (node (node (lf 10773348921001831055364) (lf 138546787287056) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906414733) (lf 945830694914506760) (lf 15906414733) (lf 15906414733)) (node (lf 16175194343) (lf 7231925394598193938444) (lf 16175194343) (lf 16175194343)) (lf 3309941)))) (node (node (node (node (lf 1138823) (lf 107215269134371) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 9297915703657241051164) (lf 3825541159) (lf 3825541159)) (node (lf 1071978770998051014) (lf 1004423672578670604) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880275) (lf 828743699055018004) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 963877533915988008) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 963862685006069800) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 53332287348821) (lf 1004421475300212774) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224522429) (lf 846770192460890148) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12282159251) (lf 1116999922857476160) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 9298167919530025418806) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843297) (lf 1004423676739420234) (lf 1843297) (lf 1843297)) (node (lf 3490077) (lf 7969876236634862157862) (lf 3490077) (lf 3490077))) (node (node (lf 8117414157133615939732) (lf 837761893560287248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613957) (lf 1008926169741606996) (lf 1613957) (lf 1613957)) (node (lf 2039977) (lf 7231952413996934955016) (lf 2039977) (lf 2039977)) (node (lf 3342673) (lf 8117450201319434911804) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630618117) (lf 105557613084688) (lf 4630618117) (lf 4630618117)) (node (lf 11745452171) (lf 9298023790048298139676) (lf 11745452171) (lf 11745452171)) (node (lf 102158438002440724053245970) (lf 81370236452884) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13724936103172049240148) (lf 6789203541226405904404) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 1155205) (lf 1008913530592428078) (lf 1155205) (lf 1155205)) (node (lf 499733) (lf 9298275998224501112872) (lf 499733) (lf 499733)) (node (lf 51133398278219) (lf 1004418177570586674) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056431) (lf 882806686598234148) (lf 2056431) (lf 2056431))) (node (node (lf 12416458889) (lf 117658683621460) (lf 12416458889) (lf 12416458889)) (node (lf 4362575901) (lf 9298167921729048674362) (lf 4362575901) (lf 4362575901)) (node (lf 876579) (lf 1062972122370768988) (lf 876579) (lf 876579)) (node (lf 3195179) (lf 7453367404769078444074) (lf 3195179) (lf 3195179))) (node (node (lf 1269911) (lf 1116988373152940048) (lf 1269911) (lf 1269911)) (node (lf 1777863) (lf 9150666042126304673878) (lf 1777863) (lf 1777863)) (node (lf 15772246187) (lf 7748515291257270468616) (lf 15772246187) (lf 15772246187)) (node (lf 3539291) (lf 945863679390908484) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10134560903) (lf 138549404860432) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 9150593952646429409308) (lf 1433647) (lf 1433647)) (node (lf 5704933445) (lf 122607492284452) (lf 5704933445) (lf 5704933445)) (node (lf 16577781943) (lf 846758099175309332) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957257) (lf 1080971125167358006) (lf 5435957257) (lf 5435957257)) (node (lf 9076653869361651826838) (lf 1008901980485746734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 882808887433527356) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8658034753) (lf 107757508788260) (lf 8658034753) (lf 8658034753))) (node (node (lf 12550643867) (lf 1080981571400237142) (lf 12550643867) (lf 12550643867)) (node (lf 516151) (lf 9150548936441364922432) (lf 516151) (lf 516151)) (node (lf 8929278100447367282850) (lf 7748299118475156291592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 7969876243231931924530) (lf 3350935) (lf 3350935))) (node (node (lf 15100813469) (lf 1080969471201902608) (lf 15100813469) (lf 15100813469)) (node (lf 15772377291) (lf 122604673597448) (lf 15772377291) (lf 15772377291)) (node (lf 16175177957) (lf 6936642381429482881036) (lf 16175177957) (lf 16175177957)) (node (lf 3342691) (lf 8707836091368343273546) (lf 3342691) (lf 3342691)))) (node (node (node (lf 11342520455) (lf 981891931620196380) (lf 11342520455) (lf 11342520455)) (node (lf 7583686673) (lf 819747496795750440) (lf 7583686673) (lf 7583686673)) (node (lf 65426915254343) (lf 122609640030244) (lf 65426915254343) (lf 65426915254343)) (node (lf 16980599003) (lf 1062930883168305172) (lf 16980599003) (lf 16980599003))) (node (node (lf 1220629) (lf 1080971125435793466) (lf 1220629) (lf 1220629)) (node (lf 136901614297257) (lf 8265006136212335362102) (lf 136901614297257) (lf 136901614297257)) (node (lf 16980353243) (lf 1004421477313478724) (lf 16980353243) (lf 16980353243)) (node (lf 3285391) (lf 990907372917112868) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736230924) (lf 1135030264486920288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1597507) (lf 8265105228598277226574) (lf 1597507) (lf 1597507)) (node (lf 1892519) (lf 7231871349203642138632) (lf 1892519) (lf 1892519)) (node (lf 3260743) (lf 8117450199120411656248) (lf 3260743) (lf 3260743))) (node (node (lf 88859811084653856798556166) (lf 1008926169741606928) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129755929673868) (lf 1004421473286946824) (lf 129755929673868) (lf 129755929673868)) (node (lf 16040943791) (lf 7969822179145682452492) (lf 16040943791) (lf 16040943791)) (lf 3449251)))) (node (node (node (node (lf 1204363) (lf 119857706909763) (lf 1204363) (lf 1204363)) (node (lf 2751766537) (lf 9150368772665060474908) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092016033906830) (lf 860278798225293332) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16309182643) (lf 81369229459476) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1008913530189774888) (lf 13624500363) (lf 13624500363)) (node (lf 4094058533) (lf 1134999473396285480) (lf 4094058533) (lf 4094058533)) (node (lf 1549291054346977364) (lf 882798991828877354) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445872513899808129212) (lf 972870983906312228) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14429905047) (lf 113262784577614) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 864793388674187322) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 106390194929471084095537184) (lf 118753631862864) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3490079) (lf 945847186716491814) (lf 3490079) (lf 3490079))) (node (node (lf 270363) (lf 963862685005709328) (lf 270363) (lf 270363)) (node (lf 12027736546106338197510) (lf 1080987063388209236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8255283307) (lf 7748461248061741924360) (lf 8255283307) (lf 8255283307)) (node (lf 3424597) (lf 8117477222917199183932) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 10939432976) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649227) (lf 963856087936303132) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605361344659) (lf 1004418175557320724) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147479) (lf 801722102901522452) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 30239992635415) (lf 837765193840148526) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 1004423675128807474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023647) (lf 972878680487821348) (lf 2023647) (lf 2023647))) (node (node (lf 972865490509791368) (lf 123156241842260) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12953559227) (lf 8265069192104676802624) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 6789032397843495747592) (lf 1990885) (lf 1990885)) (node (lf 3309873) (lf 1062942977796210730) (lf 3309873) (lf 3309873))) (node (node (lf 1564823) (lf 1008906378532012048) (lf 1564823) (lf 1564823)) (node (lf 1613961) (lf 9298239996915272777818) (lf 1613961) (lf 1613961)) (node (lf 13429788193594314408036) (lf 891787498379329544) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3293533) (lf 7969939303522319876164) (lf 3293533) (lf 3293533)))) (node (node (node (lf 13355835527) (lf 783715955829489692) (lf 13355835527) (lf 13355835527)) (node (lf 131403384971431) (lf 9298275991627431346204) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241853525) (lf 122608163455012) (lf 6241853525) (lf 6241853525)) (node (lf 13872528070710259286072) (lf 7305793440084505690132) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 5570256915) (lf 864793393975787578) (lf 5570256915) (lf 5570256915)) (node (lf 3825655849) (lf 8265105211006091182126) (lf 3825655849) (lf 3825655849)) (node (lf 68725987057755) (lf 103360469008444) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050865) (lf 1062957271447273508) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627467) (lf 1008926174237950042) (lf 12550627467) (lf 12550627467)) (node (lf 1564855) (lf 8855446067257749012544) (lf 1564855) (lf 1564855)) (node (lf 7315693605) (lf 801715503818375176) (lf 7315693605) (lf 7315693605)) (node (lf 3506497) (lf 8117459203021131530290) (lf 3506497) (lf 3506497))) (node (node (lf 303139) (lf 963883575726948368) (lf 303139) (lf 303139)) (node (lf 14832722117) (lf 1004403881100640264) (lf 14832722117) (lf 14832722117)) (node (lf 16980484325) (lf 801717702841630732) (lf 16980484325) (lf 16980484325)) (node (lf 3260781) (lf 1062970465587003472) (lf 3260781) (lf 3260781)))) (node (node (node (lf 11342520453) (lf 1116999920441557020) (lf 11342520453) (lf 11342520453)) (node (lf 7583834129) (lf 9150422822457658785832) (lf 7583834129) (lf 7583834129)) (node (lf 103367511432038939215151174) (lf 120959097602084) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846250203) (lf 8707836061681529323540) (lf 16846250203) (lf 16846250203))) (node (node (lf 5704491029) (lf 927847087293972544) (lf 5704491029) (lf 5704491029)) (node (lf 16711688377) (lf 963870381587464246) (lf 16711688377) (lf 16711688377)) (node (lf 139103322218653) (lf 1062957271447494724) (lf 139103322218653) (lf 139103322218653)) (node (lf 3211529) (lf 1062970465587003428) (lf 3211529) (lf 3211529))) (node (node (lf 121506572230797) (lf 1135039060579942512) (lf 121506572230797) (lf 121506572230797)) (node (lf 680003) (lf 8265123242996786741326) (lf 680003) (lf 680003)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959)) (node (lf 3195211) (lf 8707755016679445807160) (lf 3195211) (lf 3195211))) (node (node (lf 100616656707719) (lf 1135030259721961488) (lf 100616656707719) (lf 100616656707719)) (node (lf 1695823) (lf 1062924286098661384) (lf 1695823) (lf 1695823)) (node (lf 8855513644349823500462) (lf 882782498147827724) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3219847))))))
set_option maxRecDepth 524288 in
private def p28703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x135a293c50f0a4d149628785248a57143c29550fd870643f287bc2f921ed43c625490f0a17f0e1c85f434d83aa0d32817c513205d06760f4819ca06f0d7c81b42cb83ca0b2a886c05d0415442e2378eb6a21315dc106510781d2038c85090768f4f1f343d347458fee1d12882c235063d440e0ab81928fdf1db43f7510183b20dca87fc1db095e051287ec0650afe0eba87dc0c9018a009a1c8c379072143e62a4801d041543de1af864f02260b5287ac5070db6147a78bcf1721e7113c23384631cc53c5e78b845b08ae399278bce7908de3efa222c387088938be8798f1708de38ba879c46708c638a2716d0f31c5a11bc78a50f388b6115c71450f1822a4342877c1c9065a05340b850ed88b63f02875c6d50a16439421987b10f66203440287c30f4642540d08482a1d31b5424e84eb21b2439e0e587cf02e21c663b18718a1cb05443388433097d438e33c8320a1c3127424c8b528a47141c29150df893a126455050dd8bde17b42ab42d186be044c16850db8f8e1fd63fb87f4a1b3141c0e584eb0a3d435e2bb8598888b187c22250d582aa02b40c950d38dbe176c34e50d18a2619541d48490a19f076c2578140888b03cc22250cd870a16dc2ab50cb8a1e12bc0ed86e10a510c8e1ae8322a19306b40db813ca18f12bc0ed8528a18b168c044853904621f5c39dc7570e75430e85d81d3036e065a229c0e9088d112e861845308963b6a861cef508ba3b62860c059041942fe2888513088115f62be857b0d8d42f611a8320a177074c09e50b993b22d9485bc27715a142d61c380e9088942ce33c8322a0b31b7c82c50b1870e1112381c7c10e0542be0f2857704110c961ae8324a15b0d7433c8324a157055c0cc426986c209a2854c35b03aa0db27dac5a30b4e3ed2853c2650bef17ec2fb8556a14b11d4250438d86f20e32296c6e90a590dd63768374a147035406b8d3ea1430454247509f835a06dc09f423383c6023411943938aba0e4a84ec55d0b460de40f18089006e08cc39a83928edb1f043b6509b835a06dc0a250999b9e115c6dd46858a8a151c34250098afe402284bc0ff02e1425624e851ea1271bb40ee8372869b0d343718372a1231b441b3508f8a0e1b642138520a11b0de42ae838ea11719cc36e86c6a1071bb484150898cc2198c3635087811a08c2842c27104f626b2841c50f03ba14b2840c5630ab63b7a743c21f04323a1a0a3c55b0ac23ef20a1c143035e051a83fc0f308910b161ab82c4a0fb00c41c7806d20f71bfc3b3507980620e3a83bc38300be03341d7507585924022839c027201e0a3416a473d901a1cf2838c5070a4205bc837c7c520db201438a506b83b241a608a81448ce719d43398556a0cf16c42ff420b83ca082a804c1e5201141961ad8374a0c7053c260441b8a2a033420d50618ebe1f2e3e687caa0bf01140718026a0bb044c0ec82f30289416e3388151061d41662f686c6833b187c07982948337066c0d6819ca08b14e482285c6a0af15bc02983a0a0ab0854829c1ef00de393e39286ff8ffe1bfa6fbc5f30c191bce2b48f750ace3e3c3798df71d7e0ae415a82a71c9e3dac7a380e720a301140c58104a09f1b7c34d504d8fba1c9a825c68b0b8d412601580d30149411e29c90458fb21ff43e850438b42170a820c0e7004d40fe2d185c2a07b1a342e2503b83a6050281cc38f0b8e40d63b487dd8fe21f7239ad0350e691bce75f803503be15642a1853f06f240e415c8f471c9e0ad407382971ed60c141898f2f0112168c11987350de61d943ec83930c6a171a81cc2a71d7d40de32c811f05a91df63be90358ffa1d92819c12b02420712818c561007611bc1c9502f8cb2047c247502d839606ac28f871b101a1f0a815c77d0ffa1c1a0b5c16b015540a62f8860ca04f06c40d782690d7a0b5a812c5f304d1408e33b84d48b93143c29642cb8aee08941658061041917162e485310b894086096901f8246071280dc5a10b8d038e07280e30389106e2fe841a84cf0d8413346a38a2a17f420f46a18d421aac3514007800e000c80d501d8a2a106a3bcc7c10ef11cde39b87349e6f1ff43be47718de61dc274dc5a30b423a6a3bfc7fd0e691bd637a877e800b001400185a304611e7608a81c48ee7168c2d08f368def1bdc3ce46f58dea1dca80dc5a10799406637d8738a02f00bc0158de4a02b171c3c2c77d0e6f1ff43ec426386c2098a37dc6fb0f091cc639887ff0e6d1cbe3fe872ea02703a408247118f921fac388501182320474013500f8236045c013500d8222043c013437386b60dca805c5670c194026032820ca00f14441e8841aa00b1d34406880095f7039c14a4a798d661abc11b826694eb29d417482dd05ce29e253aca7515f60b7c5464a7585c20bac53a500393da27a424d89e4a0034004225845d1ee540067ba84531f113ffe0d781b703313ff60e9811302893fe60d881b9033107be0ef81ee9fef3ff47fb8ff89ffb0ab47fe4ff7853a0ac475348bb9176244c41c8277115d22ee7fb88bb04e621427fccff91ffb0a8c15a8ea49ff709d413f89aa9ff33ad41538f409fef09d413f88289feb1acc3588ff380ba01840e24ff184ea09fc4db4fef9fde127424c8baa9fdf2eec24b8bac9fdb01140824feb889a117473d4fe9805a00cc01c8d3a9fcf15542a9807b00fe009a7f2c1d106cd) (ReplayFast.packedGroup 6 0x470605c8192a37f0a1482d51bd81ce0a428ddc11f092146e608a8490a20b1b3c88251b7a1f609a28dac387070a134a8d9c0cd04d146c632382c4a35f0a7482d51ad87b2058426b51a787a2469a8d5c10d0c8e429a8d4c15d0389469e35586af09ae46960dc901ca34719b43358b32a3430bc4832919f8d5a1abc8c5519d901205ca8cdc4af2105466638b8752a26f0534336913702e5465e89c81728e2b13b438a5195846e099a8c9c115210d46460a784bea31f06e426b518d814609428c4c1f904ca098c35e9188a31707e41349189837a0b5a8aac33f22a944460669110a30f00dc1c79185814a1c3c3b747cd8bba1f328b3c35d22cd460e0208057004d460672c846f1f2943ae875851ea2ff176c306517d874e10628bdc113028145e63d987c4a2ef05cc38b875ea2eb1ba484251738dbe176c6fb5155a2ae08d41b981ad036245528b8c2030512009a188c14d062145be0a98155004d0c4619a8310a2db171c8b5c70f0fc545a632886c6a2cf19f419191658c321b1a8b1c6eb06e545863af87cb0a45457e3408324a2bb05341968172a2b713b43678520a2b31b8c8805157846a1aac3578325037244ea8aad13b0d6e0c92188c66d0621454e374852a8f3b144c3ce515182060404013514f894a41a28a6c6ed2281452e376852aa2931cb43b75147837a04f28a2d00f05ad030e061840ea2871a0c26c514183b20bec83245d78bae155a89fc11305a9445e2f39116a27b19f40ad828f064d44ee11a8266a2731ec438951378d26202638c8808a26b06c40de813ea267044c16b513180b2082a897c5e50c1944168828520a25b15dc105512b89f614aa894c5e70819449e33584c0a24b41342e3511f8396447a891c3d108351cee0eb873aa243058c34184d6a23f423c88ed06f02e5446e0a18113060544668308520a22f02fc2065115829e19ac21984bea22717cc13351118bfa099a887c6f70ed5442633584bea20f06f40a251058d2643ae3f687c486eb0d6c1ba50e5895e43160ed85c88e7713f429547218e761c8202bc05500ae0712005c00b0e3d42f62b38598a14f06ac3eb50958be21072848c56721ad421e1d184908bf709a481285fb0b3142162ee8df6a0fb17cc13250798eaa1f3a839c0f30c3e0a5a838c00d00320412831c55b0d2541661b09106a0ab078c862503986be41ca816c50720590de61bc9038a097079488450278c7e43aa7f2c361214d20560e5907090270de483e4811805e4152407c6d5212905ae019816a901b156c825480586ba4412401c50921c919d633a90588fff0d8485e47fd84fa42123fbc35321210e4e1bc83928fe30de483c47eb8b4e421a3e6c6eb0c191f0628490628f6b06cc813422f83c608ba118c1e304611486283852087430dec1d042c786ae0b1a0fbc1e103ed07d60f081f4879b0df41e642c386ae0b0a186c3550619096e1ac825a8ec70d4c7f2436786a60d9a1c7c379071d0e2e1bc838a886f0dfc21b439d86f60e721cfc37b073d10d61bf8434897b142425e44c18a121302206c50d08191c763b1871c8ec31d8c3b047558ec61d523a4c7630e9106ae3e681aa8e2f1f3438b478d8f9a1e323abc7cd0f691cb63ab872c8e1f1d5c38747058eae1c12005c7c100151efe3e087be8f5f1f043d747958f821e52386c7c10e191fa63f587e88f171fac3c5479f8fee1e7a3d2c7f70f491fb640288028f6720143d9474f900a1d3a3e9c80d0fa51be640686f88f6320343d847a1901a1e823c4c80d0f111d36406874c8e8720343a147e58fca1fb23dec7e50f791eb63f287ac8e971f943a547bb8fe21eea3c9c7f10f251e063f887808e171fc438547ab8ffe1eaa3c8c7ff0f211f463fe87d08de31ff437847998ffa1e62354c8150d51202e40786a88faf204c35447d590221aa23e9c80b0d5114e63e985388fa31f4429c47218fae14e238fc7d50a7106ae38f81aa8e3b1c840d5471b8e3a06aa37cc71b0355002e37c800a8de31bc400547158396141c29087c5100a1c540a681710cda1f0c406874d05520c3e1aa830e86230d5418844c38a12130a25fc509097d11fe285847e8907142c24144818a161202242c50b0909102e286840a88131434204440f8a1a103a1e5c37d07950f3e1be83ce87930df41e4451f8a0e147a28dc5070a351476283851c9fd711947f550f583a243d2871c35d21c5408e28890228a5b143c296437583ba0dd2863c50f218d43060f290c0a143144c85050cd83ce4332859c35d2165114e1c38452a0eb15fc83a508f839e423a119c5a7046541fe30f907ea0630de4818505b86aa416a82bc37b20ad40961b0902484cb0d84132426b86c209aa20fc515083d134628884d087bb0e141ee4afb83d22bea20cc5150831105e28a8416883b145420e42d386be0b4a16bc35f05ad0b661af82d888830e1c220432786ba0c9a190c35d06410c7e1ae831e841b0794106420983ca0822107c1e5041d0a460f48290852b07a414a4449870e1122221c3870885081e0f282068927144c24944918a261242247c513091d0b561af82d494f3031453c429983d20a62149c1e905250a5e0f482968487079c12143af87060eba223c387088d122e289848a891b144c246436f86b60dba1b8c35b06e10db61ad836c8a53143c29450078be2401a26cc51109b1135628884d489a7144426944d78a22)) (q (ReplayFast.packedGroup 6 0x42b2964c7790e554ac6289851525614b1e0738104998f006414a4c8b8a26145465690fd191532362898515198e43f464652c58e0a1dea961cb6d09d22e0a960c519085d4afe14a8326977f2efc52e52bd89ce4aee2768b96a57318c45d352b7803e0412408c04f10212efe5df84e117851a6628785110d311c2e380870b01494ad620092aaa5672c8c13b8abca563313c87e8c66984b30941538c1c897704d462d44b9897612e485344498a26144422452af993243f468552ad81ce0a5a3eac7f50fa94aae029856f073d436e86d865e8e371e9438d52a98a1e14445248b9d09c22e8a1bcc55d06f14a9e2888515254b027c2db83dca40f085490347ab8f561d9a951c70b0e014a86338874f237d4a7e01580d1253b393c03a529b84b207da224c0e908914a66289851123ef03a4221507f870e41fa34cc699031e140a27fc6e109fe47da94bca491483137c52052958d06058c19252938b42486e2ae921aa523076417f9064a51f0bd416b528d80a607da945c57724f535366a682a7055235226a6cd4d0572357a944c40113b94a1e33b84d0a50b151c10640df81160292043c37f01be021c3785283827204a40e2528182b2136293fc313052d49f604585a1079949ee164820ca4f319e434e527785920a528f3c65923cd405604585a1202a0f3293ac035005e350a939c565007a07ba938c4c508a549b601e91eca4c304fc1148140a48f1b6c2904c23854230b415382b9184531d6616829f853e329a62ac565007a0e3a61dc5a30b8d30663b087fa854330b462a8c75187630641508c5c987730b46308c0324e231d462e8c5918aa0d7c1ad813518f230ec923828506562bca923cc61026a31e461d835d06c20d6c55f8b1f04e6271a61dc045089a117461d4c75985a318462a927118b2300c63a82a9183131d61258c830aba31d45ee813117a649840278219248d31d69398c7524da31fc0c8846f183203a47f6527388b2113460c813518f149c614e8c54a4db11ac60c8c51808a314261dcc7518fe03a461d4c518316404a61dc18d020930b66168c3b180631841ae835f06c20d6c14891bd0526007c60c854d04863144938927306a20644125926d18fe1a2c641527398c23064343926d8496320c2d1926d0fc2171a938cc19056e3172937c72f03ed30ee616856118c130b62b18c2d24d60ae461d5237842607ba90dc391206a170a61dd2371876115c01e8bdd0426486a936c76d206149ae1ae835f237930b61ae835f237a0ae4616480d8b462032934d04d0b85499e04685a708020f328a4c21f03dd31be06880a4979b2f34018802b18192f365f2803717991c2638486ff00dd307e3f0870d24991bd637a83cc97bb0d7c60f8361215e08941138c6f22920ac45ee514998de0ac4637802f24ce158c1af8c1f06c242bc1088225198a45243f85267983e0d7c1b083bb036642bc1138225037e0512637cc1f06be0d842bb820f009a42bc1088225044e2f4c93283bb18c21584930838f0ede1c1403780d718dd49960df81b30289498e2f189daa4c300f40188bd2a4bf02240458c9d249633aa919d23303dd1c7e3bc871e8e6b1cd41c7525780a2495a92ec7450e35496e13f8277159149662628440a4af03440375247a48e0e4292ad247071d494e0288070a4a3024c121524f8322093a926c0890149492e1ae8361249316dc04f8242a48f1dbc3828070a48b169c1e65243886e490637b87769c9f393c0f7523f8afe01941075239811648e291ec08d0b4e0f3a91dc08b015148e6395870d015148de1ae835f053303cc30f82988b831f742e052358e161c9a919c72b0eda0e3a918c18d1fd948be34c8350a45b06fc0d9808124570eec0a25229890e42d2913c0810289322630a80e1086d31362598666983f307c64482a71899307e1ae835f237a307c15c8c4ca44b0164103522386721fda910c3550cda1f4a8e0c1b10372470290fc32f021a191c14282dd058a1fdc3a18758a43b00f490dc38b229345240f7521983ce07941325217887a124a90ac6eb2281459630e9164a42719b434952119c960ae475e5195804e43ec8ca520f838e05ca0fec26704d208e40fe8556a41b045409f520b8132023c1fb520983b20db2903c04f006201c4902d07b0719480e0b1868309a948063728666a3ff1b948fb51fd83b644ae370912aa3f70534336830ea15b0d1c856514b83ba452a8fcc6cf09be14828fbc1d70a5147d61a483729feb1abc7fa8268a3d70bf48f551f389da05ca3a8c7450ea11d3e3a7880aa3e313b454f51ef89da44da8f6c565072147ae3739064a26f0cd489b505f8126079c82f51e989ce13945d1511d8396053c270911d0a3d479e08f8492a20b19ac88251e582a6064a8f1c0f101da07128f0c35d02ae07128efc157064947760ac83d709ad476e33586db02a213043db87610eaa46bc3b14b8b96e6108c4f64b4388462d0a4f0c9e1178228042118b8a93c327842138425170d27864fe842113c147662fe80cd08391fbe2b0838f0fde18da8ebc9d91fe228028d8c10d236147568de8ff6a3a70d3c2f180b904a9270e16e89c2a3a3053c2729096a39f043432381ab0e8e0b128e6c0c9040609a28e2d1c502ba0a428d9c5fd2365472e13181bd05b147160ce91c5052547263358692a38f46640b851c58c3a13523c5c78b0f91470e05c83452155) (ReplayFast.packedGroup 6 0x2f1a7abc2a71ead50065b3833d14654ffe2d98242a7fb2d9c51983351645287e50f8a34a73f382c81c51a1a3424e7a516c32b066e0ce451653fb83ce09429fcc55f25394d6e12983230485296e16d8a5a9783072c9ad4a5b866e2f0250fca1f04ea296a585c64116152cce0a7814d16651dee3bd870500e54fb683084db25bd4c7e2ae931ea2ef072419b9177278d2f068b093ed17814fde5a5863516c54fd619b832b14514fce9f98275066e0ce451053f3866e0ce452e53dd8d8a1adc36186af27b94fc6193835097832f048b08b64a7df2f045b093ed84ea2ba29f5c6c50d864fa6048808f03894f9e006800f019d4f96077831505214f8e14291b0a7c310fc26a53df895246e29eec57d041d4f6e2759060a7b3127456c538183964e02816c49b021a40b29ebc29705b14f560128023227a43729e9c1b9064d4f460f381e912124d0c46f53cfa7662312802d005242540b6270814f20594f36357873aa79713ac54151cb83ce07940f491caa79335e410f8e8aa78f072419b8366a78b12a485053c3887218829e0c21f1af54e262749388a77f1274275937185d24dc29dec5470a9a17fa9ddc1af091d4ee616a82d30236082a9dbc1ad06e54ed60a68331212d4ece0f281e905a54ec628591150cd6202e3d9880aa75f15c42cc51c7a3f60cd40a691c6a5cb17e497253ad9f1e18147c253ab8d5e43929d4c1fb00cd4e9e3da91e6a3430e1c1c1848a8f6b07a41c3861f0aad0bc617891a103f21ed29d2c2e3014d4e76323810d0d6e1af43d2874527394e8e1548eaea74319c40a884bea73f4044248539d890646c4218939b850618829c6c1db27194e660ac8194a72f033c0e253958396261a9c9c4f709ad4e46318938f8c562a7a9c6c4af0a594e2e26c81b7092520264048170a1d743ac9095389867241829c3c50925414e0e3a19382a70b007c00c80cea7071d3416182590619047e08f82d8a7030cf49ad537f821a120a950c3572541439e8738520a6fb0fa420c537b8daa2aca71fce3f1d66387a399c73325194de6276833b20c144660db82d89c7b1b6c88c87629c3b38f470e537789ea135a9bac6d9263a148a94ec02f25394dce07781c49e5b09647965371866e41829b7c2590fd54db60b1815b088d4dae2cf85c2a4df047c16b5233a4de1c8a388c03d246517062e08726800b168c2e187d90fc61dfc396800503dd036638880d8a51b15bc94653698f1a103a9b3c6250fa148d601a819f2499467601a8003033f48d40f74177829e46748e4417582ea067c0bb5365807207ba9b1c14d26c303fc874535f85e60a4a9aec74525f94d6e276915b20de05da38ac6cf0e294d6687e907704c54d5e3579140a6ab0b844dd5353974a2d341718b049d4b3a941548e16a6a32d941708af8a69f0acc70f499b9346266c9a6c42113414d2e36c911ca693018410653478446085c6ae4eab824e0712749ce1305523a4a70ece1d05523aaa9a2c4f70d354d0e0b18326a6830194105507ba0f601d299fcd6d04323a3299ec6af21894cee5a0842316bd30661b38c190cbd4ce624e89eaa57318ac95c5337862a0a5a99ac28525f94cce06a8de6a66337940688d6aa65f0a747564eb385523ab2740c2a91d651de61548e808e6340d41c941f78e6207da399c7330ef2415a996c03106f145860e89160a6571d94994c77107414c9e0168d64a64b1fcc3fd87430ec20b1c0d08366a6470d0c14b5061a1ea41843b151618db645843b150dba1b6148a990c1f9251d02ae38680de814f190432f40038156000c053531f806201bc83d87f08fab1f5432f531d8f921fa4303531b96ce18ac5b2531984be17fa98bc5a106f1331e1648cc724f5205607f8814a62b054c07a5195a43246520fec5f703f9473e28591cea3b70ce48ed517183d245c281cc55320714c163289304a5b7137496d529f843e4a7a989c037071d441626f9104a43b159490e51f3839647ca813c49b204d1c561998714a623118c1c652ef8ae24bba975c1cb25d54b7627092dca61f00d40f7530d806e0e42985c55d203547a627091e89feb03247fa511589ca4452407c507101d4c2637590649c17046c705528f82264a3a93ac03d24e9485e3289216a3f70cd48fd51dd89f247728adc1cb22b5453e0ed914e8fd7078c3f547638db61d8a983d307261223ec1968880a6130cbc19d8864a60f237c48c833510cd4c162aa85532022009c1d58490a607038c082530187aa031c20c51bb8cb246ea97fc5710ae61b1a8fac1d523e94bf632082c4a5f708d494a52f98a421e2c20752f783ae149a97ac6bd0d6e188486e52f18cf64bc2979c1b7035e0652978c159087213e426a45b18b620f72977c5a90ace155a02fc05f0389382e0ff82d69a8f382c06b80d51a8d382e6e380d11c1538fe15c82a71c7d38f615382b91c794bb61098bdca5d7138428f479b8f761e6a974c5070a162eca973ce7505723bc2972c5f50aad4b8e27983d1234e14ac0d681b109ae1adc80e52e1817e10942f3840e8ddb07743768528a5bf1abc35b869aa35314448d452918dce4a4296ec14f25ad277e4ef842113e54b6e24b880322f2147296cc1cb02e14b5e0e58172a2bb07248ae52d585720aa462b52d388ea3222968c2f302812a5e54b849b15314a5e94b8a428f431e843f952cf8daa4472966cb71173e108c4f552cb846a))) (q (q (ReplayFast.packedGroup 6 0x4a3c0f8816d2082287a0b6c81105d222ec35e82e1279e2ae408987fb23ae44fc05185e50daa073c3118acf136202f43a18b0d0936148c3e187c50e7a41b412d82b3055a4c6c116816d029205348568b228e871af425490a10286426c3da907301ee16cc9c090ad216d188e13b82e90c622b222a8c595018620443bd86af010215443fc8a1e8aa302e404085951176163c2b886bd0aa216a411585ff03ca4b94311933d041d188e1d3937c8aa3073c04085951176163c2b886bd0aa237043118e0b0e8626c43178acb09522b547c249b18d7a108c5a0933d25c91d0e0e784270c5e2b2c2548ad5275918be36a863f0936436a311c5510ae21af43118acf0c5e12a49ef9193075617fc5a0820f0b66108c7968f0a8c5f2c3424d87428c4715c435e84270c56188c25493df23260ecc2ff8f871b3a3dc42cd932c8c472c3424d8af48aa309fc1398a1d066e4f649bc93ed15dd030e2ca88111176163c3bd857101461af47e8855113860ba49d98e0b022644fc820808113ae26b450f87fb130e030c4d884a921424d540a1909b0f6a41cc4e680f70b6642b42108b5a818715c424d82e9106e20cc35e93b30bca072c99e92e50aae27342cd84210a464dd43e18789018618bc3158623073641122a8c5951022163c3bd85710d5e02042a887f9895e43fc8638143021e48c22a8c08111761af450f85510b5208ac2ff81e525ca1fe4570c4a923251fe605c8b0d09361af45708e0b2679154650f808111761af43fc84a927be464c85081430756154402280e90162009a5add38113b51fe604088bb0d7a2c345ad93b31c16044c3fc87fb815a454485d47f99fa2126c31f865f0ff61d843fc87cb1ba24dac4c390d9139d4dae9e3936984ea26125adcb0d093602e45ad53558bea0e8c9d3533da76602c405b9038a0831af470593b3251e044c89f81db044e4fac09e80452081498e079844695732ae457c49c393864d544ec49c385d2270a344c6890fa5475e51990b984ee286285bcb6704ee2b4a4e0c5650e2126a64dd89a913812ae613b8ab88ef716543bd50678d9e4be27f8c62b0c6227ba7ebc339066e26426e1c1ad0a551dee05c82fb0ef60edc24a82db0d7a204417a93df095e287c3a18ae10fe7178c78d474395ea1b5435b86af16b6073c56584270c7e3c6c32f87f90fe61f2c3a1851f09b61a7c194834718322be49f18b2296b71b545ad90b91b861fe44c389cf0f9643627e8c6d70da6275a793c84f04ea20d255dc273157526a613a89a89e374ae413f82770c562b4a6e8c98f17e6275a6e1c2751b86263c19b93ec9b87362413a9379131d1dee05c877a9b83244413b88ac9b1326e413a8a029af7075c2e4477ba67a1dea5f9c1c9283d2d6e4d6898513520724320941e8ef70bec3bd86090ae216a42ff86bd1022287c5ad849b23262c3656589b1961a26c25adc6090ae216a42ff824b04520b6c35e82f523262bd457080d7084e36bc2f1940095c32b8436a90b90ff61d84a1182750c56498a50fca1f17e52b2e565827704e62d52570c9ad130a4de42f189b88ef71dec17d82db0ae216544088b5b15aa287e50f827f28412b5624d849d15aa09dc1398b4c95ab179435e8acb23720e641d185ff0b66093c1948ac904fe1d8c56a875f017e108c9b44acb959609fc5704b5b96b62fcea0e89fa96b71274599c9af139e09d44f54b0d93a209d44f94a1f96be09cc5734811a3ae20445b2827315d920467f890b68ef70bec2ca858f044a08a416d857104221af445d881107660bd48dc8e4f143e2ccc2ff90670b66093c194877b01ae35ec6e88dc11b863624302840104b22b523bdc77b0c0a2c344fd89d703a230623bdcfd10ef610047eb4b338bca0ffc59980d717ea2fcc6bd8d6d1ba237042af86052556502c58687750cbe1f743f9936b0fa52cce1ff877b0c0a502ca11884f138227cc3ae939d25c91dee7938fd11ba2013c3bd92aa943f011c45d80a30d6e1abca0889e1143e4fbca0181cb01620f8c1f6900d08321a7c0dc81b106520d1c26b813f166603dc0b6906d0eb61d8c5ad8b649c9f3f747778dc7005e157c78d8a5b9c9e01c2408c595044a08a416d857104220bd4a0d85ff0b662044a03824f14b60ca4a0280d713f6275c4e081d12831506e1e182f505b608441d18811280e296c586940b0cbe1fec3b0941b2847275c9e3898e94b7296c06b8a00a84309dc5664af58daa50840e785230f8e1fd432f80a70c7e2c3413f8af4a8431b5485c87f90f96148c0e89394a173197c05389bd8c7e26f252dca1f14b642e2a0fc3371831500ea018ff1216e2762a0ec9b304ea2752a0dc0d7280950663208c18902350143028810a82f0e9c03354059f723f74a028eeea6fb01749be48119ba2035c408538b8d6e1af49c55415850a471a99bc6c50d861af416c81c526e64cda875c4ed21d54dce36286c301d64dcaa09c09b27fd50464bc891504ea22f22a8c54b0aa217faa07c6d706cd2c865188b21066a2d8a9a5cecb054e3d3a2bcc579075d3a067408e2496b74fbc50f934b16b550069f99400a81b4fd459183311465500ea018b64a8171b5436b8b5e9c870a9c7214c198dae3062408cefd1f8e159440854098abe0144829c02f20a5501e6b68dd11b7250162af87109e3701440278f1a9023374477e88111e4d2c3631f86411619500e9f78a1f26f2) (ReplayFast.packedGroup 6 0x512a3cdc5590fe22ffc5ea803d2119020e3b587bd01062ffc5fc84690795020e3b287710a7e1564286850b0062443c041846308d211bc6998d2b188a48a4a1f8d088107156406b879a80b7156402d876518aa0e2c8188463183604cc63d405b8f32016c22b843480b7016c79b944d0a7e1564041813318920e2c642876a9893118c2348c48990b1ef43d6850b0a0e127c1e58c499a66349c9388d108107016c28685070106306c81887670f222f2e30284288797142428394508107016c302942880b71564642803d221e31543b28f370ee2159c697805b01060ae462440839796150c2a0850d0a12141402080e9004e020c1e594531a31016e286850b009a016c1ce8d0ca8a7027404c9032a21f115c1c8910f086b14242858611086932162b38c848f371434283842b284a0e2a278c5090a16184422a84f10f3610d2278c5090a0e1a2c22a84f0a89f142428584570c22513c1c954518d1613c2a27d10f08691ea63cc87a88eef1eb43bb544d8a1a14242d083c8a897035c215544981160f2aa23cf370f715116074802693530e041ca89a8a88712bc29354418dd21492a1fc051073950f63c98726a85314342839428a8771b8c1b754378992111c221865123710f3e2d083cea46f159491b50c7895601d2390c6e5218d078e0f187209c7b074471e45d786be193c36345898b9e175a293c1db0a4d16062c485810aad3fce7f9820e9c7750dc15c82a71c7550e632a8490a86f386c1548ea8a86b3fc44f65433a86625343188980a86718d4a18c62b129150be30d86170d8d50b622a8ed8a857115c77b542998aa50942144f2d850a3cb2a13c42f284b1e4c3b4542386764102325c64b0c92155a7c4cf8908ae3dd2a10c2f92265507e1d19087283b06f420e502b81be40ac93e42c58c9e4c82143c2870589506e2c2941aa8231b64a08541b8b1a19caa08c1cf084e148a03ac64d092101ce21f84d8800301d4000807294db504453689a304e62a2a599c7fb166516b62d683dca7234e44a024ad595aa0feaa0cc2e10c45504e84f8194a823504413f8275132550465328277133112c637284b10a51502e081810106c243ec0e2815522a1501e90c802721f601641345405953a500e31a8ab6a7532a344d2827f156509ae0f2826a80ef01dc9d4540185ea3ff29fac33306722c7a9f9c11302794bde27e92f683af13f40eb84af0a4d2b2e3ae87590e8a1d3456582c4a7df160c2c58672a7db02e40cd53eb8d6e1aac30653e382260b629ecc1db09624f3e37285c8a75b159c2a285ab211216629d5c21f27012c865058a8f066a29ea52ec32f14b9289e5138b20a74f2aa455884e71421283e2758a0ea73b1574989502789ba409a2bdc5b30af54e0e369940aa6ef19dc9bb531180624c429c0c55f261d49be32c926ea68315fc9a052178232485a8eec67f23b912e628484b8a6fb1b5428f5375a06a0e2a3edc7910fb54dae1f68254a6ab2d2c51784e116911eee27887bb0ed14cf604e84cf02c94c7622d8e00a637115c2378e20a63300ec01e8e1ea5fb1e443ed85c48e43169c39087eaa5b31b6498e85208af715ec98c52b388d20e42922c08d248939ee233845f089e39ea507c4dd141d002e029800aa51f079c1274e89809e014474452639c8e115c726525b87da1a6a8ebc57b04154666237845b1ee5464e0288812a2ef45dc6a984571aad45de237845b1b6d45b676c845b1c3541ee80681449fc71fc4018907a9f873f8c7e3844f1f853f8e23184571fc505b60f4816c9e3b01440278f1c8c3f187c93150db8072354a85bc5a3011245b40524f1980a2013c78c50ada3c6110a83cc63f1831411673d84571ccd41060a784e125b12c2e31f8b0a966f0e0c1c083c2944f2cdc197833b144d2cde59b832d14b1401611a8157068a0c927e8c235068e093a705c0a304992026335814f09ce12fa349c8090d252cee07486209457456c83c83108fe71fcc197833b14551fce52f832d1675030e06185dd0d5e45044088e0b0fe6030a705c6af2282030c70585e30e793cb6198905b2332474278dc7590e9a2b2c9c140c38b2a030a6e0c35104a9030e9d580c2957706dc0de80a120191d5645d93f3067a475a061c6af2282204455d8dc104b61abc8a088111576030c50f8f1b23ae4acc0a6833126c21d5278dc27304fe4fd45618a1d029a4d8456c4dc18d5e450478d4755a4b62d323a4c6c50d8616cc1219413012e0712354c3550c820b8414286a90e921d5497e8acb834a0c3a061c0c31b822b2a6e8c25106260952565c6af2282204478d8aba917722ec13f90b695771abc8a08a1f1ba23cb439e825b0d5e450455d881115960534198936116653cb635791411c15374635791411ba21cf4705c62b102137460618dc1868e0952565cacb131d3626040822a95772aec4e549078926241a5adcdf501a236725a0c1e704992bf619e89da95eb41cc8f34ad5a492094212dc34f0d6e1abc280825a95974da44c34abb9ff6271255cd005062126a686885568c47188c4d44a3786620ccc51b49b1829e45da3fdd25b0ff62d3245dd0b704e62bba3fdc27315b11fe624a90828ef70b8457e474383a2148a39ecd8913b5188e55c827f15751546194825b8bc61a7a0b6d373004d036606c852081871abc8a0877b0ae21af42c7859511762044061855105c20ba40408ab91c16)) (q (ReplayFast.packedGroup 6 0x74c09f43ad82c61a0c19141a385fe0dba08ec64d094e421a076c385090d016e02d83ad0a4e03b4279805a80eb1abc356941e80b703b41d6850b0a0e01d41e483db0f36068c1d1805b203a04743188bb2823b0e8c3cd841b0be2165c285850717622b7c1388aa080b7142c283807503460e8c4a883a5023a0e1c1ed805b0a0a070c20a8413216a185c318863525d2422c5da441380b60eb40768075023a0e1c20983db03460ee406b878e834701d41d680ed07920f6c3cd850b0a0e105c20c86bd037a421c6228974823b0eb407683c907b61e6c03a8c0f075a03b41e483db0f3601d45ff84db179e03dc02d850b0a0e0e0c1d183a512a219fc08e92811496068c60d43db80ea142c283877507b5068e285850712a2068c5f5901d16621af4972939b238d0f6e1ed8075075a142c28386e487b701d407683ad00b6142c283838707b601d428585070ee90f2603a80ed075a016c28585070792257c3ba83810a16141c1edcb91087224fc1ed495f8a16141c1d6807507920ecc372c6e517211dd61d18b9087931dd41df83c88eeb0eb4076807507a20ecc20b84190d7a06f406380cb210e01d41c080ed00b6142c283895125ca10fc1cb802688570e8c57086bd082d104e2858507109627c41d1843907b50f261d680ed00ea0f44285850717fe0fb41e4842b089e104c5f7442b80ea0eb4285850717ea104e1d980d30dca27c21e4cc13089e305203ac97108260ecc286850700b60eb4076850b16ee249c494807512be142433f8ae30872155c2cd842b1a0e2fd41e48d108857143428380ed00ea2dbc22f877508562fe23bac50d0a0e016c1d680ed0a162ddc49389290826257c5b7845f0cfe2b8c21c85570b360ecc2848b0f1a2a34241e4c051073a1dd43c083c8961f03b4215c5070a1a13dc2158b8895c713640db83b309192aa60ae802692bf016c28685071252249c2858b7701da257c21c897107ae155a4b8c50b0a0e14348788b7692bf016c0768413076614342838929124e142c5bb83ad09160f5c5c044138a0e143407683ad16de104c3cdc79b08c6117c2278cf9098a33c23cdccf508ae11a469384c51a6510ae28685070c6a2dba209c50d0a0e2dbc5e5850b0a0e14345bb80ed0856249c49483ad00ea0f0c2ba805b0872104c2ab442b8a1a141c02d83ad01da01d41e185750a162ddc5b78927125219fc26884d9036e123c3268b870c5210ac5c44075877214342838b6f0a162ddc08a8074885713dc076407580b60eb407683bf0a16141c2868b771252249c248807517022e1c3148b8908270f5c27b85d107e50f6e9728417083a0f6c0de94390aad04760dc841309b103b61d6850d0a12142c28380ed023a2eac5bf842b0dcb123424581bd0d7a107208ec5090a1625c408e86e5175d04764b880ed075a04744af8aa907461e6a554d3cf0c9a4eea08ecaa9075a03b424781af279e122c4b883a302392aa61d6850d0a121ab435e85c903622aa480e8b6c95530eb407686ad0b9206bc24683830caa1934328897100b6142408e893b090d25c61d6852481db0eb4284850b01da25c45548525175d2aa6076850b0a1225c4372d0e50dca2eb43148b8e92e30eb4076850d0a12257c1d18b6d12e218d45c14971875a03b4292c6e109f614924afc1db279e172435686af0dc21244a0e811d8a1a14243cd8b6c81db141c2848b97075a016c28385090a1a2dfc21591d915c6142c5d591bb161e257c1c3930112e206f40769011023a1074223839727ba0f0c7f38041155207cc7174971a872421c35e8651082e121e1e98556875b14242858507090e0eb44b88bbb17552f3e5e78cf108de30f25e7c457185d2df620b84190d7a06f42494971979e2df44b883b7181f105c20c86b7037213624b8cb7d179e0edc20b8bcf16fa0edc60784f716fa0eb4243805b0a16141c4b889758c6a2ed24b8c3870872129c97289710c5225d2622c4f7181d30be22d8c2e983713dc5da4c0f882e106435b918e97ff134426986b723492fae0b1914296fb121c1d6850b0a0e14345bb84a70c622e1a3cbc4f709a10eb62438bcf00b61e5c28685090a0e2dbc49f8b9712820e8c1d6938b08724b923cbc4870a16141c5c84487895a128c284850b0f2e128c5e7848725c614342858b7c890f1b84243479b8a1a14243cd448789ea370c9bb43ad882e407424383ad0372136433fc67b0cfe155a5eac5f120392f3e5e783d10a162f542868507095e2dda5eacbd5179e0f4428685070946129c5c34bd5979e0f442868507094618c45b74bcf979e142c2848bd50f2f2eb43cb85090a0e142c5d5862923fa2eba5eac5090a0e142c2568baa96fb2dac5bd862916f92f3e284850709462e5c5ddc4a70c622eea5e5c63517112e062b986510aad1e6e5c0862917051e5e284850b171d1e4637285248f1f2fd42338bce88571434284850b0a0e2eac1d18b7e88535134a2383ca80b70e542b3842900b614342838cff08561e443c78bca8f233cdca2683e719d910ae02d8c0f18c610ac15c8c2e8857318c29f80d5006a1434283842b0f2e1c3c92682b5193e0a9c66b8ca901ce49fa3b3c635202910a602d856719fe33e4345850d0a0e181497e842881071434284944880b714fc02d85670f361d940418f370ece2ffc5ea944d007a513c5f58bef098a114c15c8bce8ecf1d9c3c8850d0a0e) (ReplayFast.packedGroup 6 0x21a271cc91304fa20e23cbc385070e19dc3cb441f8bfa0e0c1c280cd083d383e7f084571f89370e05c83fa9a7b17c420b4d3782b246d269ac86f017234ba696c383070a02f405f8d2c9a671abc29546a3819a1a8a697c381070a0fd2696c91f0d4622ca695c1d71281349e15a8eae9a4705340e586d509364bac3e187c50e9a41b482d82a902e1346617c917a9a2f40248d94d1583a64782688cb4b04f227a2686c1d90dd6342e17990649a13074c9cc4d0784fe2a2267fc2b5056e0a8c70a4a0f941e4e9a55cc335157133f6a12842c99f70d1488142d185e60b4267cd033032933d63158a1699e33ee42378e7299db072c27090e68b6b02741ee43198b6a0c641214ceb9142221413a888c99cf16a42d586c699af4de44c14cd5911a2094139888499a34fa49cb4cc59c460a9c7204cbf8bc2174c2ab4cb98a0616b2654d3331ddd2d9e501827916cd329e3569064994709ec4e74b5f93f609e45af4c9f8d56188259cc4c50a052976270906094534ff452e8a2906762ce252ec32d14b9327611b825099332a542118aac990b263c1398a1c81e703cc8174737a07e1cdc3f54c8189ee408a63dc239049d116676d8ef508b2388a63cc497271131d61a490a898c7109c38a4c4998924ea2630c1d328160502624cc4904fa09ec4ec4c49940209e45b24c4593d6311454d4c47a302119c2318e52988b09e45a64c4184fa09fc5414c3d86c2031404e81c4964f0cf45934c2f94de09dc4d24c2d893a125c5524c1b8dc649e260bc44f1ee5305622f8e66982711bc2318e7e981f118c22b8e0e981b0d2c8ac4bbb8c9a123a4dac9b504de09b44e749b5959209e44d747fd8a9a2eea21ec7fd136a10f2567c91104fa20d24dac26f04da275a21ec9b504f22b3a1d4c38307520464247843d0aad2ffe12a8093049d2fee2ed824e811300dc04480a50e0e1c3c3bf876f046214c41c74bf9a0e640da5fac1150c9a12ac2474bef839613842904be58aee2f3a5e9c6f30b312f3e0899348823f196408f4bcd898a187a5e5c1d927e52eee11c8fe48ea30ccc14291bf0ea246c210dc04f04351c4638890fc8437086c0384bb3841a42bc02e8266975b0a9c15a82b91c712eae25981f4970f076c08982f5244d2e1632794209707126432f4b7f85f648220b9c14d066a05ca0bbc4e702ed068e37381a295eb2bd481b4b7984523e12598cb31134e09fc5474b3184f609f44ed40058abe084c12c8605000928965168a3714492c3e234930c95f3063c91744478a9a111a571cc7906ba0d7c15c82a7188246f465c4adf8a2645a2187c34b22c50c3605191f285870a143e387c30e8a1d34187830d034a08b416181f104c92aa637486458bba1832321c74d09da19b40a68311066a4884909906323e6190c32290548827075420948939202224c176892e95430104a224a6397ba08645e949df836606fc09f44c18a4245e426049758daa40b24b8c6eb06dd257e211915a92a30d2ca1d493fa332498a2d6c3f50b5a0ff23d1c18f04a9152e2a2853d0b3115062a485410b31150e2a585430b3109ae0f3826a8e2340bc804429f86c21ba42f986c6845f45bc0c941f7895e07d6040814282d32f743d18be50432013c14f8c2d194e07dc67e8169193a168c3888c610abe00bc0f787230efe1cbc117828503e91e8e4a881690e220d741b0893f04521e8c531493f98c20a7c6168ca7053633123d1c169053e30b4653871106be0d841428a60853f05a40fb918c82d3318414f8c0d0f4603445f2895102d207dc67e8bdd27021c8c397928d127d1e8e3d1895197ba084c630416983ee2f7436286b306be0d6c0b4826d04e207cc3068af882d30d841ae924919d607dc67e829f181a16843d1827712a23182054c03302d202a24a8c55f24d24e023d1c29f181a0d841ae924919d607dc67e8c61270200d4055c0ab0e550a7e63082450f4633520fbcc6103ee0d741b08951193a16bc121801f053e0d741af829092a33184194822d049a1e8e0518c7483ef2f7466a8247193a1c440fb8be5009e08641258c0d179a1e8c63041f799aa091c5ee824b181a318492f803503ee014c49fc3b919cd07de64e8bdd0e22084c0fb471197ba096464e470980824c0c0be90328017078400542a599020a9467d83b31a160a9467d87091a460f8c68b87110a1e144c28a8401127e2ddc5bc842713bd24fe38482a519f60f8c68b8d2308021c442878515127e2e141dd8d35092e2dc249fcd23127e181469b493f854a33ec1f787088e230a9467d870907de1b0c358860c854b0a945fd85658aca087c38842a59a46159401e8709054a345c95383e9194634dc1c787690fba181481f42a59a460ee46858565007a10041c787110eca08443b892ab193201642bb821d19a204c493d82a5188d1c2660b80351a461c2467d8565127e0e443b7870f01aa0294926808b19464a9c68b47098e120efc5fd493f88de115c62392991a591ece8c287f08e13305c01a821f01a224fc68b808b014a1ecc384493fa54e328c91a85650abe33ec1f08d368f67144c28a804f00a24aba152c2a5197d1e8e04481f78f4614c429781f704611e8e0f7879b0e4614cc3bf82308f3748cc0f7478f89c6200a3bac4e523211b9627291d12272200a30bc7b30f45129e69e82a71a75121e020810482c3058455444138692458a1edc1150793)))) (q (q (q (ReplayFast.packedGroup 6 0x21448aa86f9029a23f4948874690a30e0c1c385070a1614344948923094a1a4a37cd155038e107c42c87cf25221be4086888b25222144315897312be24ba3a3c62b11f11be61ab86f903561c4c3a3875311ee23f419e909711cd23de482898105c24cd242cc357038e1c7408688591115235e35e826490b34a447f3885891173f9c4ae4851a5220434083885110b318ac4ac485187060e1c252848c9063108c38a482d981a03623f3c8d323ce254a129c253109a424c1a588590c6a2102129c2530c862142129c25325222152178c3430345094e36c84db04a6208c0e5841f107a108429087cb0bce14341c1838722aa20c41aa82f10fae190431f8625905a479c42242f1870a0e1c334866d0ce2216442486e306964edc26c425384a60bc442a44078daa146c24d8fe710890bc61a6862b10b1094e37391f482e703640b982531a1a20b4178929110aa1904129938d109a1b5420f883d0a1a154c0128383070a0d343788823109213842a8832926460d0c418828525423d7c2038f608aa31bac88042f190b24a44315885484a74a4420f883d10a2179c2868381070a2154369854105e220b4312825306ae19043e986ed0f861f9c42684210102181c2dd8fe705f62dfc8a0814307f6211484d86e30316126c8da88590aa2146a129c88b092a2154369850d105a0d5c2f386410c4a1f4c3e1842104a6146a312c553004a0e141c3866909a22124338866b1062216414a862484a72104129888ba2962132129c4eb09ba208c69b884882e70364129817290d321a44b986d912f521a636986d512dd205e373854084a70d245bf80b923ea1abc0ea834906da00742a48ff904d20bcc106417381b2107c69780a322aa231c129914b1202205c0b9888b0c8621a2445c5e306961a82434c8a504fa25fa0b9c5510c8605ca40bc817048a21a2321c6eb210905ce0e3864302e6222c13e88f68c8741b43e2915b113e09f44b74253a29a4554051841f1202094c46b8643181a23f2321d15b0f8a41b4321832916fd190e8f992dd0c85235e20f890105e2071c0a687150662241c27092dd223e1c4c836874d0f8a46fc29088d70daa164c46c4907870a0e1c606896b22821aac268425385e2071c8aa80a311e6234c606897704a605cc389874d120b0a148fd490187020e141f985dd11c225bc212892891c3108c213892c918f231c606862b1105217613e885c918f4a4443f4869870a0e1c8da84d103721adc1334817870a0e1c8da84d1035a1aac1b948159d620a7476046f1870a0e1c943464391de05248da46258dc60d0c9db90b28aa3154427384ed12c1154643c84df10ed094e129887909be18ac43b887f236a06b48f5425389ce13b44b091b50c5606b48f5897281f703ec27784ed128103ee43784e910f103661c0838501b20fd441c86250d5e1adc2f980d901f621a4129890f038e0e1c1c284d11216244c051831112361b3427385510b7634cc1258249226e06b419288e08aa30e1406c838107e50c461c08385058b178c1f94253870e0e14268890b029e071c489841f1202109436c84e10a421f148368d2f0146094c96b85511235094e48986d909c2071c20f8901084a053c29087c520da0cf48f940fb870e0e1431286b701b2134448585f3122620e420f8901084a179435e80bf070202e4802825b07f6238448d85bb06aa19c40a886cd04a6243c0e780fa84a74f3431240fb8a1a0e0c1c391f909be419c88287c306521ec43e98fff097e11e448340d98c4a17cc48988390d6e1af420f8901017e14341c1838709b60c4448781cf211e1f0c3e787b101b221a427c900512162414470835502a2200c463871c81b3107c48086250be6244c41c8425017e136c71c8311121e423c3e1878922521f1483681cf0bca1b6497c881706ee0b1448d84f70bc6242c48283c7029e094c05180d902de014401680fb0de21bf40384253a3a24ed41948252858b20e426d86250be6244c71c888f0622243c84787c50fda41b43e186d9039e17941c083850c860cf4162890b239216ec1fb464387e2190a349c115091918963128381070a1a4c31285dd1029390605183f6902b20541c0838501720fda40ac4db083e240441c862522ea243c21181cf10d237dc8b986c9123614843e2906d0c851a4e2ee83f28c4b20e4312881483c719b41aa86cd0bce109405f850d09de05cc89b87130b7a078a312c381070a1a4c1f9831189f639020f1c74d0f121f4c312831122524b842b681e29c83241431a891a8d27390448985bb0bc6246c366869301460fc405c8249049621a413381b9036246d4295890b22ae139c89b88e08d27244c2f1891b0d9a16ec7208381070a0fd426d84f309fa242c4348905029e19ac19e80ff0d25205648988391c72223c20f89010bce109448781cf0db240b443488151236456c3e187c520da1fb432185bb067a0b14882890a922f2704778464389da0e041c283870c860fda40ac9130db2107c480842507020e142f183f307ee136c27b80a3121624140a78814918f041c4834643814605cc4708beb12160cf496e42c5883e2404286825706ee0e141c38beb11c224143218629118e0b1448b502d883e40b4480425384a608d4470502d922602e40e785e7084a0e041c283f707ea16ec26d92d89fcf0e0c1c38f73822a12a42464e7f866a484a720c1c703ae) (ReplayFast.packedGroup 6 0xa9c71844ff86720ba43b144b187060e1c31f86410fcd118605f80bd121d112e1c183871196479c491417387060e1c31240fb87060e1c45491e71169007624a8739003902a61a684f4803b12540b980a90f22118400e80fb12ed0076230849502e602a43c88941003a21e401280150de22584272844a81f712540b980a90f2211844a0801d004a005407d844a815312c4054849908c205cc24a894110824e34376894704fe13d2258c01d004a00544a481050e0d118605484970936252405484970b2e22542c8884104fa251a054c93902e61254054895303b614a425886e112b218a44ae444b820a05cc1c083871fd6399c2288fc0803b125427f817323fe00742cb89531a6e253c49c84dd0896234444b82df08c20bfc27a859104f6255a230c17307020e1c7c5844d1eed112e2cb8897170a164487c895704f6036200ec49502e647fc69b816708c234d40b9849507020e1c24b89610866165c44f801d05f22e1487c80d905ce40047c5401d913e05cc00e8549070e234c10682df08963e2c77b8f25026208546e7444b892a0e041c3845d0896400478a8131042a36da230c49502e647fc69b8381070e150424b8feb12c210cc73184611f8115060b981671a6913fe2a084fe8e0f0e041c390f28a83241c0b98d2b093225cc865943289ff24140eb895282e713fc24a870702e625bc2a08381070623622a0c597113e4a443d441738e0e222c0b98497128e1c1c24a838107060f0c0408541111605cc24b9291111e13d23d4c27b09e91c1e2c884ff111605cc459888b120e05ca27fd38d27b2222c0b987070146136c24a84ff11ee13cc84184fb12ce13d44c08949029e072488a833b232d13fe4458173092a126484184f5111e251a0c8c87922ba23ca0b9c17309ea06441a5817309ea13fc43e419189fe254c0b984f50f52257427f8953032221cc0b980d9116a13d44228277067e255c16188eb1062248a27fc1730ff213d20c8c4ff0e0e06440b984f510fb254c3d4c1a3120913fe383819110fa05ce0b98953120224120b9d3d90e0e028c26d849512b21b5c17487a909fe05cc43989b1129d1ea64ac862b12b918562318c1681c3429423a80e10c2a1ea421b4907892e126c4a44905927212744ac485986022eaa383c90510b2241c24b849b0e0d241e42c8907120a1644459c8b312e5216642c890a916f0d4c1ac80d9116d246e05d8d2c9217241c482896f092e251a42cc9071216246c42c492984aa094419f82429237241c48580d904fe2132489c5e70bd2243e494841f116d242e482849b121609fc13b80d909ea4a4445f490b892e2102482c4950e7224144a98907892a4e341c0854907060e141fb93d90786020485e48af84fe09dc4574905927202a624e8959015224062c8859712ae09ec44b48fd8e2e410247cc50110f123de27e887e91bb0e041c1938d11b30f0c0408540918f0bcc57d48b389322502457c0d91169229620f88b2911f09fc420488b892a1ce243ed09309e920b64758beb129d1ce61c183870d251c1e2c889488df7303c7014553843a085c74645318c9e0b4a1b6c0d9116502a694884f4814b02a40528531069e075c59b8383070e0db40988127105a12344a6894112720d241a2884109ea239c0e7862b243e252417c88ce8a6302a40528025002a0414298882d10de25341b6943105b60bfc9ec84f526f22502298c0a9014a1e5c00a8025020a0ca459b882d06da24f443782db026e0d2c89584f514ba25021b6c2b10aa600941c0838508b23dd414b8c55060a0c4c3b2877f06d911661538f4686db3e041198f2e815302940548b3705620ae47b581311cb10d960128015020902a615a80a5814a0db476683831dc60e1477483811db611646f3853101523afc1b2920909e914c6383870f1e6e1dbc1c785310116223a054c3851dd2022c59b80a90262388a22cc6fb1d3e02941b68ecd070a3ba41c08edb04923bf42d0868d06f10db676683811db62cdc01d8e23026204ac75f836d10f9029637d8e9f07023b6c0528037048a379a052c6fb1d3e09141c28ee91bce022c1c08edb08b20e343b7870f1952029222cc025070200541c3844b08b204140c78efa8df70e14774808d0b4e1bec39c823104ae2cdc12c888b1d191bee1c28ee90b4e02341c18ee30df6223e1e684011ddd222e11390f8910715742d085c30fb21f8479b876d000e0e3a373c02f0abe49a40f7436f8dce0dba43ec36509e9218e99f8213278121762e190350fe121664268277116d214613f80d890731ad43558666905b0e041c38f16902f14041f944f589ea20e406c88af0b2a09bc44746f98bb20e041c283f289eb20e406c88af04ee244a161c383070a34f2129c2f30e8e0c4c1b6417389ea1bc206cc0d902e61be4416885110b2094c26d8385070e205c27e9155069231d41a691f505b61aac35786e725020b0c5bf88a4858718ac4bd897311f2468c84783330585205e108881723e92166129885110fa217417d885912a2220a42cc1d923d618ac43f48518826231a416c6f901b220b44288c75069207541b986e705e6237431588d890a3154c012886322aa0a5c3a3482d8dc60d3443181d91a151be606c8173105a094c20f86f9017e24cc948862b125d1be68aa825309b61be42a98025052e1d1c46e8635119d1d1e0ec82f30226329c16a46f9883e)) (q (ReplayFast.packedGroup 6 0x25a40e3814d08fa191c08686710c06429a07dc3550a1a0b4490c86bd2396079c0f282630176179483e866d01f624ec4a2886d119a054436681c7235503ee16892190d7a472c0f281e720fa03ec40f887512c6078e0e381e281f7200c07d81510f6e218438c920e8a3b215c415882f108e20fc07d884289eb24c4464891d1242238c07d8924896312c427a886110ca21d443680fb110113d627a88ed0a37230c47288f511f60d5c32386cd276113d60f393fb0b760934194847d11aa258c4be80fb128911f60e3847d12961b944b4447d829a0d540e3850d0cda1b3473f880710021e340d587d308fa4b8207dc64701f512c649b863512b511c61d983f2879b05642d6417783ce093c12685bb014605da168c2d1115a209c1e6827911090f362ca83cc88c33b3c1538f52889707a40f3834721c50f3616888ad079a22e2203c0b916810f3613f882686e30d2c0f38bfa869b079c187c5e3049d0b460f481e5061e0b44453430fa5220d341b888ab03d222f418782850c560b847a0834b11810c3e45e81d905f618ac46083cd061e22e21e6c6010a850d361b888ab06620ccc460834d10bd0dc60f481e7067e438c18f8321118206b435583710c560bfc45e41a182c606821cdc289064d029e36a80a6870f26944cf849b13410e162bb822721810e0686f8a9686ef005433e86810b010db62d1932c86cb118c2278fc08587139427784eb17790aae0e581c9038e27520d0c1e903ce1a0c1934173887a29b20b7c015037a031c065814515420502085c339066e2922083cc451882328c4ce40a59aba0a9c6b9401d8bba093a00ac015003a12cc05240d99e6e4912012c4ad24010086367851e802b0054a19850101b10056a19879708960054010893d10de13844a04021804213742758876804321e42728960802b50cc3cb844b06ca0074083810b02de22dc258884d10f225842308407029e071c284801511a605cc086871a802b112c426802111e650cc15584f5002a0bd413c889e802b50cc010844b11e60aac27a8365004a0e0400a8387020a0ba449f416f803a1b5440790d9039e208a085c44b06ca007449e886f0a922502083d4330f2e112c1b2801d020e06840b7810b06da24f4420886f1282246c4ba88cf05564dc427a42ab83b20bcc371834306e105be0108fe70a3a24e47f3884510e6053c07f844b080e073c3e2906d28660e041c2816f0146178c1fb41a1a8661e5c01088e711de10cc7f388ea820f0d940838fe70c6224e2083c10708962504085c63106c9041e1b294330f2e041c318893c820f0aac3e3801d0f4a0d9431f8483034a1f0c3d884bd058611bc31686d50216068408387c520da1fd428d8b8307820b6c0128015020a0dda1c1c03124a90dde1c18385070e39c43d48d57027a204c0d880d3083205bc43542c386ca1b5400e87a50c7e120c083847f0fea1e7c1c08383070a0e1c7df847101ee1fe4200865f05b60f0409e81b103b2106441e88e10b2a224a155c7c30f6200743e387a506ca18fc24181a5097e19bc25e85a508fe1fd41c08387108221bc1558fb7084e108c4a382c3123d0aae40d83650daa18fc00e83770ac20e2c3b28f370fa20e6c32f83cd01160aaa28ec385070e20b228dc01d0149124e2198483034a44221b6c35306b20db2225c4af11b9107e36a851a858b19e41a390d283231a347ce40fb82e6185c3c74021a8661e5c01040d987020e142f18dc2815337fc22b8e08804300841c0838509f60b12010c0a900420364424859504f2226a010c0a906ca008425885d90ce2142436f830506aa0e041c283f307ee136c28080a301b21b5c0c88713225e1f4a06cc6ed09e900862ec830506ca0074010854f07020e1436a80fb083e21bc2a484e10f8a41b41fb80a3223a457419480d90486093a20fc5d907020e1440b40fb8bb20e041c2881706ca409c07d8fe710e503ee26e8365003a072c188854881530d94054894712de25948138fe712ad02a643480fb127a258400e80a910ee072c27590d906231f1483693b4815302a413f884881f721a41aa836507060e1c284867101f612c44a089130fae1d5c20f88d323ce254c21987750621107e284886912260d9425887d70f4e250400e8173080f3f9c4a9431191f20c420b9c43326fd03ee43480fb0ce214241aa836507060e141c38841204e137442281730c82107c3e987c3080e10845be883c883f179c2f4883d083e20a207dc1510ce214241aa8365003a073c21394110f8603ec31f92db089503ee07d836488971f4c2f385e9114a247a07dc509115e0074a0887cf0f86073c1c183870a3a112c3e986390926041c38e80bd017e03ea225c5e70bd203ee225841f01f5147600e94110f8619043e985e70bd221441c18385070e2df4458436586ca25ec28e88bf04ee215228ec36512f61bc406c436592920d943cb863513010d9639c86f912ce1ce4280887f029e1c1c4b981cb12921374161892f003a0d9407f88310e2641b43d887c521b2147435287750f8210043f348318bb20e041c28e4102dd1fe61c0838708de3eda3f3c3810706115c72f47a987060e141c38e6f1ce210047354707a71a1c1c27d8739930218d44a4470792f6452c27a86f184fe2152376c1d9061d189619884e11a45152636a92ea85571b5497587c520da072c270814f259e0aac0b745419c26) (ReplayFast.packedGroup 6 0x25e242fd38d10ab00741a5830890a3128c66a826d1069128e05d825704de335223ec4a308f92136399813e80bf018c02f48498b1a16142ab416382c61a0c9018445064521160e990c90325210e1548ea69083032c013483d864e071412e910c8983053c0e584c0907710949a640ab81a200bc05593aa9063122c8dd865105291c7e38f839e905b019c013431b86360d42196c6d7065a0b8c3209324905300b40384015802a3182413c015197d208e00a91b68ffb00543fe481f802a2a8233fc0150cfd207600a8b8082c300540b0422f802a08ba40dc015280d205e00a916e901f0054a0d464b802a192a403c0152815200e00a9144900300549f74589802a16223fcc01520f505b600a816c8fcf005455d47c1802a4b923dbc01525e91ea600a92ee8f3f00548ca41fd802a07f23cbc01522a11e3e00a905e8bef00542fb4779802a45c23bac01523051d4e00a90dc8e8700547f2473b802a422a339c0150ce51ce600a900e8e670054806471d802a4042013c015004d155e00a85568e37181494947198d161712389c25f04a11c1e0f481e505721de237cd02306a10c3618683f68973072c25c436588be0d92129c1d904a50a1e01e9236821304241434077819201da206c55508190d5e2aa83568737056c1cd46f18db61d0a372d2ed14c51b362578b868d5319dc9c946a58ac22c3a337c6eb1bed0a7e1798bca82bb143c14f407382ba01ca334c05b186d18e602d8cee8c5b016c5f6461780b634822f4c05b196516fe02d8cca8b5b016c65045a580b631c22c0c05b1821153e02d8d248a87016c687453180b6346a28fc05b1a05147602d8d1e8a37005412b80bb21f513d60e590e689731b3c87544b185d22fca206c653273d101e26f91da86af194c81c434d865628da199c0cb282d0cb636b93a4861f44449ac430d87fa13e41ee430b8aba16fa184c0bb061209cc13b891086133c9c05d430784e602ea00ec34d00390b064868835084623fa0bbc6690cd619b49e8401d803a0b042038881066e05da160c33902ef0b040f380bb03ca0a9c74b82591d0900760bb859700390bde0f481e505ee14c200ec01d123218ac48a42c1817607a40f281e71e52096478141f380b6337a0bbc177003a07cc203886683e7007405d825704da33520bbc177003a07cc1608307029a0c2446f4307803a05dc0f982c103ca0c1c3a9830911be24348fd81cb09da0aa4a0a862b118a2e1448a43098176079c36881c904da2d041278889113a028c2dd91ee860f1c5c00e817702ce4c1c0f982c103ce0c1c4868e0b23e50c1e38b80bb04da2d04186889c858307cc00e817702ce4c1c9c6830706120b0405d81e503ce3c4412c8f32858313bc1608902861302ec12b8cea860f079c94783f104990b0613680ba82ef05dc0f9c8a301760074136891882ef07a40f3831f02ae00740bb81f30672219a0f9c33d02ef007405d82c1060e07cc0bb42c1858202ec462826d110d0c1e0f28e8503d20b461538f0282ef07a40f3831f02ae0684446889910b61b440e48176858307a40f281e706420c7c35a9118803b007417d81e91fed0afe17e836e803b00740d18542803b079c00e426b822a431a0f1c6af0362419207dc71510ad02ee16880fb017612c416084230a36213a05dc0fb09ea0b440f181e903ca079c90c907d04c6209435e85e50d5e1adc42780bb0372472c19391410db220d40e8882f1056141c13582bf060e215c16e8e3d09d220fa183c34f10420b7471e84eb107d0afe1ab81e903ca079c7a78f31057e3c3a135c329080e0cb20f1c2d103ca079c18381e3065209ac90c82630d5e06c41b988df049e0ccc2f1891883c70c1c07d84f505a207a40f281e72432098c35786b7037206c419381e3111222341b991f50696216c38a88a283c70b4418392190d7a472c35781e3228223120f1c2d1243207940f3907d060e03ec184891103d21adc13181b9064e237c36c84f503c60c3c1428f4f1e0a3cac16d8357017617940e7850706022454354862b061624648e7834f0e66219c97c84eb12050c3e0f28d8886134d5c90c41e3a4321abc0f188ff22822242183c0fb09ea0b44183827f03ce0b0428d88a106120ca4197830f12f90c2605f81cf03ca079c90c82630d7a179435b81b9037a472c46a830905b63622184c6db06a61d8c71e91610ebe136c24a878d081e10341cc83c50922135c4aa89630c8e043425c430785a209fc0f481e503ce486483e82630d6e4f4c47a42c183c607940f3907d125503ee07d82d109ea227428d896d2432212c357827f2282243215fc30706120afc16090a68a3707940f3907c89eb0b440f281e720fa08442a1929109ea213c13c891089eb09ec56744b181f60b440f184b108fb11f442544b181f60b440f184a3884e1094493432d906a20bc196882088fb108441d426b83d2079c18f832103721adc13541e3819a17f413540fb85a24864357873b05a248640f281e704c606c4357852b05a248640f291b303ce41f413180bb03621af48e581e903721adc19386af0bca136c2e48495225613cc25184f50a3a12c405183f1049e0ca407d893712b623a440e887103c6255207dc2d1243207940f3907d04c61af48e581e903721adc19385e501f623b428d886481f71434168921903ca079c83e826301761af48e585e506aa03ec440897d11b6))) (q (q (ReplayFast.packedGroup 6 0x1e6438292d3256207c4027859300e11d3e0988bd68dcf00a423e46b1985a2aba224cc7708ea4ac2014c7770dce039c35882eb032a0a9415882ad18be063c0ca82a50a1e144428181050d0e00a4024929918ee319422484570fdd1ac60ca82a50ec61ddc94c86e701ce0ac463b92b1055a317c0c786b1026604145eb802900920144632807108ae4812358c77705621d8c958929918ee0b6c0e086b10a2606d435f874f0cce11d432e922715491b9e14e86e68ec71d8c3bbc2b1056630723b1c2db0d7e07040f882d70ec60eec158829d032a0a9494c8c7718ae319415680e7237a115c62f9231060a0c4c34c8c0518a6427464347638e9e0b6c94c82b118ee113c32e81c1036a05141dc8c670bd61ddc852474f856231f238ac715007600c45e84715986200b45f347078a26145436846e78562315a368c575075d1ae623a85eb24823222338c25504a208f41a84647843e1b9a313c2ff06a1184e1538bda8c1f2fdc5ec8bf10bd711d482b45d999ee325c5fb82151381164e2c98bd704262f622c9c219043e313a2b6c5110a260dc483f83c7187d13962898511198241fc69844498c1e18442248c768983161c2ab42f785ee2dba25dca43147e126c523444b996232d42008cac832b1ac435c84db032a178c34d4195832a12ec22592a88977143c28882c3097613742718a588977144428782c314a613a4527447789ba138c2728a590bb22952225c1950a1e14442258a411485112e2878511257910162118b3c86ab01e401341bb8c1e184430990bf196d06561aa84db036a06ec05c819486ab15b41a792990ada0d5422584e3080a13041a48477199e117c09a8d2888ef143c5b186bf05ba0ba41738b17178a2ac49908593143d112e20283550ada0d3c288850f0c6a2ef2202c3550ada144427484dd089610141a7834916b9112e2898511069e2eba202c56d069e0d5424b84dd09d215b419485110976458416d82e71556128c20282dd1621101628886c30d7e462c1398ae486ab15b426d86b10a1e144c0da86bf0a220d545cb8b8f23860d241a78b2916922e740e8921f160218ac5cd82f918990d562b6832909b6143c28981b503761afc1aa840508ee2e5405c91c3069206545978b510ce2074436d82851612112c17482e717522a7c99085931665112e5a88513172a1b6c33881d1050a2c240e086bf0ec61d643a6905b05060b5416c90f70896130e24d8ba888ef0d3c2b64405869e2e8a1aac56d0652136c2878513036a06ec282851509be19ac5b78b910172470c1a4819516562d2c94c835502a21b442f587511606189c0f890fd0c8e1c1c22582c90c66101415392b0880b11d42008477080a202c261470786aa070428286bf199e0b546468283080a11e43a7905a8c8f3334289851521fa4a642258d050a26143c5c884751a3918ce65b84751959189e287862b170a2e82225c2c9026a112c63e45eb8a1e1afc16e82e716062a649908ad704e627a22b6c4db036a06ec05c81988983143c2898511176a2ef42198ba28977145425d84dd09be2dd421189ee8977144428a84a308464b0a251c9e709d227e2142c64705ba0a14565836688fb31f425d8c1c88970a9c65d43c7857231da1b8d2d518490d6636f917e86130cbc83043079d020ae472142fd813604dc75542f7884610945cf42c196f2371a13ac27304f229aa08cc8310232123207cc19d17d5002e07c800b0be2191413a80f90dd602ec12b885084eb165407c41dd9bc20a9c6f641a1857238da0bbc677268903ee0bb872a81f303ec07c8853003a0c241a5862b10ad03ee07c801d01760c2413b8979069618ac4be40f9a5220c22005c00b01f203ec0d081dd271a09d421180bb04de165444e4275801603ec0d080f903ba02ec13785951121077649589110846466c4b641a1860e03ee07d88570c6a20fa07dc0f9109e0dc400591fd01f2213c160882b017503e6005847d01f203ec8fe885681f703ec300830881f7420c256886a801702ec005827701f505de381807081fb30ec3c2923c81f703ec00e885701fa0d2c41a40fd817609d400540fb801603f405d80fb04ea20d4430882109461c5441740fd8016180407d884b01fa215c18480bb03ba18ac42991eb04e2209207ec60110a903ee00580f984ee02ea005c01d01760bf442f82f701f603e400588f1067e09cc486400b8176007407e830700160cfc90a826f1111002e0e78507017602f400e832906b2206447f88df0bd6068422589091232053c270915b0d9e05dc005910481fb007405d8865067e09cc433400ba0ce1f0c2608ced0b421f4c319800a81f303ec17b82fd1042212c251882e8017189c38383c701fa03e42b6800a8947068442384e1029e0074194833f106a1b6c71e82b319d903ee17b885f05fa02ec07d826f04e6216c251889d242a243242dc867242a216a251c0bb01f609bc42f84a306e21c5490a88a2894703ec251885e81f70bdc42f82fd0176208442580fb106a20ae1368595104903ee1b880fa85ef217c17e886105ee128e2ca84a285ef007405d884b106a09b41a2834f104a20bc42b866d10d220ac17b886b8c56214a434c01d065202ec16e82851e361d8a430c3490039217e00e885f10f60d24184485f85fa25b400e830906960cfc4be871511e90bf605d938d109e217c4be830904de0dd445082fd0c56) (ReplayFast.packedGroup 6 0x6963e387c30f4a1ec423f84810d4e069425f48738dba21c6339869a90df1ccc81d486d85c22bda435c16109a921a605883f910cf027c12848658d5a1af4306486184ee1e6a42fc7fd0aad216e4d9826d13a9215e82681ee90ab181406a9381287a10ba429d04d0e31067e06a8035033e212a428c3132491123638e848c909f181438c484b806a037a423c6c10d66199a04cc09d01321732036c5ed00d9210e75f82131e1920fe777883d854e3d8a41acebd04263c2a418c217043a3a2a417c2b91cad20ae2be8294904b1a442e248219de63bc43488eca903319fc26b48138b420df42ad8611208e410a2f5d073224241fa06dc47501b6184492185ea90170e3434d835d06a1201e15c8cc48fcb057c0ad80268fa300ac63747ad8362451a3c7c35f022607123c2c2f90c9e12cc36e86668eef2eb44218e188eeb43342d783f68dc30c4c839449f88ba127a294c6e109f614a23b1c06100ba0712385c70b00011d3e2ec817903891d06822845508d2398a39dc0cd21291c7e04d81c483ab07540ab834103251c5612f93fe805300a441e405f8052017a17ec02905f91c260148c3c8e0f00a466846e7805233e2363c02919cd1b0e0148d14802b00a400a46bf80524a0a358c0290e111a6601490ac8ceb00a4403463780524fa2319c029285d184e0148ff28c1f00a49d645d78052175a2ecc0292605173601490328b2700a497f457d805245922b6c02923c11456014878e8a2700a48f1451180521dd2287c02922cd015e014805689cb00a482c4451805219d2225c0290af911260149088886f00a439d43c7805240821cec029203d038e01480e2871b00a436341c5805207121bfc6b115390de6325866686e3181432342bb80b2089c89642a5867638f20e0d04d208506ee2138a92836b15bc3e84195878615d42cc40dd8a7e1662055c54d07b901b62e6860c805302ac014813500520f0406e8c1d0ada116c0da802917ae0144016806d0e0a1dbc1c683bb18c901b603680d718e503762b680290776037422b856307821c540da819507221dbc3828436836b00a40dd83b7036906ee01483b718cd06d615c8c32832b0ae45e840dd857230c2014c0dd032a0a940e081b506e204fc0c7837f015600a40dd82bb01ce0414006839d08c60de43838c66873b1c1c67443798e0e04245f4920719250aee1bf83710d7e164c62b8cb70c2632ac1e38c8a837703740ca82a5031e164c024810501ce0ecc656402981ba065415281c1036a0dc409f818f06fe1afc2c985130a2a0e6401481bb07be012408280e7196e18cc225844f16d500a606e8195054a063c07b86bf0652164c014850f0a26144463b82bb089e11d43a08b8f172223f451f41bb81ba065415281c1036a04fc0c780f706f20e64288850f032a0a94281868701ba0ca42c985130a2a32dc3098cab0c6606ec227856300a2204c9888b8f16d62e4451f876b0846053c3f28ced0daa18da1bcc5110a1e03740ca82a5038206d409f818f0a061a1c34c80ab01ce48c4082800d0212164c1bc84e5180234041e38c9a86f349d41ce8378878f0854224437997b232546488051262211d41bc87650a664ca21cec3c717ce33cc1ce92c50bd50f1e62a89c10eca08543b8860e86ff0dc406e80ab0b2606541528cbb18fa1b9c621818f01ce04140068049021217621b8c0ab078e0dc40988c4286e311441e380ab0d860dc42b68c1d06fe184422781df0ac60ee423e8c331842014c2b7871f186200f499591ec8e3f0ee46198195054a0fac1ef8c4b187230d42d084010e3d1b0e09880aa88a302ac09883c7188615b423a83b918650f1e35f83c70dce0ee422884750572319a228c6bf078e114428785130a2a2dac5c886c308462792373c2b918f91b0e15c8c728a0b4b242f54449889a487206ec0ab01ba317c15c8c2b089204d4672444981ba317c15c8c2b015604c4224447d80b20422224c6c3089e03740ca82a50a262f8c2248cd907660fb466d8c0b19c211d406989e4889303745f193110ede1c1462f802f0a2614541ce8c8f21fa336c21bc21f24a50e76017804f042a01c206ec6c3056a1d8c63282b7183a164c62b80ab0dce10dc3b28771073a313c11285770592430406e443781564c443a7439d856a0adc37386c301ba0ee42f58c668213089494540dd856a2f5c36182b50ec631940188457056e30742c98c5701ce2f2430886bf015600a40ca82a50a1e144c2829231180a11f498887650ede1dac3b887990e0a1eb43bb92b1189e112402890a5059224d457f8437073a2e44043806d0c82037408480bf039e49723b1c2b5056e30740558029032a0a941f6813108fa113c3b146c38d7e31dc15a8ce28d7f10c494c856c815700a40558cc3056a316a055c6bf015609440148c5b0b26329415c8c2901ce065491882a48d7f00a40ca82a518b60ae434c8c28815700a462d82b91852164c6528313255a151c35f81c1237a0b5c9538cc901ce1b0c12282471812334c0558bdf00820164113879f2261164e2c980f705060dc22c9c28306e200a41538c5b054e1b9c2c98c05253231dc227813117ae00ac3b18c6526221d943b787990e0a4b4c9588777809e01b40698c728ec72f5c6028195054a14541ef83b318e631ac63380d32511164e0ca82a50262164c1f68c648b272f5c94c8c77089e00c498887650ede)) (q (ReplayFast.packedGroup 6 0x2a4e1288a9304a924c61a5825481df03bc075893105252b961578e6094c7298c7774adf843a2702567cf711d7a20c44e04acb9162094255dc33f2491290e522898b084e290a223c44707b92ade54c8a9b084e2672555c28d05b12a96262844283c710640f184169543039c7fb4a9f85460ad47564a978bae232a549c23506a129b6039850294c727047dc4a5f883606ea52ec419082e47640d881bd0e9123566e8829686bf0d7c46a4a539a2e4762102c23904091dd62a2853d0ee9292613e8a4894a31af435b86210f8122c61fb88b107f903762a380dc949309ec4ea483b933620ea138ca4904e209f44dc4a49940609bc5774a3b9476263c2118a54948f284c55a8aad097229f2515ca15155e2adc5158a7e9337266c138827d136d266e576826f140120ee6178ab28377266c64c899b107606ea520c7c1083928fe2fb8268899b133426383f4946f47343cf4205840a155a511c8a31005285e72c846d1f5128369a0857f061d27e63f59019247927960d7819291e3145c4784901857624024eec11327ad05be0d8816e845f0074117467583a619d2452c46711491a9e30486a692c3157c61d4823a432208a3fec53d0ff907f600581fc8e87002c3a1494792c2251a18bc61d062d19ee00585888223109488b4077822201da039c67b00e5112e0f8844a8f6700c43d947378aba1cda4dac0f1286d183e0e994128b5316a430749b3a416033a4d8c093048a4944147c02702b7056c147499f933e119c60a499f9f8a11b473245b9801616e24bfc24507ed254e4da897e8eeb15343ba48439086254a4bfc97f15052606490921092ff26741398a6892fb1ba4862497b856a0a8c7584979843e371a4bbc2d527661ce24bac01d0f2e225a4b9c2511ba2090a4b7cd9d043e3af2388c3b70e211756304860b0aee17524b6cebd243a3dc24b5cb51067a28ba4b4c28b2491200e9d9880287370e6c1a849678c66123a4b2c34704850c9675a821f1b290a3e00e828f0649258e07781c481bf037c8b5904292c3085c5ee4947928e2f720afc01f02be4afa4afca7512b64584546895d8c562a3a4adcab10c562aba147c23d051e0c8a0b6c6c502d925661a68b268e3b1c7424745b98ea616e204dc09b0485255e31f8b828753008c1d448c5918a43b43a04955945a2c82255c26b022a12ac1dc814492a73dd44e08ebe929f1d4c1c646558caa0e322e5c35f0dbe172c30644b9866a12e24a6d3730521252e4a48d6104323a0a34fc6df0d3d144e2d883e70a252526109821f043a35d24a3c21318b120d675b82131e110c5e18b8292906320c441a49458b16155a47dc8fb1afa084c6b7482f905e3b2a2a9c553108525066d0821f1d7d24f660f903e91d71ad4475493b97ba2f8410a8c5c927315749ba85c288972f742254937a3e2283249ac4451e2d24ce27584e9142d11de49984770586293a499cba3172e137c27384771485144e21f902282db05b401385130f6d24c61ae81c4925f01142ec492d89ba294a495c063022a0eba493d4272625249604e816107b91bd667e908c811b169c04684010dea4ad2491c733004e038c0a045d586be155c451857d2771079e0f3812301c601240e280670136009a2e5c5cb0baa19cc46a491f85aa247c35686bd20152486158934e923f228c16a491d83b24c2248dc8a3227d24660de81b10f5a24561e08140922706f4165826892230b2c09f490f801a412a486c8ab07f9242e1e0822a921313cc95249079a9a241606b8e3e920743249f98612920307641ad905d2136184a47fc489071916e62dc8556827b06cc0df813c91fb184c11548fb843e086474748f9a60a0ea490b46818d0219f442448f7843238b232fc6d30cbd22fe193867d117d184e2bb861291eb28d41708a2291e7097c11548f1977e13b426f8a508ccf1af4357866691df207c611851281e703cc81b48ed8d8206fc24848eb8b722072474c67d064d1a0e341934291cf2b6c3158adc91cb18cc85848e387aa4072470cbf9205d237e55988dd8c562ad246dc01f019d0dfe1c0837e91b3112c30948d591460e32469c05d0419206e00b881a91a312a41ed48cf8dba175a466c78f0226097416c48cb88960832464c2cd071904660ce8118918b11bc3a045ab8b5619f42ab481b801a206a32acadf0caa155a436c86d16c106960d2841e900f331440393a29187262c4e789e926f227ba460c4e316b1128e25184dd09be27ba45fc6810aad22f60688fe2917307642ec48b793ba10844f448b581a20002459c67f278522c626292a4915f4a9427b83fc915b376422b8ddc91572ce41fb48a997422ea42768a46914f297c2748a56914b11bc2368fc49147195c3298556914319fc0b084d6913f304c7e3489d95be4332373c1d30dcd226e06a80d7094d226604b80ce912f074c0c94895824a04bc0e24893809e035c98f488f911e37ea448c01d0dbe200434e488f81aa03446d542cf83e22f742be82cf0d8e155a446c6dd0d39222e10688170e72071240dc019103522262ae8cfd0fe1221e546849b1509221621d85029103089486b487f856e385a3cec1d30f3921f615c8e44851f0a3c2ab487b8c9610da43cc0d71fc521de76484011d8d21d609b81270c6d1ea609b812703890bf604b82fc8d4f4ef43d440d9806201bc06c86fc897f1c0c0004481902e071223fc0e7004d) (ReplayFast.packedGroup 6 0x1cc14848ff953e4d2a0c2c18502fa0712263c453098e23fc5c84c2982d2487462e4c018c363004230461b9852186a61ccec5054e3d3261bd1bd15f618748ef4c35986218ac5a78ba504fe27b2619c73905b130c65a88ba704fe27ba616cc2d08d250b2617d0bd0aea0f0a5c8c63321690d965c88364985b50ac76e4c2b88d211546db4b2fa7ea2d441958b2e9723117c2348b909803117c6004937926e2a62614c45f08d23e52612cbf5205e0c0a60bc115091e1ab460b4c219ade034c6f44321a52a187c190436586ca383a30dcfa908c63e5a190c321063e186c9b64c1f9fb6115c7dd4c1d82b2134a460c8c116c5293e52c84e3149d305e35a86bd0ca92b6e56d89ed04ee2e9260ac19902aa1e5a608c62b115125ee4f78add04ee2e9a230c97b08c1302e078933c85470a8c6af4c098c3e4bec8394c05806e37925fdcbfb18030a8c6934bfb9ea20a9c7664a39947626342128a38852b1ad435e86c10ca903be0778294972b2c0c5d14b9188aa3efa595c9350eed130e5ca84c317452c0e5818b9116561d445cb4bf9905e0ad415b8e1e97e3061c0bf870695972b2c2e14ba98a7615142a392ad123521165f8884489b319fc26c40758b2201d2583cba905d20b745834a118062013c92a477b8ef62da2456ca1111592ea657982e1169d2846237931c93630404081817d0a3622524cad13314e9257e7b884571f05223e2778a1090db477497885568cf70344815450f8a1e2f845d4451390da0b741748b148963223c06a80d71a810236399806680eb08ac4a4891d0cf629d428985dd00ea12540468b5b07fa09544cc8995134a063c258408d929208ac48e867b14ea177403a84950172023483e917522e608d4122894b12aa257c06b8d94811b247411589490cf629d405c80b70bba01d428985830b160edc838810501ca4e4436f90290119144e115891d0cf629d44a481430f5a125481285dd0a262d6c1fb825104aa26644ca89a524920d14258c6410962260a289c00b123a1eb4812822b0cf602dc05887331292050c8648a750b06162c1db8067212a023436f9390811b02dc00580b1004e02e42ee93eb123a01b4306855713624f54127808d0a260d4233dd1330ca615cc33d886497ef026c26c4bf386ba23945f547318e6217125f8c0b3015a1ccc85d471f812e1c7a5d4c50f17512dae1fe8b6b07ed02d617582df160d02be05a80af0e652fb65178b4909ce2d425f4c98b13ce139c4f7430b88d21a2c1854be78d1a1a3c7c84021839e00825f1c46f1ab10c2e1858392861326844cc89a70612265a25cc9a11306269c25c899697bf26648b089a0929726644d08cd7134d02364a5808d13823dc46cb8f790ee71dcc1b84afd9fae2bf44c34bdb806e486a5dec5a324352b2e81a838e94c3128c4f4489da4962272185d0350615289e018803d1ac1023675c8e951d7a3a0c0468eba85c709cc1718a6080eb4e3403a49678c2a3e22449d0d10aae20744b344418572353a102c633088101d603a8577179e05140e99265176a050c838912d041a162c88982390be644ec11b891d0016081448d83570afa011436f8dc0866b0cd44168d9501ae3da2416d003105a27c424c89fc8f3b17cc51b42058016081488940758b2201d22f6c29d1d510ea6158829d1abd01d603a891d07522f6a03ac9490bda01d41d9886523720dfa2f6c91d07532ef453a425b9e860a9c75b40759292162c03a86df24ca050c4328359078640a4228825b075101d62c1858b0286252443283c300ea17b42f8892b028a074c1d4c37f21420ea47f68aca80eb21944a493eb123a18341bf913324ca2ed484d879d00ea42840ce889306462f7c193489392aa0d444494335869a289c24e833497c308f42ab48939ed23c1c6ca8f6711263dba5efc24511612f6e7c78da11f0a035c5ed83b31efa2504a048ebe97b73684546cf750aca3afa537ca8d04e629ba5ecc21d044635aa5ebc0b700952dee2f9882290a7157c42981ee96d70f4428149f5905a1fce21187f3093a125c5bd482d893a125c4fa47f39716108c24d8b6a814302843f3882c8b8317040f743358fe60cd25e8d21d1ecd2e065c08f44979701242ec4a7794ee0b745414bc980921fe25e1c1d90ff12efe1d983f6977b21948994bb58362441a5bed04b129125064a08b7d044625025d9c41d019644b24a4c94b12924d1a5add0a316b52ebe2b490d69757228c16b4ba9a2be155a5c7c57717652e369dc90ae97134d041e14b87856a3da25c1c3d307e52e061538ebc96fb08746b64b259b461a2c6d2487d90fa3ad251ac0eb052d25ae3e08416925b0b0c274892c866b28d4592833516d1042e085896a93f3381c4fc8dea8a83150415c8e9296f3118c4cf4b6f861a24321a6c34d145a2c7a5aed31b22d92d0622784671c41278e11c88a2880b273c2028b4a918b23144f189ff084a2e224f1c421084e278a59ccf571db52cde1538dee96530a9c7ad4b279dea116c7114b218c66212258bc2a71ea92c461538f58961f115c7764b09856a0a8c7544b01889e380257fcedb089e3b623bbccff0eed28d63f98a34915f22bc1fb45798bfa15e2076c3a501d927960db89e4830306240c081c495ef1f7481e4a2982c213622dac1590b69258e33f84d4918b280c5e18423171903ae07589628e8323142368740867b28a4512833d1661))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e04d804907d60eec091812d0bc60fbc11282290ad60ecc0b18067048e29542664067982a3fe403341638136002c1dd80490b0e209c1f5852705ea0c042f183ef07c204140b1824709c744f41a84163849a133420d8162899b186431a8b32894707ec3cf41618946138a04dc5670016026c11483b9027622fc1ad85a9014e303417f80dd212242f4841807d00f20bcc09b81270262238c125824706d60cfc3a1859305261a144038e3f02c213340e28f1701ea2adc4168841120f1fcc62d48e381ba1ddc5958bf905262adc8aa899b04e318ac13848bf813608a445f83b904d604ec0988107126a237e40384631c7522fe005809b045204ec098856707720c0c2a59091237622ec49a8106917730a418148b38e86098c0dc88e8913b256411a875491270d840b9482f90821072415cb171dad1eae0b084d88e8308dc454473d804e2104471433d867a275a18dc35106ba0c6a0c9c6b103251b1e50789368c6700bc035427184e229c455a8277134d0c6e0e2831b0719188e3bb813517f5186645d873c8a571d0c89e88a8869b03446aa409b813612bc1a692f701350d3604d93d901360d341f89442869b026c841834c8a1f0a9c6c7434d8136178c1a68247185e089487286af04ca0a621a6c09b2886026c2f1824d045a16ec26d90e5030a2ccc3649157069a12c4618898b1572271a1e6c1b10a55029e40e91b88137026c05c809b0496178c05382ff05e60bec85e8575078604d431940a78136092c00e82490bc6159c05386650cc619841808585079a1b1c05880b7104e31ac0b943cd82d224ec57184630f55029e04d82490ace029c84893af0799029e04d80b701620fc42e985e30492092c00e856705b608942c382f5104e029c09a8741105e061459991b31881029e00e83c303aa0c3c05341d5903a23e2062c0d701aa34ec4e08d4281371864332850f01ba159c84880c506b616a400581350c460d2461d81d5144a093451f809a8c4718642f180c50a1e0d6c332909101ba42f409a82f30c660cfc1b582930b261a14266862311ee241ca1a462392b6188c71f463381ba42449c8863311f61ddc149819d22aa23dc608897a8c670f94281877701f303e4149462391be109c632461d8432084c6b54619818a4a44617850f85f60312242c48513822c3a242cdb51dae37fc2b180d1233910869248a5c867b10844ea40c5818a178c3328294853306145994295986a061631a863116d1058e11a8632818b002c24282f90cc2198c0b185e30ace05cc2c28619030a091c13181b9018a032489a879706a222fc0ce8c2516b20f0a0c2c10702e646cc0058827049a08d419e818518020a641b2418583a646cc1b085a90ace0f0c4958295027e09840c2433d820e002c2b3833d0a1e311c1e188b30a05186617c85ffa0120f0a2d5c98704fa28ca2b8c27904f6263a287c33d0c36041a242c163185d0f36132817282c7165c2f1822502c6091c2e983cd08ed029e50f88110c462c341e18399014d11de408863116650f36005856706c209941318571037206f406491350cea0d4445f87b5182e0c3c1e141638b2e178c377824d0b5e058c1e682f503a6313c1f287a1082b16bc0e98c4f09f200742b385870786209c20a86a7125604fc449817d00be1b4220ac1d308560e9c28786bd0d6e1b1420a86990c42253418e823b12e90f360b185e30dde074c1268237044a46cc1b085af003a159c2c3882707860a544958261027e07140c283cc82c70bd463785e30dde09342d7801d0ace161c413861907ea0f0c92592490b56056c2ff889d105612140b18c0117f6118428c8bed17d209fc23b45ff882217fa30cc5e3049a16bc00e8587104e0bd463786ef0ace0f941e184851882030c287c01d203a06e4063850f0485121647f8bf90c3a186409191bd24d604b41c6831d090a17fa637c5e3049a089411a91b305ea18ce6208c6e852b0d843198c5312260a52147c01d2492027c1474c7188ae3732635c3c311f20c3a3d0cc6b15c5121620a81c4814f190424d810d090a1e84053408d811a009a637cbf9237a23fa635ca1f102212745994c6799ea285247bc8f722ed31964d28c618c56269a499c933126d317e3a192171153146c13144e393d227fc27189f6914f22a445384eb09de2f1260ac01d182a183a62ece0d01a2372262dc27d04de2b9a62cc0d31fc5236e83885d911b6041262bc811161a126459944c78c66131a629d07704d12f1e8bb80d111592da65e38b6904fe281257ecb4f04fe2e923aac75515f9313e0cc90ab0135313605b8026989700c401d8d488f6700243d94c45815a02cc0134c43815a02cc0e98797109928261958a089853228c2474bb9a16a47dc2a3881896bf12cc1814b59941a1d0c2a3830e8e83042c4ac83210e812cee5248b5e944b06e40d8819291af235c5124a5584ca1d0c13186bd0d6e146c0738b3a91830b0c49688c1131a09fc52a4a6198624d545308b5904fe2912555c51b04cd28b685086c1182d28963a18263037a2aac28d493b86b60d744ac47ab927630a224fc7ab093d25665128a2d12b11086210842713992d6627684e717722d6413f89f6967f109459f48f1884e23c2620c8c50c562782420c0c7108130fe3f3813e931310844c4448fa7c60c0a14ac295091d30f622b8ef4916746f483888b30da130ee09a88969723) (ReplayFast.packedGroup 6 0x9a42d4432182fa07541f5839707de002c43e88f9154204120eac17d077a00941f5944307c20fbc08585e103aa0c9c09a91010d5e28ec09541d5a41224d40b98a5f064105f608580250bc2026c0ea819500fa01e40be887d241205cc7fb823703d1075604d887d004a026c08585e10266068e49a939082fb283c0858025013648242f0824d016e05cc8488a54821700945bf80670102174c005822b16ce07c45ee810b07de0f841dd83b307d609345da944308320752085cb7f00ce02042c3822b02fa0f0c08594430d9a43fc1f2923f083624aa085c00b02fa00945bf80670102068c124814304561bbc19988f90422133444e807f0c36042a199c0810786019484d814303e22f742c385d316ce17841f2833300ca07c45ee8503136210e422284c7123615e49ee4333849202040a18ffd0f2e08dc20a41d58af62caa0d1c5870ba62d9c11585e1049a02dc05883c3081a075439c417d96fe019c43e802516fe019c040800b0ba62d9c2c384af076e068c124817d07ea1bbc115812f024a0dbc19983ad20e2083a1d6c23507590cce19985a886df17842e9807f114625a416a41a396fe019c115824d016e02c41f4840d0d46310419040258bba00940d18066825724b45fc40258bc60092044cc5d1f7638340448f3c804b21f4012800b0b220dbc2cb84b31072159c2c287910ba604ac1f783e1077e012447c909b020a135c07388e28257041c5988364804b21f42c885d30bc20fac1f283f1001621242c285970c9600941b7824d0966199c423800b0f6a01f409583b900f21ac420b8097019e146c3cb8a6c8f6b0f0c0b98ff70642106c3da81bb0e22252244cc25d1131271e36883c293630f94481c4d90a0523e60e981031ffe285c03c8144874b0e9452048ef893a126452548eb96e627b42128ba491cb23944e08c2091cb36ec0698e04917f41c489f93dc917321f49568ff6827b0aec09e488ba3aa21f23fec49516f11a8e35188be8197032c8be43438686306a23fc00b0ff907a60f4847e8d131b2c34441e78262079a011c02311dd1d3e0f2888a8d4f14fc47c402986ba00a22dac6bd11d504f609e8902859f07a4167432b808a1d3a142c32b050908061ad88b882fb12bc2f18b7f0dde019c040800b02fa140c10092fb0b0e209c1d6c361049a08ac11b8715161d080625785e302fa140c1f28b7f0dde019c04085e10ba612a4005824d076e08ac2c38b6703e219fc0398bdd04021a9c4728bf317ed080652e88bf05160eb20bec4af0bc62dfc37780670102002c0e989c70b6a0494081817d07ca17842e9824d076e08ac0f8820117ba2ae4309492d85ee231631a88c491e34a5c4968a4e84034c0410088be8b6b0d844d889c6866702040e98fff11e206640fd83330b6923c68618fff0ce9042e0858b0711e122de1f581948403174c5d5840d0402209a17bd2cd05ee22da5b3c56709812d6651f873c96631ed47fb416382c614fc85a4b2b8dde2c3e2be8ff69573228c5d582d5040215ec1674ab790fa2bec7fb4a618d5e2aaa51fc3a7105d28ee1fa83b1082d28e68aa883a931328ec51c84271476262451c42f7884e0bda512cd6f08d2359250bc8170331283e04d887c93af17dc133495f92be25b243fc277138921f643e82b1055a0acc70c487d90fa0ad443f49c783a6211486a91e5133701f41aa432186420ab41588eca92f7435c06e874292eb18a46244935a1ae2522190cb871d79046e11a832080f701ec0ff811b066523c65e88eb48fcf073c9ca407f80fe46248cf86b50d7a16bc2c7835e8e730c3c91f46079856426222bc4571b3d17e6369860685af433c0a1807d0fcd01fe8c481f9046e08ac16b807f0e7112b60758290856f12b415a82b71c450f3620b84190d5e0f322d5c45508be3e9a2b8ce5b05723b3a2b5c3a50bf2105a256ce5905723b32033c32700ce12b42b58790814347a44788b9680cf178c04d8067064e02841f083eb0b5615c2460c0d701aa34ec15c8d388b57028412383270962444446283010c6a041a2b8d2e70ae20d1471f90730b5611b422a8e708b570c04083457186a2448497388c114c112c6180817281430c9c25985e301360fbc12680670ad64fb444e80a102e612c460487768ad70fac04d44e384fe42e2258c1071cf6285a193c327077e026a193c09b077612c412385e301360fac1f780a100ce44d484f860f06060d440b9913b04c61adc16483268963178c04d83eb07c2028403383bb0a4e05cc20d8c4117f1067e2b885aa8143019c005809b044a067c12385e307d60fbc1f08081072e0ecc1dd8587226a427c307882709c602820cfc09b00ce0fac9f685e307de0f842b5944301020844005824d0776161c84f8819113a12c45fc8161033d1f063e0901c833f3b3c6fe8f9f0ac6067a45fc417083201749ee459396622d9c55a445b9cfa116c7f0406780ce026c02483eb001615ac1f783e10bc6174c098812d026a149c1d980a70b2604048e18163183a22fc33082f9109246f431086b711c6091c5c7868491c7118447f889b02c122fe85e909101ba15cc14b848e8b27026c2b5800b0ba604d402483eb0a4e04c42f183e107de019c2c986610b0a212408290711142039c07486210d020d444ac84b102c211822c9d0bd212215cc2c981048d0b208c0b945a9989e09322c9c0e7091d058e8fb81591771)) (q (ReplayFast.packedGroup 6 0xe1403e81930282043c259866710b24a443424193801601f403c881703a6216417f8127112607120afc85912320bfc0af80cd02e5057e0e981b9038612cc89a805710b234641df802524161e44067809788fe023e05c830c80cf074c005835d02ae12cc0338d19011e04fc361814100ae16442c686810b0a01f422480970a36009c42082fd277a057a04bc34502b5023e03381d300160d1467d90d501661cca033c08f02461b0c0c980970206040428d82ff02ae002c1a2823d063e0634033802506ee25cc9ad406780ce095218fc1d32385064e04782f9063d023e1ae81570ada17340c981d309660404081823f011e0d147fc456d8ada12cc7fe831f868a0c7a2b6c1d306ba055c2598101020608ec11fc00b0a221fe20c9c103020212cc005818f114e0c7c333819316b215b20c9c18d031e040c080815706ba074c005851b047e064c3fc456d831e0c7c08181d3001622dc2b6823b0e6522de5da80970c250c7e0ab8c37063d229e08181010966055c0e98b851ffa1e3c28d82ba8c170a9c6c642318012013411882570415112e35a86ad0896182a296c35b15c623b40b9852d06fd228e0d881bd02810e1e9ef8386913b506440847a7843e414a241c0d720a507062af81c1050d021e3d381ab010e120a44dc0510c35223e098913e90bb1c3482448478aba2172413c55d15951ed635686eb091d1e463b1904a8e73040498a4623803a188a383c02504a90b7e16f8a768df7013c10a861a8b83157c2e046f991b21c1c09480748da700d491c930e8aa7154c37d42d185a23a12364c04102811ac629f853b198d1a8e0ce920323890b1e16381f123651a760ed84a50a5113fe3e7876109fd192e32586d926f5192e55686d3155d188e407888c875b0eb449b461d8286076c5e4461b805e296a309c055019d182e166820887eb0b341fa4609a36617f446445e18d5a327a2eac3ef07da1a822e9c3ef24b503f625b80fc873b05ec1ce45cf8d5e1adc34e45a9862612b227ec4fd187a2bfa2c4c61d279115ee07492308aa7303c58044fd88c62bfa277c44f1b6d0b7e17382df15e5131e12f8a368973158484044859eda0a747a9441583ca019401343f58af60e321f8c2a31ac50f9618e84ac85470ad415143a585ba0ba458c436f9ad60a9c6c8433d9d3a0964745432781360942190d2030df10b5e2b19052859f364c1538d70852b3d941538efa849719044de41e3847a093a0d1c2bb1711061689d835082df3a1c6b282131aed04668dd811882c307e48d9413d961230e2062c33d2676109c59f40a99bca0ae46ed40a1947a2964211899081130b243bb407f811e033a012c5e302de165c03f82cf0bba05bc0128247052a02040d1822a80ff01fc01282cf02de0eec2ee82110496091c04084af0532061488882d680ff00940b782cf12160edc1dd85dd0422092c123834906ea0204254914103b201fc88881e3027a0f948d391f70112028461689c1018a05841588f768143290c56d8ff101422392044c95f011212141618c1e81132b6c1b78ff080ff0b3c1ba85dd18820094125816f0422177416783bb06ea02041a4856705ae174c8a086c90b0e076419f890b048e0ca4005832113020acc054825700fe29e48de8cb9075212d419383e5011218c4453432793f218d431880d1140902a64c0907103e22f7400588db041e4f9c48d878f20e6052424280a9064e307c30384eb09de03444ff432789b613d431a863117890c864af907317010b5e17b896d06de50d2167c5dd02de0bec03341a383e22f74040909b176a45040ec905d0d5e099c309417d854e3d0a0b7c5e306420094123800b034605f403c807d02de16442c29291104e0b3c00f8667155605ca167c027227a0d44080886e82df05f4012807d0346159c190824b048e002c0b7938d0a4e43140ed897b217a0f9427e86b30ad6236c16b416f804a159c12385dd12f605cc012817d077e0ee42ee85d30ace05bc00581a3014e16ec1a4833f064e256c1bf8a47084e298a0b7c02502fa177485e85730642424489983b90016159c0d185d3014e0374123897b077e092c4188553188215ac1d283d107ca05bc1b284c3105a02d4167833f02e50b3e581851901aa37e20bec17d03460c8433383f1004a091c19081a302fa16445da82ce87e34a440be43e997b225ba0bec1a30ace0c84012800b07d20dd40be88b70a4d05f6123860b0c1205f42968d7b035a06cc1a8857d11d10fa60d185670642002c0a18bb50bba42f484880dd126a15cc87883a5226606ec57d837f107d0b3e1338172834712cc0058025048e0c8416785670782068a167c3c10776159c2e785830c16182403a8b8f0baa0b3c88981bd123d0ed68988ba924490eb6499888f15610dbe1589330866709bc5684327870e12e2190c02506420d242ee80668643159c012824b048e002c2ee809b07c20efc1dd806706b60bfc0ec897b217a0e5c2b588db187d0ade03c884c83ab177404d417d8b061622095c01f02b6090a012c5e30bba0092085c1d310990096012817d07d6510c1f08321064e4404357810b02620ed420b812a82170094190832722021abc0ec810b02fa07541f59443072e0f841f785e10ba64244199836f056e44d4906837f105a4074134890717f10dbe005810501d2039c516836f10c620b444d88fe86df0dfc31143339ff2) (ReplayFast.packedGroup 6 0x9c21d886a8e3f1b9438f45dfa5722e92236cb8b1741116e2af912503dd115673d845483433a9415381a082d703440b5445588da116c22a8e7882d305a42ef47a982d21ea202ac16900a908fe0b4823e901705a443a409982d202623f6c16917e11e460b487908c1305a430443f582d20fd21cec16907390f960b483e48fa705a45e545a982d216a23e0c169125d1e860b488fc895b05a4256476382d2236a102c16904091d6e0b48a3481d705a4075418182d206023acc169152d1d3e0b48b2083cf05a40f3474182d2248a39ac16911291c7e0b488ca8dcf05a443d46e582d21d8a369c1690e9d017e0b4805e8d9705a437346bf82d21afa31bc1690c6d1b160b491a88bb305a42ec45cd82d217322bec1690af914460b4851080af05a402b445182d21142224c169089110de0b48436878f05a41e340e382d2038a1c6c169071907160b481c48d83140c1f38a28858723c48f482c325762e7235dc1690e3e090a359c00f256d19ae02092c68a57003c295452d846a093a240c16903a61202295c01f0e81128e251882289e7044c00a42a589da0a92273c0451b81100e1f1825081db03b43e0436789521112117c1d3045d0d862a8830286bb17c48ec8bb2825704ac7298e57004a39741ae8e550b4238641df83711aa10d760958e5307c604ac7298dd706ba0efc6a8435d9c32009472e93ab004a397470c855f0e561c3472b80d3209200243d3433b8aba1cd43f5412b82560cec6a88e19175a11f443e412b9c4e386401e82870e561db4012908d1cb9007600e8557048619f409542e394de0b8c443435b80ea05ca19dc5651c310c3611a852a80b74e348cd835d03ae016c522827f145d016e1ae91fd00b62d4413f8ba680b70d740e393d900b60c345d28b4d0d960cec1b381070d9a4d4a186c35d04fe4f643158b4e80b70d7418693d900b60d84212835b25c618ac5cd435b86b62db21b0c35b1731016e3ad87ed0ebe1d5c3ac93d900b6053c33584e7224e20241e2841b11d61b2c1b08943169a2dc41a9833b080647243e9863d10250d86212827f16790d769ec91fd28690d6e2799442861b466c59942fd809201141fe422181e610520d9c55f044105a60b486b306c20d6c18681b306020bf41dd90e50f4106ce1ae836106b605cc0b481b307660eec2c8852c861b05a41df830c86bb05a41df86e483870cc44e2416982d21c1c05188e2837f075412a416982d2009461180a306ba0d84128924907ed05a60df835d06c205a426d802515a905a60df926b02d2301c1538c0282d349ac0b481c318fe0a9c65e41c386ba0d6c57c416982d200dc0e181bf06ba0d841ad84b90d76063c1a882510d0e49243608c83262e31a2360c35b06ba063c1a8868724d62f74143921d0e561c9c38687dd0d82212c98580d117fa04cc2318ae28d830a9c65746bb8d760d7436286b30d820d841ad880b18fe059c36982512492344a471c1bf184523662d1882691a715dc5c648c98776218a45ac8b525461f423edc841083115b624d937c8a3f01442b78219253510b63ed842c87630ec428f446d88da15b2342cad3151e09bc4ed437b8c0a209a0dac37b036900b63428e1f005a35aa2d8c6b707ce4f842d848b7820e25d42c946a78a9a1a9a195c1bf0655224e2ae90428037006c4494515837e145239cc10f0e71226602e88988fcf002c0f88bdd0dbe253a103c20d0a8e079429d89d7040d07460e887e683cf04b40f34023803e008a453c21112690b8e17682e28d4f15543534893801a28fa40ec46318e120462158ae107a6162c40e47499bc227046f845b98aae0f5c2dc46f9a86a09bc473465592b6126c3158aa68aa3303401285510dd6247409381d906b6162c03e8079205237dc306865510ea1c7c12846558016184c0b645518b161bac8728d0d004a183443292910aa2076432a83b307764f7c37c833f129a46f489a46f98dd6183400587b723ea1a6471f8d4d100e035c41646998092404a32ac0250dd61834005858b123a12e432a87b70d3204d41db8e3b1c7e353470e86c381ae464a34cc6eb21ca009430685ef205215440ec835b078624ac09f80e920a21a640bd890c8d3340a46fb805f1366071232ac6eb004a40a443285511a1a07641ad93e5033a4f1432a83c300be271a32ac91d025234342a893e5004a4fac37590291bee18340ec835b067e1d24148825100321be2260c58f0981177e2ef86730ca91a1601780391aa9172612a896504a115b6233845a87b7035c3d343778aba24f21aac0510f4d0886110861a81f3067407c8beb17210b560de82d511a50c7e05881e8863728cc27189868543287c586849b102106fe0df81690386028c4e082a083871b940988946837f0bf41b0835b02e648b409a859705fa06fc35d86c503861acc0d986c106b6172405c83e3203a174c49d831b18823372186c1bf036648aa17ec6c50d661912130cbe71eda1a2c7b7405580aa173211ec1190889065e0058c4283270984128415383a6002c44b91e51336427a048c1d30016065c0cd909f0122054c01f8354815b216425981430016074c0a0807d0e664a440b98025015a32720afc15f0966064c1e4814305960bfc42c800b047a05cc1318237072e1cca11ec4b30326057c0a182ff10b20f6c1e489df03a6002c05792f309f21a6478b81068327057c0e984b31a32))) (q (q (ReplayFast.packedGroup 6 0xe00190850dbe1bac37486ad0b2a16442f982af002a2ed484d902522761e4480481d323720d4419a4015a10a1b7c37585f30016206c1c2826920fa14ac0de88a3046a207c00a82530bc20d4455b42afa10a1ab42f991cd227e44cc2bb822f845e094c4519113046e08e403e85f3239a002c1ab894484a70104129422f8be6473400584f3210a1ab489f86df0dd600945da81432276039c2738a368007421436f86eb0dd21aac35685950be6002c11786f31f0a0ddc15791cd227e13cc0018da101ae25044a54003877e01f47ba8ebf0f3e0ae4073800286ef09a45da83bf10850abe2bb8bcf171e40241c28239046a050c0a283c30aae46f40e986990c4108be84286eb0d5a165411782898b222652117c5f3045e206c84286ad00160e1489f84f3051219ac45142898be608bc40d800b070a13cc84285950dbe1bac89d828912b20d4409582af1d9908be84286df0dd600942ca85f3176a4094889913b0aee2f3c0a281d3045e2ed489d8dc0845f09144a089551b5e3b347d58fa10abe15942418f9507663e6a043c481045d021672580031c8e0efc2864003810e18140018dd5010a1cf47194085810a021e0128e50810b385c01bc03d11b1000e0018d4f07121d2470b4003806e028c1c48c27004a39442ae80d506ee38cc9898827124e1bd48c387650ede1da429985370b3a167c1ff8009010a1dc438787dd077222c400185c51c9239340e586cf074211e4278847b08ea021a045c08b11691d262b28e46830f157c0c3473d848a21f238fc7e500511bde4bc8eee8dc70c5c9f2871e8da71b4c220c2b108811b4e6b082b31a9116062c08d490426352a352c04501c61052256c0d30abe4c3c829872b00122172255c68d1fbd116e1dd8074873f17c43e642d983b20bfc2554205873e10041f08f8082ff05fc42d89a0822f110c83f82050032045c8eb82d8877b076408992d086fb16841be81ef08b64d9c39143b5a3a60412144c0410d5e1ab4899913f00b20ed4129c0e70f3d03ae256869f0512094c07583bc8d3f076483286e32522154429dc271107512b6904833f09590ef62a8837503762602144c1d920ca1ab489992910aa214ec1de825383b24194356913f0d5e0a24129807d15550ef62a8929103b241943569133227e14ec089814106ea41cc4c080eb077a1a92075c1d920ca1ab489f80cd01d61a7a29dd1310a76435a352c9e105ee0bac49f44ad83b24194371929127221a9448c84ac8d4b076483286af25220dd42a8891903420ee41758921083a278234fc1d920ca1abc35682970522151c899913100b21a2603e879e8cd31c4c061463988de388a316c00b0e79185e01790da809702cc02545f7a00e140a2f4c57d11a916fe81786e1206d16b60ed878e8b4b157c30d45618ac24aca271c4e326d10cce53782790665160610f82191c21070e194854f0662503413e827b0385153e29681728663153c505833114f5153e19b8a088a8740d44b0453187a625aa28ec9e105d20312286c3bb0285142e00587528177095c05d85f68a13200434f408381061f52043c083010d141e04186888357020c0d544f181061f5a21ac1e912ed0e760c1839c88530e1448843cb84ba1b4a1d8c6e504190cae76082a71e9109d63fe899f114a11a473e4215824604b419541f385aa099c4694187805e08540f7408383e6020c31c846308de16fa041c0830b020fb40c341f3830e020c2c081f307da18e20f9c187004a153c2ad80830b02169401e83910eca3cdca2683e70a85061e012854f0c2e07cc13a863907961ef43b5818684eb020c2c0861703e600942a783e30852150a0f9c46908be1d9c31c4083804a153c04186170b4a07cc28e868b0a0e18e413a83b083e710d4298845f07961ef43ef82b5101a0a9c0f985ad0dc217a213ac68b0a0e18e4286850b0776147422f83cb0f720efc3b8943f0c59020e012854f086a14c42d284f10c72020c13a85428107156c2868509010513c61ef84f10a8509d6153827489e3143493e87870e1e10d42988035057248ec3528668886b1d2431c84350a8613c41ef8616886b1d2431c850d24fa1e0c37b8435089e1d9e1dd851c8e9300dca2746a582ce1a62284c55b0ecd141e28485070d4a11a43dd408381061df498645bf8b4a19a428e8135056216fa13acbcd0bd1061e93685a482ff09d4544826f1599015e0c3817f00ae1fb2380c07d00f21e5c437442f96b61d241d983bb0f4e3af475f8d611d723784761860500a200ac50089eb00de12743808793085d1e9e3d38da51b42367469f88550c0a4ce450047a78f4e3dfc02882d68f4f00bc2af87a703de0024028872b1ef621746f947498e92232c3d989c127f23de23d9ceb71d8615743d9931e8907014424148cb9b2e27046b04897a2360f2215bc00d002e0ada443c1d30016435442641558016146c11b888682a7225c0aa8152912b493c12844818016040c0908480910f1ccc0e2475196a22d1c5a48b1f0ea22bca0e1c1c3130d21ee37c82f70c12294a425c09b04a91b2608a81d309021b2483446f990961be49488b329097164437cc84b1592154437c4875876e0eec1ae83c100e9212e1b189530b2a1be637c8ac915b209fc4d746f995b226bc13e8a690df2303417d8b7f15ae2b7463a833f1436318c55f46f9a1264534534834b0df113461f184d09027) (ReplayFast.packedGroup 6 0x13040b185e0828b0f541fb40af810215140e9800b099a0e7484d8145015e09340c785450102074c84d8101020608fc0128868849b040408181d304990e7608081030a360e7410a8706899b474c2ca84cc8a8b165409283b70a8a474c266813518e9151600580770ce909360aa824c88b30ac422c44f58be218b2277c02b0cf50d762ca835c83c3157c81f41b583c206d2241c6510d4d1196017914887eb00f430b435f83720d7a00dc01900350f9600585b887971af445f41698ba205a20bec2b102f90d9610f848286bf06b41f242b3853a0acc70a431183b224ac0a241dd83ba0ac41e541cb83960d7c55741cba80a0fd40e58a391891072e1b28a1503962a742758a7f07ea2acc4d28311211d0fd62a885db134a1b7c6fb8332874b02e43834365a3a64e421afca9d23fa500a1adcbb521290c9e012902886333c8c79f936f1fa90bce037846501090b4e15982b11c4907e62898427032507562778db883270e949a840c388a2172204dc99714f609fc53e401384222df2008c0c301360be4061809b05ea0754061809b008201240228013002200943838251046a08e40fc8103022604b409a8a9305a6041c18c81930d5a1a5c1fd836520e6302c466419384a218241fa82f30326037499b42f384a208e42f482f286331a541fe42f3871a0d7c32986590ab242c42a984fd253e207428742d38be61b7c400858b06bd07e606182f301350756061809b05ea030c0ea809b05e605ca0eac0c3008a0044007800d004a1c1c12881d5063207e44328251071a16cc2f785951252082c24741f9801e004402280c3004a075404d82d305ea07e2169c5950f6907e6006912c83ab23542a6897281870094061804100920114007800d04a207e43ba81d505a619bc022809b00221d1c94880dd11a90b4e0228251001a003c0248041018607e43ba81d504aa0ff40c78a9322e622bc34a8697236617f43ac822d9892083e318810683f3011404d80110a8e195c46a857705a50756105892906b5030e04d804100920114009800f045607e42ca85970b1e030c0ea802504a21dd412a8251063224a41af85c90ddd0756366809b841e075402480450b2a089404d884b064e08b48d9823505f6040c4578350897f2e7c13f8b4a87ff2d4c13f8bb085030744140862f093a2e4c13f8b4685030a0424b8afc85032d5c13f8bb6845b083c022804903aa165419387750092083c0ea859501360114116800f1252172414c420f845a003402081d5045615dc107825704220114008802507fe094411a829109ea270c1b182810e7e12fc1d444f583aa0104006822b0aee083c022802504a208d41ff80110522010402282b1075203441e5c29d1bbd0b86024804516d508b62cb81d5921e0034022804900821c3c0ea80250e72004412a833f05220944116832912a22df41ba8c7501ee0eb4948853b0c9646cc0dd8a2b09ea319c630814d07960b8453944f592b613d463341d580920754387804504aa0cfc128800f0e9224a418c93ff0a8a14f422483610b311d26006904b008a095c387825506d624c4020804905fe154409a87490d6a420c9c8886302de1624231887a8e931c3c09a800d209646cc0228251047224c40208049001e420c4e38b6f27891c3e0248045001a009412a82510e1e040c0b9823506a2412c12891b3115d1c3e0208049001a1c3c39cd04b00e91c3e2c883028dfb05cc1158577041d1bd62c189448de7227c60984671cd11ae635c8e8a8d130ac45c045b58b6a00f401a8dfe8b6b301476b452f80161f6a1c2c841004e14bc80e432b870a0caa2abc5571a7e00946d285b50c1709142dbcd95056a35822dacd811b2e1574300903f0fc21db462a8d608aaf155c2ee918c8aaf028c38380a3048e39042ab86eb1bee2aea2abc247013e16dc2ab897306ed155e2f9823506b20d4229bd20b0a5f02740e24221a4de08848d0450d802a0aea279c5f30be24e12278c3eb03a9139e20b87db01ce2942070c44f01c110962128bb089030824337830288f3019408444758d62435a210c1d1055628c21c2c2db05622052102cbcf21fd01be0378da1040a0efc7ba4205840a00947c7420580de36840058f850c0a08141c282bb044e15dc02c84f300060ee45e991d925224f644c480c5037609e44fd93790f0a164a102c389108501be0348a8d1f0a36841d98f7d00a23afc017894101ae120c037852f0abe1bf47c78771040906be5f282cb036e06bc11381130f42043c2ca8061037a07941ff8c450f8207dc0a18085076e26048ec82f701fe26221ffc5950422165c012842e87970ddc06881dc86ef182c6b0418382f6060c0e2433587a210aa157c03d18950a2601d8039264d036e23380da84a7099c91f40f18b6a4682029d1d9084100a63458fa2802b17cc40d80150d11008e029856f04261e6a00ac5950aa2000c2c8800b0b16160c00a847d045e217a00ac0250b2a4fac2f983591bee004400181370b06007c00a8551103604c4489859100161ed401180f100520d441e580f581720942011c01101ea1ce43f28350802b16542a88003026e17cc40d83bf004a164400580150f3e162c2c18df7049e095411c80a30aae008c117c28d0605008e2f088bb04ba008a00ac03f04a9000e84286eb0d5a16542f98003051215dc00a91cd045e44fa00ac595210a1bac001859114e9)) (q (ReplayFast.packedGroup 6 0x2e9436b87cb173e12a43c689eb00ce29140e38189173205a429084db0bc6032c05f83f283131f2c4f58067148a071c270814f049a06da0a9c4a502a614a45d341538c562e9208ac115095249820a8c6d700ce4f1c5224067890e0a144f581d7173e073c03384db02a21b3c29087cf0ec202bc0e9836302a62e9425988591a320b7c911415393d6075c5cf81cf00ce136c0a886cf09fe14820a8c1d7173e062417b811d169a474c5d381d3015e019c05c84f92206054c5cc8b2d096605420c4c067017213e45cc89eb0a2e0bdc2808189031e2e9c1a48cfb169a2cb420383c508361fea033c067050b04fc5a6406783ae2e7c05781d323a6019c14282c71731019e8e98ba703ae2e7c36d89eb039e074c17b833500ce2e640a891c31659054626f8ba513d6073c1978151049a1d7c0d387f6866b02bc163c0b91a110a165d3836313d6073c8fc87c30f9e1d343b091c3165e2cb48d79222823b4a4460685de80cf2e9c25981d3015e019c0568d19165a0bfc582866d169a02e414292f3023a2e4a126c7cb0eae43d42b6849517260e8c2158693078a10c425e4169866a0bda05fc9eb066a2dc405f83c508160e640b4807d078505a608a84910d6a0f64005881300f20f0a065d0f1022a002c1cb839510da19fc52291ad102613b412683ab174e0f5c0b44021973e002c37882f7004a00845cc83d1019615ac1f983f9008e0e54450402193d600842a48479174d069e1748ba482c327ac0d380bf02c22dc45828b07058d06de36a851705ee2fbc23c416989ee43c435481b70cee124435686bd02d21a6a243d1d3174d11e68e98a4482c302f405f86f902c22dc2238c0af217511869488106873b12641ce445b815e1a6221fc46319e10d3699880a905720d32212c3470ffd105e9ec82f687ab0d1c859438d815e183a043c07900fa021a19bc0af11a10c6e01280b107f10bc6948817285b302bc243415b87c6105a08dca9b0236284c8e9815a8237046c0e586311535046e54d811b02b718d455a411b82b62a6c08d8aa327b22ab424b84eb1346071c1788a8b21ea0cdc3e2906d02e6425c0a492ca82b72a6c08d8aa327b22ab424b84eb14fa03fc0ad92911515046e08d93d90396237434e811b9536046c31881ca8237268c0e38a9b155a13ac18d8ab5071a2fd416c8a9b01fe13ac545815b14fa05cc1a3811a871b2ab408a8a9b1346002c24e81cb023a0b6440786dd0c9a09ac54a81bb15160e341cc80bf0db6179497c402189be0082056c0af01590c6e31a8a9a839307242709246851f2e841768a9885172a441768b72848727b44e782ed13390756324862082b743bc83790f48273003400b82031005040e18d84e3190902ce7fd8ac304e6272a048c011048d02368c589e323110226479918880af4d041ae4053804a4e342ca85510606015c09a808900ae04e41db85950aa20c0c089886500a6123a02bc5950aa20c0c08993eb0b16160c12782550192023408180b3015e024403c83b900ae0a3c69e408d83aa056c04641d58b2a15441818865049e0954064800b24920f8c0ea81a3091d056e2ca8551060621949f5824f17fe095406483d500160fb40d180b7091e0754117907313ba0064360408d811a0efc1f9408d87aa090c2c585830b2a11c412a83c3008e2ffc00593eb0aa244d484f830310320b0c0ad80890119056e0ad89590ae1090e12a80c904860f8c1d98d3d1fda4e1410a424380222194064859503464b1c2a8848e845f15341458242819306642f9891301920f240058025049e08e437a82550b16160c32185f30b220f542ca842507c60fb40238303239a1e74450822f05861182212c0c90016009412782390dea2ffc12a81990b0617cc1e184250022120c83b8c53025a1a92212d135204a11e43bb40c98016009412782390dea09546fb91570be6244c1ea83bb076e1cec1d280c904ba1afc09c843f254a302c05b8424887f093c12e8255016e093c6fb83f30a061324212c6c50bc21e741af40c9849e09549f58425204a032400592a507ce02dc435843f16f5109612a80b707e629b45bd43d58bb622420a9c0af02a50f2605783c8873b20b43f9842516ed0d064778a57092e29320a0c07d00f2002c399881f0281057e057815e85bb19540e542bd8a6e0fda15bc9530006041a159c46f1a9109361cb8483135109264f4898b09c2279a123c0e7015e0412120c2bd201103b60768a40847f2e04344932e8343068415882b28477426c5da85ac80ff02bc4224053801609541278bff03aa014c03f86bb0be608ea03fc54d08fe0a5c3ad801900fd08ee35d86f5239a0a3462641d58516078c37a4199878200520c5d1d303ae4fda0bdceef056a3e820bcc81d03a9055e00582b6827f0d241d24103815e074c09f888701662792057c0af004a0406127818b04a102be080810303a602bc0aa817902f61c1a057c1570332062c12380af24920fe20ccc0b903a6055c12a82490b5e313a0abc025020248c43d140af82ae02bc1a281d3017206642788254815f08ec63a80ae84770d140ab81010206074c28d9005100a1e3c33e80ee815f00941a2824f02ae02bc080810303a6002c11d87970a2208fc372845b02e5058e3bd82dd05d22c6a057c0810a8a5004080810303a6002c05782fb16fe4194835909b047e063c1a086af05221e845558241013e) (ReplayFast.packedGroup 6 0xbc78c856f10c20d520dac36f089e06d475686b91dc106d62b182a708ca3c142828f5c830f3bbc7908fcb1b8e3f747ec8563009e061c2b7802f0c221c8c3cd81b504ae09642d08f3b1fa6214441f40e183ca116c2b480e10aaa02443108681101e02bc31341e58ad20384012845b077601241d9848b03ca4fac10b80910c41085e02485690776038422d83b309160794012850b0c1a02443da41e581c24ebc06e81e5067e0d2c84192ad05ba20fa0f2c303091e05cc0738a3681c300942b9866110ca1662032c00d00ca0efc10d8589042e116c2b48025009208440f28577059603845d7848105921edc32293eb0b960dac057812d06a241c438f40e1842e0eec22d83bf0cc6196c108812d05f24024371836f043e038210dc065001a084410b821b015e08b417c9071209508b60298bae843700341df858881c33bbc7768ee101c23ab210bc3bf07d106ce6e5868d1b5501960d9800d04361624012822d042e0192116c2110cde4a445d7406584220fa42c483bb0dee387c032846706061644230421b877e00320d9c00d03660efc10bc21f057235520d9c2111c3e0efc1f48589215e01961648eb2807f35e46aa8dbf01b63712011c22f17c20a5a006c023036600348b98591042e0ee46da8ed7043e4e42006c023004a0ee46da8ed7028e00fc01183b71f72085c00683b91b6a3b5c10f81cb0cba3dc483a8b16801b06cc006821b2365003632d8023076e06cc005800d0da20194008821b0a5611fc24188488437196c76b821700460ee46da821f0236086c7b890751055086e0118217077236d410f80251f7a157c01781ef0e521d2c39587030502086c13f8f1304820bba032c47300460edc7dc80251f7a0ee46da8e611dae087c2af93650e561ebc0e384a0801b008c0128fbd077236d402680651e2608640068e6110521bfc39281871dad00360118217077236d40328f13043206cc006801911521634186804d004a3ef42ad8ed720a603446ff8245015e3e4c948862312a9089e00881e8842f008c1dc8db5044e085c7b8422785623b5a0d9ced705623dc40d982291b6a085e76b8025028e089401f41b39dae00940a38023077236d49a0803f8df63c4a01ccabb12fd008e011803f007201660b982f1181a14ea01cc03f004600e402c8551036636d409881c712a506ce03483c280b300e409a8e6105723b5a01cc03907823dc4011803905763c4c10b802510ca00fc89985511f7246e44be817f0b220b8c1c3403f810208440128fbd1dae157c6da802f03de1cac38192531f5d008e76b822700b200fc01180b1049a3dc403c81e90459016601180399ee200947de8faf1dae36d402881b280473b5c7d780251f7a157c0118db5005e087c0288a5a80473b5c0128fbd0abe095c7d781311cc200e402c80231e25016602c81091055089e76b91d91bfe16d4113802507fa0fdc12892a50996090c10f82131b6a3c4c44c87a8848700947de91d904ae3ebc9c087230e561cbc381928d1e2622647d787a924ae36d2113ced71ee208746ff8faf044e36d402880d10486414a113c2851dae3dc410e82270396476401283fd07ee094448488b107823dcc1c08fb8844f3b5c7b885b51bfe3ebc10e8257048607bc391872b0e5e1c0c9468f13044e36d402880d10c650a168ec9291004a0ff41fb8251115e4a9427c8a928487157c1214281843e4a72126cae51ee1090e0128fbc845b0a6c7aa411182221e2c84741f992b20c343aa41f3914e10ba0e7c46308ce386a059c0b3157a21fc0598b22839301bc2338084838f33c421f84671cc106de40784488177188405d41ab8d1a4cb20d3c29d1d5d05262fa901c823b090c0a4811c834705a414083ff097e12647f78b351e5a2c520c4c011020905a61a084ba82c300c41bd415383f2270a0a8c2891c35053e505826f130d05262028423051d04761458b3c822f21940f941158eea0942061c5e3022a44b400c804d215e4d0406182bb23a6045c36f82c502ee2bd422190710972254c369898107b62d7208bd0af01961e1486b411583ca15dc0658673022a174c36f8172822b178c8968017215e172412885b3119e0d645d740c383ca15dc0658673004a0894896844b002e045406190d70dba223422483470e2a174c12840c3802e1b7c2e980c2822b089485782c908964d0401281e50aee032c33981150dbe1f9c310817727be045a08ac2250196435c33281a28197163c29f80cb0b16079429e8849069608b2086c5d7171d032e2c78567019614f412a824f24a2097429f88b90d6208543bb40cb8ace3f440f2853d0a7e13041a182c502e502fe09780e2817b15dc2ca8bce80cf41cc247402180ce4a440104067974a032c6068021820e008408e8b4c804300842cb81a680430d8c4f580bf1726165c5d2863f02a21d743af87450f96008408680bd02c21be2010c9eb00ce29140e38b9f093615b426d8020821b165c5d281510eba1d143af80bf17260d4c4f58067148a071c3668b05021a46c40d582830292053459683d5019718ac5d340bf8b2e27ac0338a45038e2e9436b81510ebe1f2c3c68115035a076c5cf84a9029e2e640b482a50a422e9c26d867709ae032c05f414f973e1f2c4f58067148a071c0e484e1029e093417b4115974a05443af871700ce291408a80f702a62e7c0c48ba7054a508c0b48b988313)))) (q (q (q (ReplayFast.packedGroup 6 0x34032805d077e00b40e28ef31ad63bc41f18ee70e3217747798e9d0b4616543ec87e10efe1c0c3f5833d0aee08c403841c58bba00341df805d005a019412283e3038a372c2b185dd038a3cfc7ea85a70b2a07bc391877f063215dc118861a838b18042af8857041907062d186468073177400683bf00ba00b403280370c0239d470f88531ced00de0e282450072070410b85dd0c0208646e58d551b0e00dc02e4219838a00e410f83ed138200320e2c039042e177430080a903ce00d42b1800d00ca01740f78e770e4e1f7482183df1cd900e610b85dd0b2a387c02e83890432071410d83f700724924189823f026a3bbc2318952843717741284219842e387c02e85dd1de607041228e9d0b4618044238d6a8383085c2ee8601039e0efc122800d03823bcc70f8e9d02660f9c00a8ee705760cf439b41c18bba073c122821707ce070410c8e7702620ac47c34219877e003401e8218838317741df800d0c023cfc71a8f390266070400a82bb1e01085e10b81cf048a0ae401d42198c02236201dc3bf1d3a177477985a3001a00ec3008826842f03dc2ee8601042e091401683ed07ce003415c8ef31d36209a10bc5dd042e0ae477942179fd2085c00683df0572156c7f480a90c0235ac77380d101bd085e0e280a901ee1774300838903ce0fdc2378bdb177a166c74e809f12e638fa106d04303c23ce20f3c59503ce073c0e289c1054e162485782c9043e36420f3c1cf07d227020e7c3bf001a17740a385b5071e1dbc39681e7039e071415d82b902620a1c71541e7877e071415d8acf0562073e1df800d0bba051c2c881c50c0202a4779939d0ed21f7481f903d1d96073c0f383c11ddd079e75e85950576197441881ca839f3a741df81c5026204dc0938e1f05523ab418987750d7507162f985dd0cde16442ca81c507120eec1df83b300ca45d412a800310ca244c19482db09220dfc6a38bde838b17740e286df1bed07162f985dd0cde4fac432825107fa057411b8255039e0edc0018913038a03340c085f6838b04540e241cf8bba045412882370cde47640e2c08f152502a66f280a91a8a087c0e240a99bca02a415881311be907160e289c11bc90716054805d1bf60ad46f241ad91461b22085c10b1b31068e54c8a9108462672085c4011b3502ee021812f025a074c0d6800f0e42002c41c85690b0a0094439804908b6135416192c70655010e0d180250216003c1c4800b0ad216144398043039e02ea021c04307660c0417f81c4839f1c84462841683470efc2598025001e002c1cb88691099065e0cb838c8087073c25981a30286010c0ab800f0016228c18d8740839f12cc0d181430086055c00588a30e820f8c1f08866838b47640b941a38346012405685d8834712cc1df8bb48217068c259810a836f1a6c18b86a08217042c68c800f06020bfc0ce8455020d042e1df81428177017447f403fa0e2427a00bc0af025a1d8a007c1cf0cca198c2b48661077e0c0417c82ff001616442c280bb007e112421b867f0216005c1068173003e003c411410ba18a002c1cb810b0a0500fe1cb81cf0cca0efc05d859106020be417f800b007e074c42684290a5605ca01fc3df039e19941df80bb226a0ecc13585910cc6431418082ff004a106401f844507da041c0b9871303ce38fa01fc1cf077e199405d83b3226a10642c88663218a0c0417f802507120fb40db81070e2607140f380651c9e02a42b1929f007d079e0dd898901fe16020dbc59105fe12c205dc5850766073c3328663218a15a4330800b009202bc096845b258e041483883df0bb2139c3d593850a0606dc33980ba839f002c25985910ad20ecc2c283bf015a4f64135909b07be199c41c81cf21ee233c2228902839f0ecc25983bf176a050c2b483df0832426c2c885970b0a4f6405683890016116c83884d9041a140c0458949037507165a08b26821304240c3821f038a354c2338db88213042409d81ce83cb3c5c11e88de839f38bc23e88de8213084c08441c588c62f8a084c1b3030e04ec10c81088367442c0424187839e18e476d410985663592070c51b102e0712045c00d00ba01940358049076a039c54f406b804a3e941df8dab1d9600bc2af81ef0e561c0c1d992531f310186035805d004a00a604580610051022e0308fa480d70034032805d07d601ac04583b30d1a3e62045c3b31f9d01ae1f5806b1f4a0ad4779406b87d601ac1df81b280d701441f683df00d6022c06893f91dcd01ae2d28de480c31a3c255400980d600243e8405d801a0194070810900c201740c190708213061c1dd8eef03ca042441e41e5830e0eec03782b11ddd061e0c3849508b60ecc3494187815e012408280e5258e061c1e3823e830f15a40c3865b092a0efc5da8225110225f41c04187830e02bc83881e506020be482541e5844a072a0b4c0af02d106d6888923e81c30194070800c8347012412340e181c2061e057804902d34b1c11f40e1877603840b48f2105b60eec1608eef0ac6119439587030e461cbc027802f077e01ac1d98d471f96091428f8f3a82d303842ca8049004a0b6c22d83bb0ad20ecc2cb80af0d260bec17a8c5714aa079c12281b9152614940b4882d061a0aac64081a281c30efc012845b077607942c883b3023603840c38217036a2e1457d42179dda371478f8fc90ac6) (ReplayFast.packedGroup 6 0x942c785970102050c5da801103fa098c13381fb0d7a1adc33480990c4203a405880268133004418f4057844a094413181b1037a02dc52a92608073089496f8264803702742ca8039003621d40a1401b850a02741cf85dd0b2a16442f8801b0606044c02b912d06ba28348b980cd00a60edc122818080af015c04e80c70a9a162c1cf8595007216442f8809917ae0902063c58b00720a5c076828f076e44d204ec39f0b2a00e42c885f100fa162c1e0850d0772425469e823112320f4c14b809986060a3411e4057877e0eec01c91350766425201cc0390bba164419386e90dbe1bac02b8099015e1aac35685f1003613d41ca80e501d2039c2f0832301da256406682c10be20fb40ad84d10b2a4d04161848f090900e62ee83270dd21b7c04c80af0d5617c400d84f501d2039c5b585e1050e00e414b4099815e0b8202bc01101c60c9c37586df0d5617c400d828b018e2f542f8801b064e1aac36f86eb0b2a038c145801f14c208c49a080c700ae027404c8735058a01d2145c0af03d2009c07293f081c7177419386df015e015c3748245022e0b145b54057864e16442f8801b024604b42ca80110516038c07380cd00ae1ed2162c3bf07660d6a071c0e305150b062c58297051e0f4c5df420b8cca014a08bc3bb078204d403a80af025e00442bb859520e204142ec8247041603342798899022d0ade7f88a04856709e45b14181952606041c642af897e27a20e6c1cd1319054615783f502a10aa64e28b2325c22c72005c00b1335008e005802281c3002c07042a78016258a152c00b17850236005808c8443002c110429d8016139a14bc00b0de90a3e00585308517002c1c2428980160de2078c00b01e101fe005807e81db002c076428780161b02142c00b10210a0600584c084b3002c619424d80161872121c00b10e109060058b58814f002c053423d801622ea118c00b105d08be0058a2c845b002c26c421b8016249210cc00b1481085e005848c841b002c3a742098016288a0f3c00b0e39073e00588188393002c45041c580161b9a0e0c00b109106b6005867e8323002c3fc40278016009a0b6c0e905b1059601e868b08d202a2061cd631b56030c6d3803d004a36cc0b28db10ac21da40b5c7dd109d059638380c31b4e36ac0128db302ca36541f38da9007a0ae4095871b08c604d46d7416581862b7c6d340c3818600946d940c3818616ec12a40c387de36cc6d586050abe36ac1f683e31b6236a482187e10f7e0ae409583bb08b636bc2d58dad0a3212dca28406d854e3d2a033c6ed02d613ec162859523a605ac36f86870bba0f9c1f684f7016e02c481491730c1a01b406193ff035a05942ee88650b2a002c2c585910dea22ec1b08067258e0a34013804d12a6177425c8b5d11ee06420b2c00b0c261ea409b81650032162c0b641ad8bba2194016859500ea200c1dc859107824f7c53a806f056e27d40bf41918bba18044e083f50c36360c6de8fb50b8105de17382e9039505ae2ee800b1002413a0aec15d004a3b420aec3b302ba3b3c1f68ecb077e358c6f183df1d9221dc277415d8b7609541dd8ecd1d9614641d983e310ee0f8c26d845f0d1617545d183cd16e9051e10889c08153150c1c940718152051c2c88070828f074c0578113122902a60e980af271a002c03c807d0152205c01683c111461c0403780b90b221e3c04386cb003e140427c84f5105a1fcc0e48345172904ce5a289db08462d8a054c4a9015e01e40d640718aa229d201dc6df02ed00e62ee8b82806f1004441402d807200b401d8036805b00dc01685dd0b2a4fac43283e90b1201c42bb8209059223fa038c15d019100de01b8039805a2fe201bc02d0bba095405480390bba00dc0a383c1001a04cc3f087e30eda1cb49398070826700b42ee86011126171401483e7032102a62ee80390152003201bc039001a177401b80a993823bca01bc039001a157401b83e7005a177430080a90b42224c3f087e30eda1cb4939816b17fe04ca0b5c071001904ce777800d0c020ee40988d3d000624e4309844d1dda26d42e640a993823b9a01bc039001a00dc48b4039806e17741df83ed07663bc47ef8dc91f9a157c44d4037805a17742ca800b09b600dc01c800d00ca0eec2849441026500e626d802d0bba180401c80a9005211a490e93190e623bca099c0b9075902a626d85dd005a1a842ca80af00720eb40ed91528073136c01685dd0c0200e401e80a9005205ac098821f0266372a0b5c0a900760fa2054c0a9007200f401685dd0c0204ac73b8691026711a439840a9805a03dc5fc403989b600b42ee86011de6208405493190072387a054c6010bba3bcc0168ecb104a1f843b6803b1ad600c42b0403b82620f042868830807311ac39840378bba0954016c5dd0c0200dc01680a9039e00ec7798ef11ad6405c38c87e10e1a1db42b0816b007100ee01681e7057200e2016c03b005a00dc2ee81331fbe15946e582b908d239dc90e8131043a3e1a099c02d0076091401b8601026607040e285651b0d071601e86010b460c2a0e0cdc903823cf2099c3c1005a00ec1228015057600f430088271382168c1098f00807700b412280370bba18047798ef11d3a15742d1903f0fc21db40e2803b1c3e04cc777845d127107162ee8ef30aba01c63f88d6a805b091401b85dd0c02)) (q (ReplayFast.packedGroup 6 0xfb46cb4147828e00946d241478712051c6b0816502ff0ad406141659ac202a46d1824502ca3602054c6d3032e05fc6cd8181031a3584513926d0eca1da43bf87dd056a030c1228d8103c202a4119921d0c021a1c182807704224ab41a8929101b905fe0cb838907ce05fc6b0419788ae1b4c2bd8180828f051c6b08949138106061c488cb028e25220bfc147129248720b9c2b91ac1051e2dd8d61028e003c011825504a2097411a8d61035e0ae404281830aae03749568076828f051c6cb41578b2e003a09cc13913a5023e2ee808e803f007c2d841259492049208bc5dd022d055633c84248277003c62441298bba2192089c5dd27d503860ef837c817700945b540ab804a22aa04bc0af112d023e0d683e480ef0ea41bb4059801e22da025c6590441005600a8301001d00560eb80af0096020409d83b9077e008c04c801523b202ec17b404b85b6075c01281d3015e234402c8303112e008c089849507760edc8ec804b005a014c19480b9068a0ff41fb84db0e1201dc0479259098a02aa047c4db23a60b6c8bb8bc70612087c5ae4077880a068c8308d108097008c012854b01ba041c03b90b122ee12e40258b5d01c2087c026861a80ef009400f808e80b3474c01280af044a165402c812907760edc0258077003e0a648d9809680ef0a640e9807701c101662ca80af23a600940e981570792427c0cb810f112a0a6402c815482bf02bc0a1415d810243fc0fb810f0311056e15581d1039a10820a7c44516b904e621989d0824701bc22c81a681ff08b428140ed82ba3b12056cbff044d01661cb8bd680ab003c9c8402380460162021c3ab03ce22140134023803a010c0078052803b010c05680ff04de09dc08d89710bba048c0f18bff049e04e4076800f0b06162c00e887d1fee008c113831d14ea42bc02a826126d601d2091c043015a03fc1378277023617741278bff27fe02b407f8273008609bc13b811b12e2006c54080c71552108c0bf40ff8086482407f8173024604e62ee8043112103fe056804304da1a7c21e85dd01fe22444ed40ff815a09b434f800f02b62762056c043001e02b402c80ff136e04e44b889ad05da25c44d685dd04aa019c4dc8339064a3ad415d82131e0d03fe02c8043001e03fc0078333015a09e402c85dd00860954033814e8273003c021805300b103fe0298970815b003c0e580ad0aa2303413840ad81fe29ac4c98173015a031a07fc04321264e340b940ad8846006c5334043808604e413680ad01fe104c007826f13b2474c0a7c62b0d0904e607f91d3015a104c021800f027209e4199814f0d0903fe05680430652003c07f827904de06042a8834714320ccc55e814d02be4d8437c4181808603fc1378279015a003c0c0855115a106060568551008603fc13c868504de053e31486f881ff03fc09cc00f136e02b42a8863112a503fe021826d029e03fc19f834713b503fe00780ad008609b409c80ff065215441a889c5029a254c9b0815fa3fa05fa0a7c04304da02b4007862b027315444ec40ff815a010c4c2826d0aa2053a021c0ff027205cc08d8349008504e62a880ff0272474c091415b8c52254a09cca07141609cc4c140ff815a154407f91fd0247254c31a80ec81ff254c07f800f039602b4194817f0daa127427590d926e21f144cc906d02ea035401640ed951e29c413989a6815b003c0b9834b0a75003e2c8800f05e1010e50382771305003e007859102bd003e9488591008612cc00780ad020e02ee01282db02121bcc09c81c68087004480980ad025a02b433184b305f2048c5fa80bb2012010c2bc847f0d6e017c0e081d50aea0d7c18740bb8966003c05681310785010e804857508fe314c1068bba801f02b417c85910086076c0e980ad076609ac00780bb0ad2198c1c4802523b203b403292e71c7e06dc35186c681db4a442c88663004a0b6c0dd80c5082e16140768b3b04f609e463c8243140504e6302811a81cb039408d410d89f24fb207ad1d903750336148829300324a12056d2910b2202b42c986dd0966033423f858d051102b634380ad019a2e14259866704ca08d41a8888a815b164405640cda52200940c0825101ea004408080b120e215dc066904b044e056a07ac0250302094408680b101e904360c086dd0966043207ac577004a04e40c080f5034209441a88315037206c413384b30ccd06e60d083b1016e1de20c0c239038204e4122825f047216442bb80250a7e07140568a928273164401292910a9e2ffc45c887d1fee222c3248011027207a20adc64f05a9043641c8667021a0992092cd07134103b607689d104f627ca076c27904fa2d52072c98304fe282a071d1d3130903361318267040e1af421a40c7805a05ca04ec235116502661df800d005a26041e08229087e2fe471f810725220ef419f80dd0525015e2ca8025143e163c04c80570b2a287c04c82250a564444132858f0e86098c0dc802504a2093c05b851b0b62295446b80b9065208a416d82570b2e084424a83bb076e054462f809d018a27844c48b0b0556306204ec00d13823bcc74e833b1dcd02662ca8a1f222200942cb82112312026424a83bb07820edc03b890b03e2094412784b9065202744c080c513c20cb4589827f137d027609781250022091c31b802701d2144c4af88cb10f2096a04cc595143e) (ReplayFast.packedGroup 6 0x359c01b8d68804f181406b87f111121da457b88768043181425c8d651da6014c76a80d7203610042164007800600941dd84b9076e001c3028021004e05fc0178365043e0dc47d6853301c1006e01283bb09720edc00d800700be009e4e08adf043e04d40a3401b877612e41db801b1de5006600282450776009425c83b707ce1a840148019004e3b7c6b88eff1da211a406b868f13dd009e01d805e80330f9c35083bb09720edc00c8031004e00ee2b2817e804f1a2c01340318006181450180d702fd006600186050d4212e401887e10eda00646b2805301ae280a018c5c50e321a3476740298776009425c83b7092a003401480071de635ac7708c6d1de200647658031265a014423487650a6614d42cf859d0fde1cc43b883a10c7e180c1568082800f0eec00689c1026a0fa2002c005002204d40b4400580220eec01284b9076e00141f38135048e00ec003817d0aca2b7c05440078c0a3a6c2e187d91e6e001c7698e9924ce3b52003c60502c2209c6b38d690802001a01dc4b900763b7c6b88ee51d463b0c77580d700a2088c20080d88077017c56f806c800b0eec01284b9076e001401d805f0aca010c2348dd28087000c90e80430422087410f821301ce003c06e814724ee35fa02fcdbd06ca3eca021d21d043e0b3a01dc3bb004a12e41db801b9dbe35c43618ee4800b00941dd8101000a12bc00d40058c0a0eec25c80050aca00f462a88d90ed205ac6c54005876e0eec013800507e5009e6dd83651f61001630280b100220edc1dd884f0fc61cb42328d83000a35dc016860701d201d42678027025e1b92016c0030041006e00186050972006c6b28edd01ae263c4fd84eb0041006e30280190ed21f7481f884f1d4100663f88a250715005e2bf84e50829000e0018017052e04a4228855100e217743384017802e006c00185dd0a9a00641df8079024e01f409b83f7043614dc0cc8066803300642a68017011e00ec049858b00be0ecc0538071271a15440ad82db0b2200b400d80030e0e0ca40508d47008627544f8907913f9028600c854d011e00ec049858b00be0ecc0538551271a1644016801b0142438408540a18b2a017c2c5808f0076024c1d9938d0b221534053809586fe09e441640198a9a005c047803b0126162c02f83b3014e01c49c6855105b61644016801b0b2a006202fc017011e00ec049854d0aa20b6c9c685910b1601c4016801b000616542ee83f707fa0f0c05584cb045e271c02f812d1e2e006623680190c56130a049c071271a005c2a882db0b2200b400d80030b2a177424a811704160eec00c832907fa02ac8bb88ad0086034c4ff862913f9023e00d80030bba023c9528250811f4e3403880030b2a17741fc850322e6008a00bc0170b2a0eec07a4075a3ee114c32893de802f005c08b83c10f5a15442ee8003271a1644016801b0b2a01d484291130dbe22c4047811d22ee088c02a408f8bba000c00d8017022e0f043d68075222622c484286df092a15449c68071005a165449f801880eb165401140718b2a01d404780710776057a03ac075011f154400a40758b2a01c403a80bd08e100ee2ee803a80cf184c3d4405381da1a3476f40458bd6201a01fc2a30185002e17980de8007164400581650005005e2ca80f48017000c2ca880b00ce014c2a8801500160914089839b06c1000e2a885910036000c0338173271a005c24a820b06520b6c01685950032010c01f8635156100fe16d8019007e010e021862909d24184085404382664f6c050403f85b6006431a82b313fd00660d1840504f2230a00bd38d02e600fc2c1858b003600b403385950786005c84f80191e2e1c440d18043054e0b0c47d404387ce03fa00cc03f0786000c2c8858b0036165402189c721fa111400c90b10a9a08f2021c17300ce4e3401f80450a060f0c2c1858b091210e40478093016e010a022c017226a00fc1e1938d0006177425c85910b16006c016859507e609d40d1804508e602549a09113048a032204ac16f10c623ec1c58519093d011604a89c721fa111400c844707ae08f200bc03f078605cc00185910b06006c2ca8361008a08547f6801720ee03a48174173802a000a01fc003002a0f8c1dd897d008e160c2c5806707da05cc16181c9007e073a0b9c3ed00060eec2ca859112fa0ecc1b091bb003600b40338173105a1fcc1bf82b30c5618d42364173852a4e4416488c8800716540118003022e165401187ad0e7a444a085cb611686276207ec0fd13c103ce0af815a81bf00cc06f810b01e605962ca83c101eb000c01140f3810200947bc800d01e6008c1dc860504a2476401088b10782259a079c00d01620ee4007802301ea47641e08079001620d44f0806f209603cc07e410b806602041ba8059a71a47f402c40fd873a0bda042c2b90109037e1df8032806b095c01140339b3a35840a38d970ad200d42db8441009201dc0738313255a46f42a68033013e49242638208806703f469f81471b2e00940198b251b4a156c06f8d9a81fb182c01ac0331b46051c6cb80251b4a36046b0855f006a34fc0b9808507c6366c22d8b2501fa367a01acd61006a00946d2855f1b0200cc59280d5216d00ce01981471b2e0124123807681bf40541d9810a8067059404281471b2e00946d2855b1a7e00cc1ef8d9b16b6181406f4165828e))) (q (q (ReplayFast.packedGroup 6 0xae0b881750296034c015870a80730f4c0a440078082001c1dd83bf007231d45da81f503b21f4a01cc0410b2e00e400383bb07660efc1c4815f176a07d4024805d08b63dcc023806100de03f412391d9083a0f2c1154061877e0eec003804103ea011c01c838900ba01245da8597004a0ecc2b481130236086403d841906ae027c201404782be1acc126404581120232020c00f000e0eec2b483bf00fa2ed406f4039804a095400380471fee091c43e4007804a15a41c4800700ca01140368127007209540238bf9011601ac057811c807301b40228013008215a40368127008a001c1dd802507660efc1c48061011e011c05c8245061a0fb401c8350811f01740608e3f069a04644ec89d10936062c4ea91fd152501862b4806d024e010423f8389000e0174194804505b60eec01283b3077e44d409780a705ea098c1348e3f048a08d42f286af1526439496f84db07be38f407c834d13fa27244fb89bf011e092c9c340418ad201b4022800707760efc1c480c70006018489a804080c3019408b8061011609fc4d3406d808a196c2cb80bc808b055c17d8389000e0194066804506960152022c00717f2231c47f4041824e17ea003c56907660eec0ab81270082001c0238025077e0fb41f180b1008a046407882450eed011603680450222035c293882c80db115402d80c9226a1062003c04708b602bc1f683e30636001c10b8247042a41c4067852714aa03f41228bfa808301b4024806d077e0ecc1dd856902ae049c22d80d5004a010412382cf1e3a036c7b9882d23fa420c97b8a9301b9036e43182d71df901b61df83b3077615a40ab812701aa009406d804100d9036e012825104aa010418386e11e3a03b477e80db1dc903b610f82d681b73a4471280db1df1010630280410059035646080d701aa024425340c19dde05ec15c805d1ce5025e0a28d650536363a03bc4b900ee07740b48c59047d021e13c827f022d01e6057901280db356c15c8d7080b305dc001c00f00b203b405e810d139e000c27484eb13b6474c4c3400380da01e44e685e7139e12744198837010e1b640a3841f0f8e1f0c3e487f50f121ec43f481530bf226ec00184b5012e04e44e840978f12179c25491bb0732103c20481a9018216841e78f370f021f6404b85070b7a18ec31e8538812f16842ad85c68007008c4e7808713a604e44e884a9237640bc1cc83b90862187c04b93a11012000c0aa89da82730bac4ab4079939e12740a3807902c2031c1cc89d12246274c09c84dd03490436086806c82c30e8c03c40cb819601f204bc097130d051e0a3806d80da18c40164147828e109c4ec8631139d051e02c80ed81da021a088c5eb1a99043613e808782d6021c54491fd12b9021e04384db021a2a3c27684df14160cd4543410d810e4f2c8e98a0a810f059c50591d302ce282c0578999022e021c1e2811115022a3c0b38a0b211e1f0c3d887c70f4a05b4194842702d6043403c8a87074605845414087951e059c50581171332423c3e187b10f8e1e940b6832902d6051c543816f017247040438a83066e05860b08a8482df059c0578a0a828f059c505816d0652009405c814682cf05b40b3833102da0ca40128173049d05b60b5816f02da0094127817314f6045c4cc8a0b029a4f2c88f80a30e0d05ce4cc8117046a09dc532416d82d605b41a3895c82db05ac0b6816fa3a625720b6ca7b02d6282c0a69361150505ae00781ca80f34764063405f80be4d8c03c416984b605f42f6416585a6021476141618c7e12642494159867e2dfa0a9c64105ca197a0a3c4f902b2066c269845b07f505160058032827702c40a240418c62017a005c041010a002a06fc00f0bf6008a005c041004a3b0c0058137013101061e08025008201a406f800b1d8605b47c6926d0eca1e64057806f0cd63d2c96983b91efd04de302802c8083002c0208247005a181411f400b80d2037c1c483c100de002c0b68614826b016c064413381620af2002c3c1000904be00a815e8253008c2958237040d000e00182a8824f000c44040b3800602ca08ec00303f1046e0018152822f000c08d40fd800603f208ac0030531044e001851c8137000c04d410b80061bf2083c0030325040e00182ae8203000c0e140ff8006040a07ac003113903b60018b3a818b000c06240e580060652070c0030c3103760018c5681b3000c4c440cd80060372064c00305ed030e0018106817f000c0dd40bd800604ea055c0030a9502a60018b328143000c15040938006287a047c0032705020e00189e080fb000c86b40798006272a03ac00313f501c6001898e80db000c5b2406780062bb202fc0031401014e0018ac280a3000c57340438006287201dc00315dd00de00184748063374401340298696006a013c2c9019900862d181608037000c107813a80330064001819e8033000c0724013800611da003c52f01d20a72002c3b7000e476400240078026001600180070b1e165c01283bb000a0fdc008811504aa094414081351576027c206889d03e5004e0038597004a00140088135045619a412884a3113202fa003c005076e008c8ec802507760ff412a818f0022091c09a8251115e003c011907115261d1c0099390800b001412283b7004a0eec00c801b000e00840068d6b1dce3b2c2d081aa804312e43028021004e) (ReplayFast.packedGroup 6 0x1abc2d48245007a076c0548291036e13dc0494001800e054425c8d4d1c760e443b78705120a000205bd4350c6a0ada059c27d06fd024e08180b3145e2d245a78b470c4a2c7a03ad435005a09fc3a8407181aa024a02fc07100be01d2059c329020600b48b08e3d04fe136c124882d08760c8201cc52d007100c6018803880a7014c01c4045808a00e2009c2570025005e00b8038813b027401c401d84ae0072004c009030d02ae00481b281532a4c01c40a798f600e2052c30d007102862958038813f095c07f409b84ae03d204bc00909f9024e0049330811f095c070408d981200e2045ca55007102260048b5c810f095c480408588fe00e2041d1b3007101f60048e8880f7095c054407984ae028203bc257012501be0fe803880db473401c406b9fea00e2034c2690071019e131803880cb002475b406384ba00e2030c0091d6901760048ebc80b7002476d405780123b0a02ac0091ad901460048e90809f002474f404b8012379a024c0091d09011e0048efc807b08d401c403394f200e2017c267007100a6101803880470024776401980123b82007c009029e0682006c009027a0e0c1f84009804a00240148033007a00140238011001e02c41528003010e2704003800d012e4fe4017400f808e00f40028009005200cc057801101ee045c00781cb004609541288329046a08dc15281910032026c0ed8125029a43a4061403d809600a60068047005200f410f803e807b00a4004800d008e014400281ed03d6008c007821f04260b3c05282cb0196001c055850f071e1da43ee8049016202e41229111007a1d1c0038009008e17fa01ec21f03da0024006804700060d4413d868307ba00f2024c01104a209740c18201152500a6014800d1382001c09e4029801200a40048054807b40fc8218d84801300240038211009100be0068f7905363d6a004c211001a011c0128009000e089415a813d007e12e41688465007a013c07d4009804a08440038051000a002402d802f00ad016e00680470a1e48746288178805f009400384b9042200bc0f7872b0eda1fc40048051048a001c012821100b60f9c3b9805c80b700340028b39097200bc0f7872b0f2a2c4402d805d0c0a4b0202dc0d700b9015e4e0800d165100260288211000e0014008800d008e0024287921d00f205e2004c211004a001c25c89c1008e49d40f7872b0e1a1c0c02b80d10011015e0068b3680a3001c00680471c7615946a64049801a27040b4400d800e0032018c025049e08d48de92ad05f20332006c051006200340244051801a0142029c025049e08d417a91bc80a30ad415c812a809302bc0738fed037d00c6018800d074900de02081428063003443e80e70311009e0ab80cc801b0244006804b05b6009c4e082110212014c16493e5209600b4372836904f6000a013c04b0062009c0148054804f014401284b9044a015a006c04b001a084402982c9004e0cfc5af4031843e0142006c031048a009425c804702a207bc4e0872700a21f741db800d006e0d940248fb28067011c0194037808e360c1b28f348063012c01b89c1042200c4029c0470572160201bc04b004a12e402886fb00a60894007803680af1bec029c2b91c51014602382b91aa500ce10f821d0065012e1588084808f001c02381310095011e02582290772008c8ec8046809701a41588144809318140f04047878202641dc81e5026900c601280308087008c8ec81348077455401cc039233600ec01c91fd15a64f643158ad0807300ec01c80470652010c0ab8ad100c60d3c1a38a1900b6014a021d2910085011e01c80470d0e012a023c0390076011c5698157009218c437c404780460afc021c03900c2010a01cc03b00722b3201dc15706c600ec8fe811480872ba402480628077010c01d815704fe015a021c363012500ee37c8047007647f4028806500864efc0ab806680cb011c8e9803a808f008c2cb80468097018c2cb802280734a44025803900c7018c032403980464534025803915d5014e059806b158a014c0318ac1229a008a029c05300d62b144d591fd1582018413f8abc80d74a44059406580722bc2024c05700ce012c024406380c2015c01c8ad304fe00ea030c039009604fc510802302b22b1c17d92090652016e9b186f880af00e44db89b90df2012c4d693bf01c5012e011834b16fd012613f8ad0808f18ac0334041800a21f201cc6350df100ae012815f0286001c1e185750056163c01c8041062202fc01180111292032c87e9009152602c40254041800e0f0c2ba802b0a7e163c01c8bb502be050c1d183a700820d2c19f905d255a412c091894905b9010601191b30bfa032c0c24039a106081487f823b1256018c8d9810a8057001c1e18575004a2ed40728211005643fc293914f218a24ac08786af203a0f9c02d8aa51f8605e427e84ad0aa500ae00383c301ca00ac1d38039050208440128bb502be050c09d8041008e0fdc05d84110d2e15f403b4047816e09141158357036901061f982fd07fa10441ab824504a608aa015c211000e0f0c2ba8025028603dc0af83290622044c062808301b203cc0378033281e1d7c38b802b09b614641fe824500ad00e600380e504220f0c2ba814301ee2ed40af83290a9a07f401c83110226031404180d901e601bc019940f0ebe1c5c01585190125)) (q (ReplayFast.packedGroup 5 0x940048164801b0004013800303b20a7c3d680ef0341000e00080030016055c04080588007000c000807f02ae009401b800f042208ac009800d03fe02b47fb4013800e051402b80650aba21e402e400f80b20404030400d80023fdc0208157000e067404b8b068007000c00280f7065200040ab8007004a057c015805d00b2163c006800f008a027c03b8013014609145e0808f068e238403c8055008e016c1b6804e802700040ab802500060014015805d00b2163c0078045001a084400382510b7e01e402a804700b6012c2ae88bc801f00340008157004a000c002802b00ba01642c78bb502be03dc194809b1386041c289806f04fe23d400780a3048a2f0401781630d7a1abc35b8347237a1a6c2bd8620801f00040ab8003000a00ac02e807113850036000815700060014015805d00b2057c0ae4003800e00040128165000600260fa84a9001e04dc4c040038002055c00380590156030a000c00300024a440008007001200140088247001a424c3838bfb042a02bc7f681b101d20dcc17d80970d5a00b485080b3105900360048011000a000400383490696041417d80e9012e00b4a1a827d271e072a004c0090eee000417d80cd006a00ec9af400980020bec000834b067e001c01280cd001a09149af8008801b01c405b40099a9a0c1c71d8e3f00421502000c0010007001c1e081310012026411483b9008500060ab80250002004c0038003044a00341088091097200fc09e87f11fc628443b4827700a22bdc024400d8006161c1128211004a00040098bff0022001400384b9014e014c0418281007e120c006804d075e01f2001c035000204b41818011004a004c5ff80030e0e093c002803117f6005408f82590d5a439404a40158052018c28a4013800202bc0ab800100220014003801300f60414074809680270004009858f044a00440038025010602940458351048a22ba009c035002600041818011000a001c05080830122096408f86bd00da271a009c0350002032c18182cd025a00440028007004a02a405880170785000600a8007003608942cb800100321ddc5fc84af0026020c04680890191006600d80010eee001c112802500121c1c2c7859705b60bd489a909f033a004c0538039010601bc034822f0522173c00f807300e90006003801b042208942cb803d076e1254194858f05b60bd425484af0026056c041800105060d9c044802d0206032436c852322c2006401187c7169e2bcc5a3847b26b9000601283071a9a000471f809d0c0a035c02f403d800e006c1088225004a00242c7859705b60bd489a909f0002067403d8083010a01a40338135045e) (q (ReplayFast.packedGroup 2 0x2c1dc8157000e00940ec8081004e03ac904906502420cfc356849102664ab4447814102460dfc04b80b4800b0034000822b0012000c0068011000a00048a0808700660a92006c009000a000c013800d20ba2bea006c00900220014000801d000607643a38bb521360a94832806b02510026000800d000e) (ReplayFast.packedGroup 0 0x600141e090830002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28703 : (runProg 6 (evenMask 217) (s28703,get4 s28703 0) p28703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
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
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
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
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  intro h24 h26 h58 h72 h76 h82 h86 h88 h90 h100 h102 h104 h106 h116
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3873,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z952,(R Z4901 u72 72),Z952,Z952⟩,⟨Z1978,Z6024,Z1978,Z1978⟩,⟨Z2859,Z6995,Z2859,Z2859⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z4186,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u24 (R Z1203 u22 22) 24),Z5260,(R u24 (R Z1203 u22 22) 24),(R u24 (R Z1203 u22 22) 24)⟩,⟨Z2211,(R Z6220 u82 82),Z2211,Z2211⟩,⟨(R u127 Z3165 127),(R Z7175 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u76 Z486 76),Z4524,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1440 76),(R Z5633 u106 106),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u102 Z2394 102),Z6564,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3353,(R Z7300 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z707,Z4732,Z707,Z707⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5830,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 Z2678 116),Z6781,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3665,Z7662,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3978 u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,Z5101,Z984,Z984⟩,⟨Z2038,Z6108,Z2038,Z2038⟩,⟨(R Z2961 u122 122),(R Z7047 u82 82),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z244,Z4242,Z244,Z244⟩,⟨(R u26 Z1294 26),Z5299,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z6323 u104 104),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R Z3228 u122 122),(R Z7198 u82 82),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u76 Z593 76),Z4626,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1495,Z5659,Z1495,Z1495⟩,⟨Z2478,(R Z6639 u104 104),Z2478,Z2478⟩,⟨Z3467,(R Z7378 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z727 15),(R Z4780 u72 72),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1789 u36 36),(R Z5848 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2706 49),Z6824,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3716,(R Z7713 u104 104),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4024 u72 72) u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1065,(R Z5173 u106 106),Z1065,Z1065⟩,⟨(R Z2130 u106 106),Z6150,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),Z7102,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4366,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1356,Z5450,Z1356,Z1356⟩,⟨Z2319,Z6444,Z2319,Z2319⟩,⟨(R u127 Z3259 127),(R Z7234 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u76 Z614 76),(R Z4660 u106 106),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨Z1529,Z5729,Z1529,Z1529⟩,⟨(R u113 Z2528 113),Z6720,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3569,Z7567,Z3569,Z3569⟩⟩,⟨⟨(R u79 Z753 79),(R Z4835 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5869,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R Z2775 u22 22),Z6851,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3756,Z7755,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4138,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z5209,Z1171,Z1171⟩,⟨Z2149,(R Z6194 u82 82),Z2149,Z2149⟩,⟨(R u116 Z3106 116),(R Z7130 u104 104),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4472,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u26 Z1398 26),Z5496,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2352,(R Z6508 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3293 127),(R (R Z7258 u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5748,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u58 (R u49 Z2549 49) 58),(R Z6752 u82 82),(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩,⟨Z3619,Z7608,Z3619,Z3619⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4881 u72 72),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1956 102),Z5986,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z6905 u82 82),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,⟨Z3816,Z7833,Z3816,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3879,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z965,Z5061,Z965,Z965⟩,⟨Z1998,Z6056,Z1998,Z1998⟩,⟨(R u116 Z2886 116),(R Z7016 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u1 Z200 1),Z4206,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1273,Z5264,Z1273,Z1273⟩,⟨Z2229,Z6242,Z2229,Z2229⟩,⟨(R u58 Z3182 58),(R Z7179 u82 82),(R u58 Z3182 58),(R u58 Z3182 58)⟩⟩,⟨⟨(R u15 Z524 15),Z4534,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1465,(R Z5637 u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6587,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3373,Z7333,Z3373,Z3373⟩⟩,⟨⟨Z713,(R Z4760 u72 72),Z713,Z713⟩,⟨Z1712,Z5834,Z1712,Z1712⟩,⟨(R u116 Z2684 116),Z6788,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3680,Z7673,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,(R Z3992 u72 72),Z35,Z35⟩,⟨(R u116 Z1016 116),Z5135,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨(R (R Z2051 u36 36) u38 38),Z6124,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u58 Z2977 58),Z7058,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4320,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z5303,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6411,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u63 Z3247 63),(R Z7217 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u76 Z601 76),Z4636,(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1500,(R Z5688 u106 106),Z1500,Z1500⟩,⟨Z2503,Z6656,Z2503,Z2503⟩,⟨Z3493,Z7412,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z738 15),(R Z4800 u72 72),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1799 100),(R Z5852 u106 106),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2727 113),Z6831,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3725,Z7723,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4032 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1112 86),(R Z5177 u106 106),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2135,Z6163,Z2135,Z2135⟩,⟨(R u127 Z3045 127),Z7109,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4438,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1369,(R Z5457 u106 106),Z1369,Z1369⟩,⟨Z2328,Z6464,Z2328,Z2328⟩,⟨Z3264,(R Z7240 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z618,(R Z4668 u106 106),Z618,Z618⟩,⟨(R u86 Z1540 86),(R Z5733 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2532 113),(R Z6731 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3579,Z7574,Z3579,Z3579⟩⟩,⟨⟨(R u15 Z761 15),(R Z4845 u72 72),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1892 u38 38),(R Z5886 u82 82),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6865 u104 104),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3761,(R Z7776 u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,Z4148,Z141,Z141⟩,⟨(R Z1180 u88 88),(R Z5215 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u58 Z2153 58),(R Z6202 u82 82),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨Z3124,Z7135,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z441 65),Z4490,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u26 Z1407 26),Z5504,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2360,Z6536,Z2360,Z2360⟩,⟨(R u127 Z3298 127),(R Z7267 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z688,Z4706,Z688,Z688⟩,⟨Z1644,Z5752,Z1644,Z1644⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6756 u82 82),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3635,(R Z7636 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4885 u72 72) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1960 102),Z5996,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u63 Z2815 63),(R Z6913 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,Z5069,Z970,Z970⟩,⟨Z2015,(R Z6075 u104 104),Z2015,Z2015⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z7037 u82 82),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u65 Z225 65),Z4222,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1282 u90 90),(R Z5285 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2240,Z6256,Z2240,Z2240⟩,⟨Z3197,(R Z7186 u82 82),Z3197,Z3197⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4542,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1471,Z5646,Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6611,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3395,Z7349,Z3395,Z3395⟩⟩,⟨⟨Z717,(R Z4767 u72 72),Z717,Z717⟩,⟨(R Z1736 u36 36),(R Z5839 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u116 (R u100 Z2690 100) 116),(R Z6811 u104 104),(R u116 (R u100 Z2690 100) 116),(R u116 (R u100 Z2690 100) 116)⟩,⟨Z3690,Z7683,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4004 u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1046 u22 22),Z5144,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2083,Z6132,Z2083,Z2083⟩,⟨(R u58 (R u26 Z2981 26) 58),Z7069,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4340,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z5309,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨(R u76 Z2287 76),Z6420,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3251 127),(R Z7223 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4646,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u26 Z1506 26),Z5694,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u49 Z2510 49),Z6668,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3500,(R Z7437 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z744 79),(R Z4807 u72 72),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1846 100),Z5857,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2738 113),Z6835,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3733,Z7737,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4040 u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),Z5184,(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨Z2140,(R Z6174 u82 82),Z2140,Z2140⟩,⟨(R u127 Z3056 127),Z7116,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u24 Z365 24),Z4448,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1388,Z5462,Z1388,Z1388⟩,⟨Z2342,Z6480,Z2342,Z2342⟩,⟨(R u63 Z3268 63),(R Z7246 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4678,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1549 u90 90),(R Z5737 u106 106),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2536 113),Z6737,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3593,Z7583,Z3593,Z3593⟩⟩,⟨⟨(R u15 Z768 15),(R Z4853 u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u102 Z1899 102),Z5960,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),Z6876,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3765,Z7789,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4166,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u24 Z1189 24),Z5221,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2158,(R (R Z6207 u82 82) u104 104),Z2158,Z2158⟩,⟨(R u63 Z3140 63),(R Z7152 u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4498,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1425,Z5508,Z1425,Z1425⟩,⟨(R Z2369 u38 38),Z6547,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3317,(R (R Z7274 u82 82) u104 104),Z3317,Z3317⟩⟩,⟨⟨Z694,Z4714,Z694,Z694⟩,⟨Z1655,(R Z5820 u106 106),Z1655,Z1655⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6762 u82 82),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3642,(R Z7645 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z917,(R Z4890 u72 72),Z917,Z917⟩,⟨(R u102 Z1970 102),Z6008,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2840 127),Z6972,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3931,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z976 24),Z5091,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨(R Z2025 u104 104),(R Z6102 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7042 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4234,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1287,(R Z5294 u106 106),Z1287,Z1287⟩,⟨Z2245,Z6280,Z2245,Z2245⟩,⟨Z3223,(R Z7192 u82 82),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z551 79),Z4550,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1482,Z5650,Z1482,Z1482⟩,⟨Z2465,Z6623,Z2465,Z2465⟩,⟨Z3458,(R Z7363 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z721,(R Z4773 u72 72),Z721,Z721⟩,⟨Z1765,(R Z5844 u106 106),Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z6820,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3697,(R Z7698 u104 104),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4008 u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1053 86),Z5168,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2121,(R Z6144 u104 104),Z2121,Z2121⟩,⟨Z3018,Z7096,Z3018,Z3018⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4358,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨(R u58 (R u26 Z1308 26) 58),Z5432,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2303,Z6430,Z2303,Z2303⟩,⟨(R u127 Z3255 127),(R Z7229 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u76 Z610 76),(R Z4652 u106 106),(R u76 Z610 76),(R u76 Z610 76)⟩,⟨(R u26 Z1513 26),Z5706,(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2524 49),Z6713,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3524,(R Z7461 u104 104),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z748 79),(R Z4812 u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5863,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2750,Z6843,Z2750,Z2750⟩,⟨Z3742,(R Z7749 u104 104),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4048 u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1130 24),Z5189,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2145,(R Z6186 u82 82),Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z7123,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z375,Z4464,Z375,Z375⟩,⟨Z1393,(R Z5491 u106 106),Z1393,Z1393⟩,⟨Z2347,Z6496,Z2347,Z2347⟩,⟨(R u63 Z3272 63),(R Z7251 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4688,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5743,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2541,Z6743,Z2541,Z2541⟩,⟨Z3614,Z7593,Z3614,Z3614⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4857 u72 72),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1906 102),Z5968,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2793 102),Z6891,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3810,(R Z7818 u104 104),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z4176,(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u24 Z1199 24),Z5245,(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2203,(R Z6214 u82 82),Z2203,Z2203⟩,⟨(R u127 Z3154 127),Z7158,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u26 Z465 26),Z4508,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨(R u76 Z1430 76),Z5605,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u102 Z2383 102),Z6555,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3325,(R Z7281 u82 82),Z3325,Z3325⟩⟩,⟨⟨Z702,Z4722,Z702,Z702⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5825,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6772 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3649,Z7650,Z3649,Z3649⟩⟩,⟨⟨Z948,(R Z4897 u72 72),Z948,Z948⟩,⟨(R (R u102 Z1974 102) u104 104),Z6015,(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨(R u127 Z2849 127),Z6978,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3874,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z960,(R Z4902 u72 72),Z960,Z960⟩,⟨Z1980,(R Z6034 u82 82),Z1980,Z1980⟩,⟨(R u24 Z2874 24),Z6996,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨Z194,Z4188,Z194,Z194⟩,⟨Z1235,(R Z5261 u106 106),Z1235,Z1235⟩,⟨Z2212,(R Z6226 u82 82),Z2212,Z2212⟩,⟨(R u127 Z3166 127),(R Z7176 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z496 76),(R Z4526 u106 106),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R Z1442 u90 90),(R Z5634 u106 106),(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R Z2397 u106 106),(R Z6575 u104 104),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3357,Z7321,Z3357,Z3357⟩⟩,⟨⟨Z709,(R Z4751 u72 72),Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5831,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u100 Z2679 100) 116),Z6783,(R u116 (R u100 Z2679 100) 116),(R u116 (R u100 Z2679 100) 116)⟩,⟨Z3666,(R Z7667 u104 104),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3980 u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z987 24),Z5116,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2039,Z6118,Z2039,Z2039⟩,⟨(R u58 (R u26 Z2969 26) 58),(R Z7048 u82 82),(R u58 (R u26 Z2969 26) 58),(R u58 (R u26 Z2969 26) 58)⟩⟩,⟨⟨Z247,Z4250,Z247,Z247⟩,⟨(R u58 (R u26 Z1295 26) 58),Z5300,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R u100 Z2273 100),Z6336,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3229 u122 122),(R Z7200 u82 82),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u76 Z594 76),Z4628,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1496,Z5660,Z1496,Z1496⟩,⟨Z2479,(R Z6640 u104 104),Z2479,Z2479⟩,⟨Z3488,(R Z7381 u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u15 Z730 15),(R Z4781 u72 72),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u100 Z1796 100),(R Z5849 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u49 Z2707 49),Z6825,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3718,(R Z7714 u104 104),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4026 u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1075,(R Z5174 u106 106),Z1075,Z1075⟩,⟨(R Z2131 u106 106),Z6152,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3031 63),Z7105,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4422,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1362,Z5451,Z1362,Z1362⟩,⟨Z2321,Z6452,Z2321,Z2321⟩,⟨(R u127 Z3260 127),(R Z7236 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4661 u106 106),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1530,Z5730,Z1530,Z1530⟩,⟨(R u113 Z2529 113),Z6721,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3572,Z7568,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z754 79),(R Z4836 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5870,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6858,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3758,Z7757,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1176 u88 88),Z5210,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u58 Z2150 58),(R Z6195 u82 82),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u116 Z3115 116),Z7131,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4482,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1401,Z5499,Z1401,Z1401⟩,⟨Z2354,Z6512,Z2354,Z2354⟩,⟨(R u127 Z3294 127),(R Z7260 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4698,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1606,Z5749,Z1606,Z1606⟩,⟨(R u58 (R u49 Z2550 49) 58),(R Z6753 u82 82),(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩,⟨Z3620,(R Z7613 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4882 u72 72),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1957 102),Z5988,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u102 (R u86 Z2799 86) 102),(R Z6906 u82 82),(R u102 (R u86 Z2799 86) 102),(R u102 (R u86 Z2799 86) 102)⟩,⟨Z3817,Z7835,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z966,Z5062,Z966,Z966⟩,⟨Z1999,Z6060,Z1999,Z1999⟩,⟨(R u116 Z2896 116),(R Z7017 u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u1 Z201 1),Z4208,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1274,Z5265,Z1274,Z1274⟩,⟨Z2236,Z6244,Z2236,Z2236⟩,⟨(R u58 Z3194 58),(R (R Z7181 u82 82) u104 104),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u15 Z530 15),Z4536,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1467,Z5639,Z1467,Z1467⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6588,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R Z7336 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z714,(R (R Z4761 u72 72) u106 106),Z714,Z714⟩,⟨(R (R Z1733 u36 36) u38 38),Z5835,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2685 100) 116),Z6789,(R u116 (R u100 Z2685 100) 116),(R u116 (R u100 Z2685 100) 116)⟩,⟨Z3684,Z7674,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3998 u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5136,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6128,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u58 (R u26 Z2978 26) 58),(R Z7061 u104 104),(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4322,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u26 Z1300 26),Z5306,(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R u76 Z2278 76),Z6412,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3248 127),(R Z7218 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4638,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨(R u26 Z1501 26),(R Z5689 u106 106),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R Z2504 u104 104),Z6659,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3495,(R Z7416 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z741 15),(R Z4801 u72 72),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1800 100),Z5853,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2731 113),(R Z6832 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3726,Z7725,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4034 u72 72),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u86 Z1122 86),Z5179,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2137,Z6164,Z2137,Z2137⟩,⟨(R u127 Z3049 127),(R Z7111 u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4440,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,Z5458,Z1375,Z1375⟩,⟨Z2330,(R Z6467 u104 104),Z2330,Z2330⟩,⟨(R u63 Z3265 63),(R (R Z7241 u82 82) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4670 u106 106),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1541 86),(R Z5734 u106 106),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2533 113),Z6732,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3585,Z7576,Z3585,Z3585⟩⟩,⟨⟨(R u15 Z762 15),(R Z4846 u72 72),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1893 u38 38),Z5947,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2781,(R Z6867 u104 104),Z2781,Z2781⟩,⟨Z3762,(R Z7777 u104 104),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4160,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1181,Z5218,Z1181,Z1181⟩,⟨Z2154,(R Z6204 u82 82),Z2154,Z2154⟩,⟨(R u63 Z3127 63),Z7139,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4492,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u26 Z1409 26),Z5505,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2361,Z6538,Z2361,Z2361⟩,⟨(R u127 Z3299 127),(R Z7270 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z689,Z4708,Z689,Z689⟩,⟨Z1645,(R Z5817 u106 106),Z1645,Z1645⟩,⟨(R u113 Z2573 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3637,Z7638,Z3637,Z3637⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z4886 u72 72) u106 106),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u102 Z1967 102),Z5999,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u63 Z2826 63),(R Z6939 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z971 24),Z5070,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2016,Z6079,Z2016,Z2016⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z7038 u82 82),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u65 Z226 65),Z4224,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1283 u90 90),Z5288,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,Z6260,Z2241,Z2241⟩,⟨Z3201,(R Z7189 u82 82),Z3201,Z3201⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4544,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1478,Z5647,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6614,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3451,(R Z7355 u104 104),Z3451,Z3451⟩⟩,⟨⟨Z718,(R Z4769 u72 72),Z718,Z718⟩,⟨(R Z1737 u38 38),(R Z5840 u106 106),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2691 116),Z6816,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3691,(R Z7690 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4005 u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1048 u22 22),Z5145,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2084,Z6136,Z2084,Z2084⟩,⟨(R u58 (R u26 Z2983 26) 58),Z7070,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4344 u106 106),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z5310,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6423 u104 104),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u127 Z3252 127),(R Z7225 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4648,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u26 Z1507 26),Z5700,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u49 Z2514 49),Z6675,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3505,Z7440,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z745 79),(R Z4809 u72 72),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z5858,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u113 Z2739 113),Z6837,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3735,Z7739,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4042 u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u86 Z1126 86) u88 88),Z5186,(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2141,(R Z6176 u82 82),Z2141,Z2141⟩,⟨(R u127 Z3057 127),Z7118,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z366,Z4456,Z366,Z366⟩,⟨Z1389,Z5463,Z1389,Z1389⟩,⟨Z2343,Z6488,Z2343,Z2343⟩,⟨(R u63 Z3269 63),(R Z7248 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4680,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5739,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2537 113),Z6738,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3595,Z7584,Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4854 u72 72),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1900 102),(R Z5962 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u102 (R u86 Z2789 86) 102),Z6879,(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,⟨Z3769,(R Z7798 u104 104),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4168,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R u24 Z1190 24),Z5235,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2189,(R (R Z6208 u82 82) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3151 127),(R Z7153 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4500,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u76 Z1426 76),(R Z5601 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u102 Z2376 102),Z6548,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3318,(R (R Z7276 u82 82) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z695,Z4716,Z695,Z695⟩,⟨(R Z1656 u88 88),(R Z5821 u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6766,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3644,Z7646,Z3644,Z3644⟩⟩,⟨⟨Z922,(R Z4891 u72 72),Z922,Z922⟩,⟨(R (R u102 Z1971 102) u104 104),Z6009,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨(R u127 Z2841 127),Z6973,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3946 u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z978,(R Z5095 u106 106),Z978,Z978⟩,⟨(R Z2027 u104 104),(R Z6103 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2955 113),(R Z7043 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4236,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u26 Z1290 26),(R Z5295 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2248,Z6288,Z2248,Z2248⟩,⟨(R Z3224 u122 122),(R Z7194 u82 82),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z555 79),Z4552,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1483,Z5652,Z1483,Z1483⟩,⟨Z2475,(R Z6631 u104 104),Z2475,Z2475⟩,⟨Z3460,Z7365,Z3460,Z3460⟩⟩,⟨⟨Z722,(R Z4776 u72 72),Z722,Z722⟩,⟨Z1782,(R Z5845 u106 106),Z1782,Z1782⟩,⟨Z2700,Z6821,Z2700,Z2700⟩,⟨Z3701,Z7700,Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4018 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1057 86),Z5169,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2122,Z6146,Z2122,Z2122⟩,⟨(R u63 Z3019 63),Z7097,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z300,Z4360,Z300,Z300⟩,⟨(R u26 Z1309 26),Z5440,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2304,Z6432,Z2304,Z2304⟩,⟨(R u127 Z3256 127),(R Z7230 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4654 u106 106),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1516,Z5707,Z1516,Z1516⟩,⟨(R u113 Z2525 113),(R Z6714 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3525,(R Z7469 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z750 79),(R Z4827 u72 72),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5864,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2753,Z6844,Z2753,Z2753⟩,⟨Z3745,(R Z7750 u104 104),Z3745,Z3745⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4122,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,Z5190,Z1155,Z1155⟩,⟨(R u58 Z2146 58),(R Z6188 u82 82),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨Z3071,Z7124,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z415 1),Z4466,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1394,(R Z5492 u106 106),Z1394,Z1394⟩,⟨Z2348,Z6500,Z2348,Z2348⟩,⟨(R u63 Z3274 63),(R Z7252 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4690,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5745,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6746,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩,⟨Z3615,Z7595,Z3615,Z3615⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4858 u72 72),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1911,Z5980,Z1911,Z1911⟩,⟨(R u86 Z2794 86),(R Z6894 u104 104),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3811,(R Z7819 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4178,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨(R u24 Z1200 24),Z5247,(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2204,(R Z6215 u82 82),Z2204,Z2204⟩,⟨(R u127 Z3162 127),Z7159,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z466,Z4510,Z466,Z466⟩,⟨(R u76 Z1437 76),Z5606,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u102 Z2388 102),Z6556,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3326,(R Z7283 u82 82),Z3326,Z3326⟩⟩,⟨⟨Z703,Z4724,Z703,Z703⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5826,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),Z6774,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3651,(R Z7653 u104 104),Z3651,Z3651⟩⟩,⟨⟨Z949,(R Z4898 u72 72),Z949,Z949⟩,⟨(R u102 Z1975 102),Z6016,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u127 Z2850 127),(R Z6985 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,(R Z4903 u72 72),Z961,Z961⟩,⟨Z1983,(R Z6036 u82 82),Z1983,Z1983⟩,⟨(R u24 Z2875 24),Z6997,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u1 Z195 1),Z4194,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u26 Z1236 26),Z5262,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2214,(R Z6227 u82 82),Z2214,Z2214⟩,⟨Z3175,(R Z7177 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4528 u106 106),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1447,(R Z5635 u106 106),Z1447,Z1447⟩,⟨Z2401,(R Z6576 u104 104),Z2401,Z2401⟩,⟨Z3359,(R Z7325 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z710,(R Z4753 u72 72),Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5832,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u100 Z2681 100) 116),Z6785,(R u116 (R u100 Z2681 100) 116),(R u116 (R u100 Z2681 100) 116)⟩,⟨Z3668,(R Z7668 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3982 u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1005 116),Z5127,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2040,Z6120,Z2040,Z2040⟩,⟨(R u58 Z2971 58),(R Z7051 u82 82),(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4252,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u26 Z1296 26),Z5301,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u76 Z2275 76),Z6404,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u63 Z3232 63),(R Z7215 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z595 76),Z4630,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1497,Z5661,Z1497,Z1497⟩,⟨(R Z2501 u104 104),(R Z6647 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3489,Z7384,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z731 15),(R Z4782 u72 72),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1797 100),(R Z5850 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u49 Z2717 49),Z6827,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3719,(R Z7716 u104 104),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4028 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u86 Z1110 86),(R Z5175 u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2133 u106 106),Z6155,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3036 63),Z7107,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z340 79),Z4426,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,Z5452,Z1364,Z1364⟩,⟨Z2326,Z6454,Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R Z7238 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u76 Z616 76),(R Z4662 u106 106),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u86 Z1534 86),Z5731,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2530 113),(R Z6724 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3575,(R Z7571 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R Z4838 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1871,Z5871,Z1871,Z1871⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6863 u104 104),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3759,Z7759,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4142,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1177 u88 88),Z5211,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2151,(R Z6196 u82 82),Z2151,Z2151⟩,⟨(R u116 Z3117 116),Z7132,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4486 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5502,Z1403,Z1403⟩,⟨Z2355,Z6516,Z2355,Z2355⟩,⟨(R u127 Z3296 127),(R Z7263 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z669,Z4700,Z669,Z669⟩,⟨(R u24 Z1617 24),Z5750,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u49 Z2551 49),(R Z6754 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3632,Z7623,Z3632,Z3632⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z4883 u72 72) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1958 102),Z5990,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2806,(R (R Z6910 u82 82) u104 104),Z2806,Z2806⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,(R Z5066 u106 106),Z967,Z967⟩,⟨Z2001,Z6062,Z2001,Z2001⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z7018 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z213 1),Z4210,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1277,Z5266,Z1277,Z1277⟩,⟨Z2237,Z6248,Z2237,Z2237⟩,⟨(R u58 Z3195 58),(R Z7183 u82 82),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4538,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1469,Z5640,Z1469,Z1469⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6595,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3378,Z7338,Z3378,Z3378⟩⟩,⟨⟨Z715,(R Z4764 u72 72),Z715,Z715⟩,⟨(R (R Z1734 u36 36) u38 38),Z5836,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2687 100) 116),Z6806,(R u116 (R u100 Z2687 100) 116),(R u116 (R u100 Z2687 100) 116)⟩,⟨Z3686,Z7676,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4000 u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,Z5137,Z1023,Z1023⟩,⟨(R (R Z2053 u36 36) u38 38),Z6130,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u58 Z2979 58),Z7062,(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u86 Z281 86),Z4326,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z5307,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨(R u100 Z2285 100),Z6416,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u127 Z3249 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4640,(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1503,(R Z5690 u106 106),Z1503,Z1503⟩,⟨(R Z2505 u104 104),Z6660,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3496,(R Z7427 u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u79 Z742 79),(R Z4802 u72 72),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1808,Z5855,Z1808,Z1808⟩,⟨(R u113 Z2732 113),Z6833,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3729,Z7733,Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z88,(R Z4036 u72 72),Z88,Z88⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5181,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2138,(R Z6170 u82 82),Z2138,Z2138⟩,⟨(R u127 Z3050 127),Z7112,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4442 u106 106),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,Z5460,Z1376,Z1376⟩,⟨Z2338,(R Z6468 u104 104),Z2338,Z2338⟩,⟨(R u63 Z3266 63),(R Z7243 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4672 u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1542,(R Z5735 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2534 113),Z6735,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3589,Z7578,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z766 15),(R Z4851 u72 72),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1894 u38 38),Z5954,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2782 102),Z6869,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3763,(R Z7778 u104 104),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4162 u106 106),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u24 Z1187 24),Z5219,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u58 Z2155 58),(R (R Z6205 u82 82) u104 104),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R u63 Z3128 63),(R Z7145 u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4494,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1412,Z5506,Z1412,Z1412⟩,⟨Z2364,Z6539,Z2364,Z2364⟩,⟨(R u127 Z3300 127),(R (R Z7272 u82 82) u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z692,Z4710,Z692,Z692⟩,⟨(R Z1653 u88 88),(R Z5818 u106 106),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2608 49),(R Z6759 u82 82),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3639,Z7639,Z3639,Z3639⟩⟩,⟨⟨(R u26 Z879 26),(R (R Z4887 u72 72) u106 106),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u102 Z1968 102),(R Z6003 u104 104),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2834 127),Z6959,(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z973,Z5071,Z973,Z973⟩,⟨Z2022,Z6083,Z2022,Z2022⟩,⟨(R u49 Z2932 49),(R Z7040 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4228 u106 106),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1285 u90 90),Z5289,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2242,Z6272,Z2242,Z2242⟩,⟨Z3213,(R Z7190 u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4546,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1479,Z5648,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6615,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3452,Z7356,Z3452,Z3452⟩⟩,⟨⟨Z719,(R Z4771 u72 72),Z719,Z719⟩,⟨(R u102 (R u100 Z1750 100) 102),(R Z5842 u106 106),(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u116 (R u100 Z2692 100) 116),Z6818,(R u116 (R u100 Z2692 100) 116),(R u116 (R u100 Z2692 100) 116)⟩,⟨Z3694,Z7692,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4006 u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u86 Z1051 86),Z5146,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2104,Z6140,Z2104,Z2104⟩,⟨(R u58 (R u26 Z2984 26) 58),(R Z7075 u104 104),(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u102 Z291 102),Z4348,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u58 (R u26 Z1306 26) 58),Z5311,(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2295,(R Z6424 u104 104),Z2295,Z2295⟩,⟨(R u127 Z3253 127),(R Z7227 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u76 Z607 76),(R Z4649 u106 106),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1510,Z5703,Z1510,Z1510⟩,⟨(R u49 Z2518 49),Z6676,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3517,Z7444,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z746 79),(R Z4810 u72 72),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1848 100),Z5859,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2744 113),(R Z6841 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3739,Z7746,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4044 u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u86 (R Z1128 u82 82) 86) u88 88),Z5187,(R (R u86 (R Z1128 u82 82) 86) u88 88),(R (R u86 (R Z1128 u82 82) 86) u88 88)⟩,⟨(R u58 Z2142 58),(R Z6182 u82 82),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u127 Z3061 127),Z7120,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4458,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1390,Z5485,Z1390,Z1390⟩,⟨Z2344,Z6494,Z2344,Z2344⟩,⟨(R u63 Z3270 63),(R Z7249 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4682,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5740,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2538 113),(R Z6741 u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3596,(R Z7590 u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z787 79),(R Z4855 u72 72),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1901 102),(R Z5963 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2790,Z6889,Z2790,Z2790⟩,⟨Z3773,(R Z7801 u104 104),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z4170,(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u24 Z1191 24),Z5236,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2191,(R Z6210 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3152 127),(R Z7154 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z455,Z4502,Z455,Z455⟩,⟨(R u76 Z1428 76),Z5602,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2377,Z6551,Z2377,Z2377⟩,⟨Z3320,(R Z7278 u82 82),Z3320,Z3320⟩⟩,⟨⟨Z696,Z4718,Z696,Z696⟩,⟨(R Z1657 u88 88),(R Z5822 u106 106),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6767,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3645,Z7647,Z3645,Z3645⟩⟩,⟨⟨Z938,(R Z4892 u72 72),Z938,Z938⟩,⟨(R (R u102 Z1972 102) u104 104),Z6011,(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6975 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3951,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z981 24),Z5099,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨(R Z2028 u104 104),(R Z6104 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),(R Z7044 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4238,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R Z5296 u106 106),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2254,Z6310,Z2254,Z2254⟩,⟨(R Z3225 u122 122),(R (R Z7195 u82 82) u104 104),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4622 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1490,Z5655,Z1490,Z1490⟩,⟨Z2476,(R Z6632 u104 104),Z2476,Z2476⟩,⟨Z3463,Z7368,Z3463,Z3463⟩⟩,⟨⟨Z723,(R (R Z4777 u72 72) u106 106),Z723,Z723⟩,⟨(R Z1787 u36 36),(R Z5846 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2701 49),(R Z6822 u104 104),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3703,(R Z7705 u104 104),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4020 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u86 Z1058 86),Z5171,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2125,Z6147,Z2125,Z2125⟩,⟨(R u63 Z3023 63),Z7098,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z308 15),Z4362,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1341,Z5443,Z1341,Z1341⟩,⟨Z2317,Z6434,Z2317,Z2317⟩,⟨(R u127 Z3257 127),(R (R Z7231 u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u76 Z612 76),(R Z4656 u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R u26 Z1519 26),(R Z5725 u106 106),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2526 113),Z6718,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,(R Z7470 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z751 79),(R Z4832 u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1859 100),Z5865,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2764,Z6846,Z2764,Z2764⟩,⟨Z3746,(R Z7752 u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,Z5191,Z1167,Z1167⟩,⟨Z2147,(R Z6190 u82 82),Z2147,Z2147⟩,⟨(R u58 Z3087 58),Z7126,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u1 Z421 1),Z4468,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u26 Z1395 26),(R Z5493 u106 106),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2349,(R Z6506 u104 104),Z2349,Z2349⟩,⟨(R u127 Z3291 127),(R Z7253 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4692,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5746,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2547 49),(R Z6748 u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3616,(R Z7598 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z794 79),(R (R Z4876 u72 72) u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1923,Z5982,Z1923,Z1923⟩,⟨(R u102 (R u86 Z2795 86) 102),Z6895,(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,⟨Z3813,(R Z7825 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4180,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u24 Z1201 24),Z5255,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2209,(R Z6216 u82 82),Z2209,Z2209⟩,⟨(R u127 Z3163 127),Z7163,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u26 Z476 26),Z4512,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨Z1438,Z5607,Z1438,Z1438⟩,⟨(R u102 Z2389 102),Z6562,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3351,(R Z7285 u82 82),Z3351,Z3351⟩⟩,⟨⟨Z704,Z4726,Z704,Z704⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5827,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2635 113),Z6775,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3661,Z7655,Z3661,Z3661⟩⟩,⟨⟨Z950,(R Z4899 u72 72),Z950,Z950⟩,⟨(R (R u102 Z1976 102) u104 104),Z6022,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u127 Z2852 127),Z6988,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3878,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z964,Z5058,Z964,Z964⟩,⟨Z1989,Z6050,Z1989,Z1989⟩,⟨(R Z2880 u52 52),(R Z7009 u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u1 Z199 1),Z4202,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u26 Z1238 26),Z5263,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2217,(R Z6228 u82 82),Z2217,Z2217⟩,⟨Z3177,(R Z7178 u82 82),Z3177,Z3177⟩⟩,⟨⟨Z512,Z4532,Z512,Z512⟩,⟨Z1464,(R Z5636 u106 106),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6583,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3372,Z7332,Z3372,Z3372⟩⟩,⟨⟨Z712,(R Z4757 u72 72),Z712,Z712⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5833,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u100 Z2683 100) 116),(R Z6786 u104 104),(R u116 (R u100 Z2683 100) 116),(R u116 (R u100 Z2683 100) 116)⟩,⟨Z3670,(R Z7671 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3990 u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u116 Z1006 116),Z5134,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2050,Z6121,Z2050,Z2050⟩,⟨(R u58 (R u26 Z2972 26) 58),Z7057,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4318,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z5302,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨(R u100 Z2276 100),Z6410,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u63 Z3237 63),(R Z7216 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z599 76),Z4634,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1499,Z5662,Z1499,Z1499⟩,⟨(R Z2502 u104 104),Z6655,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3491,Z7390,Z3491,Z3491⟩⟩,⟨⟨(R u15 Z735 15),(R Z4783 u72 72),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1798 100),(R Z5851 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u49 Z2719 49),Z6829,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3722,Z7718,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4030 u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1111 86),(R Z5176 u106 106),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R Z2134 u106 106),Z6156,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3037 63),Z7108,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4428,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,Z5453,Z1366,Z1366⟩,⟨Z2327,Z6460,Z2327,Z2327⟩,⟨(R u127 Z3263 127),(R Z7239 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u76 Z617 76),(R Z4664 u106 106),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u86 Z1535 86),(R Z5732 u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2531 113),Z6726,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3578,Z7573,Z3578,Z3578⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4842 u72 72) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1886,Z5872,Z1886,Z1886⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6864 u104 104),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3760,Z7761,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,⟨(R Z1179 u88 88),Z5214,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u58 Z2152 58),(R Z6200 u82 82),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R Z3120 u122 122),Z7133,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4488 u106 106),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u26 Z1405 26),Z5503,(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2358,Z6534,Z2358,Z2358⟩,⟨(R u127 Z3297 127),(R (R Z7265 u82 82) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z671,Z4704,Z671,Z671⟩,⟨Z1629,Z5751,Z1629,Z1629⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6755 u82 82),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3633,Z7633,Z3633,Z3633⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z4884 u72 72) u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1959 102),Z5992,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u63 Z2814 63),(R Z6912 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z969,Z5068,Z969,Z969⟩,⟨Z2002,Z6063,Z2002,Z2002⟩,⟨Z2912,Z7022,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z221 65),Z4212,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1280,Z5267,Z1280,Z1280⟩,⟨Z2238,Z6252,Z2238,Z2238⟩,⟨(R u58 Z3196 58),(R Z7184 u82 82),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4540,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1470,Z5643,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6603 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3380,(R Z7346 u104 104),Z3380,Z3380⟩⟩,⟨⟨Z716,(R Z4765 u72 72),Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5838 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u116 (R u100 Z2689 100) 116),Z6808,(R u116 (R u100 Z2689 100) 116),(R u116 (R u100 Z2689 100) 116)⟩,⟨Z3689,Z7680,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4002 u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1045 u22 22),(R Z5141 u106 106),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6131,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u58 (R u26 Z2980 26) 58),Z7063,(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R u102 Z282 102),Z4328,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u26 Z1302 26),Z5308,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6418,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨(R u127 Z3250 127),(R Z7222 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4644,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1504,(R Z5692 u106 106),Z1504,Z1504⟩,⟨(R u49 Z2509 49),Z6667,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3498,Z7429,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4806 u72 72) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R u113 Z2733 113),Z6834,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3730,(R Z7734 u104 104),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4038 u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u86 (R Z1124 u82 82) 86) u88 88),Z5183,(R (R u86 (R Z1124 u82 82) 86) u88 88),(R (R u86 (R Z1124 u82 82) 86) u88 88)⟩,⟨(R u58 Z2139 58),(R Z6172 u82 82),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u127 Z3051 127),Z7113,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4444 u106 106),(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1382,Z5461,Z1382,Z1382⟩,⟨Z2339,Z6472,Z2339,Z2339⟩,⟨(R u63 Z3267 63),(R Z7244 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4676,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u86 Z1546 86),(R Z5736 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u113 Z2535 113),Z6736,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3591,(R Z7581 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4852 u72 72) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1896 u38 38),Z5959,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u86 Z2783 86),Z6870,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3764,(R Z7780 u104 104),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4164 u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 Z1188 24),Z5220,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u58 Z2156 58),(R (R Z6206 u82 82) u104 104),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u63 Z3136 63),Z7146,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4496,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1419 u12 12),Z5507,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2367,(R Z6543 u104 104),Z2367,Z2367⟩,⟨Z3316,(R (R Z7273 u82 82) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z693,Z4712,Z693,Z693⟩,⟨(R Z1654 u88 88),(R Z5819 u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R Z6760 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3641,Z7641,Z3641,Z3641⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z4888 u72 72) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1969 102),Z6007,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2837 127),Z6961,(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3930,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z975 24),Z5072,(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R Z2024 u104 104),Z6088,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7041 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4232,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1286 u90 90),(R Z5292 u106 106),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2243,Z6276,Z2243,Z2243⟩,⟨Z3219,(R Z7191 u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z550 79),Z4548,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,Z5649,Z1480,Z1480⟩,⟨Z2454,Z6616,Z2454,Z2454⟩,⟨Z3456,Z7357,Z3456,Z3456⟩⟩,⟨⟨Z720,(R Z4772 u72 72),Z720,Z720⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5843 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u116 (R u100 Z2693 100) 116),Z6819,(R u116 (R u100 Z2693 100) 116),(R u116 (R u100 Z2693 100) 116)⟩,⟨Z3696,Z7693,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4007 u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1052 86),Z5147,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2107,(R Z6143 u104 104),Z2107,Z2107⟩,⟨(R u58 Z2986 58),Z7095,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4356,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z5312,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨(R u127 Z3254 127),(R Z7228 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4650 u106 106),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R u26 Z1512 26),Z5704,(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2520 49),Z6696,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3519,Z7445,Z3519,Z3519⟩⟩,⟨⟨(R u79 Z747 79),(R Z4811 u72 72),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z5860,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u113 Z2745 113),Z6842,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3741,(R Z7748 u104 104),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4046 u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1129,Z5188,Z1129,Z1129⟩,⟨(R u58 Z2144 58),(R Z6184 u82 82),(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u127 Z3062 127),(R Z7121 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4460,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1392,(R Z5490 u106 106),Z1392,Z1392⟩,⟨Z2345,Z6495,Z2345,Z2345⟩,⟨(R u63 Z3271 63),(R (R Z7250 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4684,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5741,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2540 113),Z6742,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3613,Z7592,Z3613,Z3613⟩⟩,⟨⟨(R u79 Z788 79),(R Z4856 u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1905 102),(R Z5964 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u86 Z2792 86),Z6890,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3774,Z7810,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4172,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u24 Z1192 24),(R Z5240 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2197,(R Z6212 u82 82),Z2197,Z2197⟩,⟨(R u127 Z3153 127),(R Z7156 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z459,Z4504,Z459,Z459⟩,⟨Z1429,Z5604,Z1429,Z1429⟩,⟨(R u102 Z2382 102),Z6552,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3324,(R Z7279 u82 82),Z3324,Z3324⟩⟩,⟨⟨Z697,Z4720,Z697,Z697⟩,⟨Z1659,Z5824,Z1659,Z1659⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6769,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3647,Z7648,Z3647,Z3647⟩⟩,⟨⟨Z940,(R Z4894 u72 72),Z940,Z940⟩,⟨(R (R u102 Z1973 102) u104 104),Z6012,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R u127 Z2847 127),Z6977,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3955,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z982 24),Z5100,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2029,Z6106,Z2029,Z2029⟩,⟨(R u113 Z2958 113),(R (R Z7046 u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4240,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u26 Z1293 26),(R Z5297 u106 106),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6311,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3227,(R Z7197 u82 82),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z557 79),(R Z4624 u106 106),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z5656 u106 106),Z1494,Z1494⟩,⟨Z2477,(R Z6635 u104 104),Z2477,Z2477⟩,⟨Z3465,(R Z7377 u104 104),Z3465,Z3465⟩⟩,⟨⟨(R u15 Z726 15),(R Z4778 u72 72),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1788 u36 36),(R Z5847 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2705 49),Z6823,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3710,Z7708,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4022 u72 72) u106 106),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1063,(R Z5172 u106 106),Z1063,Z1063⟩,⟨Z2128,Z6148,Z2128,Z2128⟩,⟨(R u63 Z3024 63),(R Z7100 u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1355,(R Z5447 u106 106),Z1355,Z1355⟩,⟨Z2318,Z6436,Z2318,Z2318⟩,⟨(R u127 Z3258 127),(R Z7233 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u76 Z613 76),(R Z4658 u106 106),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u86 Z1528 86),Z5728,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),Z6719,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3550,(R Z7472 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z752 79),(R Z4834 u72 72),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5867,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2774 u38 38),(R Z6849 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3747,Z7754,Z3747,Z3747⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4130,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1168,Z5192,Z1168,Z1168⟩,⟨(R u58 Z2148 58),(R Z6192 u82 82),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R Z3096 u52 52),Z7128,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u1 Z424 1),Z4470,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u26 Z1396 26),Z5495,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2351,(R Z6507 u104 104),Z2351,Z2351⟩,⟨(R u127 Z3292 127),(R Z7255 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4694,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5747,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2548 49),(R Z6751 u82 82),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3618,Z7601,Z3618,Z3618⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4877 u72 72),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1955 102),Z5984,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u102 Z2796 102),(R Z6904 u82 82),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3814,(R Z7828 u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4184,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R u24 Z1202 24),Z5256,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2210,(R Z6218 u82 82),Z2210,Z2210⟩,⟨(R u127 Z3164 127),Z7165,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u26 Z478 26),Z4522,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨(R u76 Z1439 76),(R Z5632 u106 106),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2390,Z6563,Z2390,Z2390⟩,⟨Z3352,(R Z7288 u82 82),Z3352,Z3352⟩⟩,⟨⟨Z706,Z4728,Z706,Z706⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5828,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2636 113),Z6777,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3663,Z7658,Z3663,Z3663⟩⟩,⟨⟨Z951,(R Z4900 u72 72),Z951,Z951⟩,⟨Z1977,Z6023,Z1977,Z1977⟩,⟨Z2855,(R Z6994 u104 104),Z2855,Z2855⟩,Z3868⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28703 ok28703)
