import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s37761 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3350935) (lf 7674692286165279014920) (lf 57349)) (node (lf 6509830173) (lf 5637734435) (lf 972870985248866346) (lf 6509830173)) (node (lf 1035945575395639430) (lf 1080958476085788716) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925283) (lf 828739303625916428) (lf 1925283) (lf 1925283))) (node (node (lf 1188989885118226436) (lf 3228003) (lf 828739304498331660) (lf 1188989885118226436)) (node (lf 7315365933) (lf 963856087935844368) (lf 972880880853516348) (lf 7315365933)) (node (lf 8191291231262545068174) (lf 9150666020136072118318) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 111063492804644) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013707411) (lf 131952334995472) (lf 846758101054357524) (lf 12013707411)) (node (lf 466965) (lf 1008919572671741968) (lf 466965) (lf 466965)) (node (lf 65426781003799) (lf 123151745450048) (lf 65426781003799) (lf 65426781003799)) (node (lf 16980599027) (lf 101162318291000) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 1008901984982138926) (lf 936852081955274788) (lf 12550627475)) (node (lf 68723570860061) (lf 85767544700956) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332555767837) (lf 1135024762163740756) (lf 53332555767837) (lf 53332555767837)) (node (lf 3187075) (lf 122609640243282) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597575) (lf 3375433) (lf 7674755336560062316552) (lf 1597575)) (node (lf 10846928735012479320070) (lf 1008919577168183374) (lf 882803390747803698) (lf 10846928735012479320070)) (node (lf 50033081278475) (lf 9298276000423524368428) (lf 50033081278475) (lf 50033081278475)) (node (lf 2023655) (lf 105013292859412) (lf 2023655) (lf 2023655))) (node (node (lf 11476885643) (lf 3375481) (lf 7969939272735994298380) (lf 11476885643)) (node (lf 131403384971431) (lf 1080958476085461008) (lf 972885278900027460) (lf 131403384971431)) (node (lf 12396644407632502259728) (lf 1080963973643829302) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577880243) (lf 7248535588) (lf 16577880243) (lf 16577880243))) (node (node (lf 10537312389) (lf 927831143905607708) (lf 8117477200926966628372) (lf 10537312389)) (node (lf 135802102669491) (lf 1080983764853276688) (lf 135802102669491) (lf 135802102669491)) (node (lf 1777753) (lf 1135043453861691456) (lf 1777753) (lf 1777753)) (node (lf 139105067049149) (lf 891820484734795844) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 85837127663781805736230924) (lf 100066497560630) (lf 108858899480612) (lf 85837127663781805736230924)) (node (lf 138551150198956) (lf 6862972516317008347180) (lf 138551150198956) (lf 138551150198956)) (node (lf 1135030266232520860) (lf 9298167937122211463254) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3326221) (lf 8117197971152999383048) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630683653) (lf 3293521) (lf 7231790286609372577804) (lf 4630683653)) (node (lf 90068884532267570048622626) (lf 136352529055828) (lf 8117450199120411656248) (lf 90068884532267570048622626)) (node (lf 14027415693) (lf 95663149285422) (lf 14027415693) (lf 14027415693)) (node (lf 1925227) (lf 909832138022010900) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 3473791) (lf 7231871355800711905300) (lf 10537246853)) (node (lf 7583670289) (lf 100061195714576) (lf 7969939306820854759498) (lf 7583670289)) (node (lf 102158438020456222074355730) (lf 9298167919530025418806) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2023543) (lf 882798991828877354) (lf 2023543) (lf 2023543))) (node (node (lf 14429905047) (lf 878304193461829676) (lf 936839987327189028) (lf 14429905047)) (node (lf 1531963) (lf 8855211860285916020764) (lf 1531963) (lf 1531963)) (node (lf 16711950553) (lf 1117010363385823304) (lf 16711950553) (lf 16711950553)) (node (lf 2105583) (lf 107759388057668) (lf 2105583) (lf 2105583))) (node (node (lf 8117288054694580748428) (lf 107214866546746) (lf 6789203551122010554406) (lf 8117288054694580748428)) (node (lf 1597507) (lf 9150404810258172526636) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095471648) (lf 630578720997998600) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3178789) (lf 828737101985251336) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208302727) (lf 3440987) (lf 6789149493632830849036) (lf 11208302727)) (node (lf 8633913991695749628042) (lf 1080987068958376032) (lf 7453367414664683094076) (lf 8633913991695749628042)) (node (lf 61028197556295) (lf 9298086850338686091310) (lf 61028197556295) (lf 61028197556295)) (node (lf 13429734148749317144620) (lf 105014500835364) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44531361882121) (lf 102265520603152) (lf 6936804515414115024916) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 119852807749648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5704933445) (lf 8043744288718243676218) (lf 5704933445) (lf 5704933445)) (node (lf 2039929) (lf 1004417078058942514) (lf 2039929) (lf 2039929))) (node (node (lf 14564139145) (lf 1116999921515298860) (lf 945853783786012708) (lf 14564139145)) (node (lf 138001260109995) (lf 7896026204447548293148) (lf 138001260109995) (lf 138001260109995)) (node (lf 120410684874907) (lf 8043744299713359953998) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658067553) (lf 990902975072010314) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319055) (lf 13086916672) (lf 7305739408983605051434) (lf 1319055)) (node (lf 125357547602052) (lf 927836086473392172) (lf 125357547602052) (lf 125357547602052)) (node (lf 942181) (lf 909801897895477256) (lf 942181) (lf 942181)) (node (lf 3211569) (lf 7231925392399170682888) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 90119) (lf 3506497) (lf 846751503984590856) (lf 90119)) (node (lf 1319069) (lf 119857706909768) (lf 7674674294856513683506) (lf 1319069)) (node (lf 40136939708425) (lf 8265105209906579554348) (lf 40136939708425) (lf 40136939708425)) (node (lf 1876069) (lf 882782499154460684) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3195245) (lf 846753703007846412) (lf 1006739467)) (node (lf 59926403915789) (lf 1116978477548142608) (lf 7748524331441874059332) (lf 59926403915789)) (node (lf 1712209) (lf 8855274924974350483510) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 114355585286180) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 138549404860432) (lf 7969876226739257507860) (lf 12013756563)) (node (lf 303125) (lf 117653516222480) (lf 303125) (lf 303125)) (node (lf 103367511432038939215052822) (lf 1008923970718318656) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16846315739) (lf 1004410481660166204) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698373275) (lf 1080971124630487086) (lf 103361341259812) (lf 14698373275)) (node (lf 35738221912093) (lf 963856087936303132) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839366271999406669852) (lf 1080987063388209236) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3318163) (lf 120953527591004) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3260747) (lf 7969930263337716285448) (lf 1335443)) (node (lf 11745419399) (lf 1117005970372755534) (lf 8117540267814424346674) (lf 11745419399)) (node (lf 12175328519691862294538) (lf 8264961095818015064110) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911015) (lf 1004393986301149204) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155085) (lf 3539321) (lf 990868891083964428) (lf 1155085)) (node (lf 1071961176664260774) (lf 837765192095219728) (lf 7748569368537659473990) (lf 1071961176664260774)) (node (lf 15101206735) (lf 963870381587464246) (lf 15101206735) (lf 15101206735)) (node (lf 1126035163082014898) (lf 1004403883113906214) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 5838659603) (lf 963859940924637212) (lf 8117504222524730900500) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 1117015860944044048) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348809) (lf 1080977167783411784) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153060609606779068) (lf 936856487451033668) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 103914386186381) (lf 981891933365026870) (lf 111057922768932) (lf 103914386186381)) (node (lf 138551150084252) (lf 8043564137036567134252) (lf 138551150084252) (lf 138551150084252)) (node (lf 778327) (lf 9150666044325327929434) (lf 778327) (lf 778327)) (node (lf 3178773) (lf 6789068426640514777096) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3277139) (lf 666609717912698892) (lf 13221568645)) (node (lf 96218878664843) (lf 1080981569252753494) (lf 7969885253729721565240) (lf 96218878664843)) (node (lf 14832771269) (lf 1080959575597252654) (lf 14832771269) (lf 14832771269)) (node (lf 7315742763) (lf 1004417076045676564) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171471) (lf 13086752803) (lf 6936741465019331723284) (lf 1171471)) (node (lf 1369155863667114000) (lf 1116992771199516688) (lf 972891875969794128) (lf 1369155863667114000)) (node (lf 1089990970954113218) (lf 102260219052090) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147447) (lf 1004423674591936554) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376969) (lf 107213927022636) (lf 882798990016725028) (lf 12416376969)) (node (lf 67623924883483) (lf 6862972507520915324956) (lf 67623924883483) (lf 67623924883483)) (node (lf 67626206978123) (lf 1135026961187029064) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056431) (lf 945864779774967878) (lf 2056431) (lf 2056431))) (node (node (lf 8117414157133615890572) (lf 963872585778118714) (lf 7674692302657953431590) (lf 8117414157133615890572)) (node (lf 680003) (lf 837764094328520748) (lf 680003) (lf 680003)) (node (lf 123709890961569) (lf 74773166325768) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326245) (lf 909801896485879816) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208417415) (lf 3244381) (lf 7969759128750899150860) (lf 11208417415)) (node (lf 3020251149) (lf 1117024659922944112) (lf 8117450201319434911804) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 1080959575597416494) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 105015306240036) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 10939334672) (lf 7674674278363839266836) (lf 5435957257)) (node (lf 466995) (lf 138546787123216) (lf 466995) (lf 466995)) (node (lf 6241853525) (lf 119852807815232) (lf 6241853525) (lf 6241853525)) (node (lf 16712130745) (lf 990889780932476978) (lf 16712130745) (lf 16712130745))) (node (node (lf 972878684649324680) (lf 878301994572759086) (lf 846777889042399268) (lf 972878684649324680)) (node (lf 9224227824150619963546) (lf 837755297430192156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8191345281055680184474) (lf 9298122896727891165262) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8658034753) (lf 945870277333106768) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269903) (lf 119859854393408) (lf 846770195682263082) (lf 1269903)) (node (lf 43435608825863) (lf 1080958476085690412) (lf 43435608825863) (lf 43435608825863)) (node (lf 106994141370981130044981282) (lf 990866691188293640) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424565) (lf 6936804508817045258248) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 7748515291257270468616) (lf 1106053)) (node (lf 319523) (lf 131952334995528) (lf 7231970451485188653106) (lf 319523)) (node (lf 48933703852101) (lf 8855419034664868462636) (lf 48933703852101) (lf 48933703852101)) (node (lf 827461) (lf 936825694683004940) (lf 827461) (lf 827461))) (node (node (lf 2885804043) (lf 3342701) (lf 8117450174931155845132) (lf 2885804043)) (node (lf 12617883818) (lf 837764092583575568) (lf 7969903274725300846660) (lf 12617883818)) (node (lf 62128917192783) (lf 100061195796534) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194321) (lf 122609640030244) (lf 16175194321) (lf 16175194321))) (node (node (lf 1220629) (lf 819744752848519196) (lf 7674737328758622568468) (lf 1220629)) (node (lf 30239992635415) (lf 136347495596048) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 1008926169741606976) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846119099) (lf 1004418178241675324) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237020685) (lf 1135014320159031342) (lf 945863679390810148) (lf 51129237020685)) (node (lf 8389107757) (lf 1134992876326518812) (lf 8389107757) (lf 8389107757)) (node (lf 123709890977949) (lf 1135039055815114836) (lf 123709890977949) (lf 123709890977949)) (node (lf 3211529) (lf 6567671468958578475016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 872488965) (lf 3408207) (lf 8117513223126915891208) (lf 872488965)) (node (lf 8486322024707295297670) (lf 117660831105108) (lf 7674692312553558081592) (lf 8486322024707295297670)) (node (lf 13893197963) (lf 837765192497971246) (lf 13893197963) (lf 13893197963)) (node (lf 16712081639) (lf 1004403881905946644) (lf 16712081639) (lf 16712081639))) (node (node (lf 9887652990688889487364) (lf 3391869) (lf 882786895388770324) (lf 9887652990688889487364)) (node (lf 4362461229) (lf 95663149137936) (lf 7969939304621831503942) (lf 4362461229)) (node (lf 131956429430990) (lf 1116992771199762486) (lf 131956429430990) (lf 131956429430990)) (node (lf 8389599317) (lf 1004418176765280294) (lf 8389599317) (lf 8389599317))) (node (node (lf 1237139) (lf 1008913529384468508) (lf 8117540251321749930004) (lf 1237139)) (node (lf 4362543159) (lf 1135043453861691408) (lf 4362543159) (lf 4362543159)) (node (lf 66526963769429) (lf 119852807913544) (lf 66526963769429) (lf 66526963769429)) (node (lf 1056891) (lf 1004418178778546244) (lf 1056891) (lf 1056891))) (node (node (lf 121506840682645) (lf 1116992774085738550) (lf 972892974139195428) (lf 121506840682645)) (node (lf 516143) (lf 9297942734051098345516) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 9298276029010826690656) (lf 1827031) (lf 1827031)) (node (lf 3440925) (lf 7453151213295266594824) (lf 3440925) (lf 3440925)))) (node (node (node (lf 882786900221427845) (lf 3424599) (lf 846753699786424332) (lf 882786900221427845)) (node (lf 102816082649227) (lf 1135024766928781398) (lf 7748569360841078079544) (lf 102816082649227)) (node (lf 120960239354052) (lf 95663149350958) (lf 120960239354052) (lf 120960239354052)) (node (lf 16846250187) (lf 972882532805312532) (lf 16846250187) (lf 16846250187))) (node (node (lf 11745222795) (lf 89620666875920) (lf 7231925398996240449556) (lf 11745222795)) (node (lf 102816619585683) (lf 102260219002896) (lf 990910672525819992) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 1080966172667019322) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130775) (lf 860290894866645042) (lf 16712130775) (lf 16712130775))) (node (node (lf 12416458901) (lf 963864889196724268) (lf 972870983906312228) (lf 12416458901)) (node (lf 94905178124558541550600218) (lf 783712102706954268) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 67626072629275) (lf 1117024657037197384) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023647) (lf 990900782491205702) (lf 2023647) (lf 2023647))) (node (node (lf 221207) (lf 1080971125435793466) (lf 7969876236634862157862) (lf 221207)) (node (lf 1728707) (lf 927836086473326636) (lf 1728707) (lf 1728707)) (node (lf 141302345441441) (lf 860288693024784392) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326247) (lf 74774038741000) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122313) (lf 3375457) (lf 7969795157547918180364) (lf 1122313)) (node (lf 59926403964965) (lf 774704900767711248) (lf 8117459208518689669180) (lf 59926403964965)) (node (lf 114912858300559) (lf 8855401021365870575662) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927759) (lf 105015977410596) (lf 7449927759) (lf 7449927759))) (node (node (lf 1543675923) (lf 10939432976) (lf 828743702544842772) (lf 1543675923)) (node (lf 3422855189) (lf 119852807815184) (lf 3422855189) (lf 3422855189)) (node (lf 6241820741) (lf 138546787188800) (lf 6241820741) (lf 6241820741)) (node (lf 16711884985) (lf 882810542673657912) (lf 16711884985) (lf 16711884985))) (node (node (lf 1946378259) (lf 107214061174830) (lf 936849882931986468) (lf 1946378259)) (node (lf 35738222026797) (lf 927827290380304412) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810525) (lf 8855446074954330406990) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 990906273606893648) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564823) (lf 131954482479168) (lf 8117450191423830261802) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 8043708252224643252268) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1876163) (lf 122604674187272) (lf 1876163) (lf 1876163)) (node (lf 3424567) (lf 7674674271766769500168) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 7674737322161552801800) (lf 1597573)) (node (lf 1466531) (lf 113260637093966) (lf 7674728338052042227762) (lf 1466531)) (node (lf 12101460473106039095364) (lf 9150593961442522431532) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1892455) (lf 1004421473555382284) (lf 1892455) (lf 1892455))) (node (node (lf 11476770955) (lf 3506545) (lf 7674755338759085572108) (lf 11476770955)) (node (lf 1433647) (lf 94563637493776) (lf 7969939303522319876164) (lf 1433647)) (node (lf 53331750363153) (lf 1080963973643763766) (lf 53331750363153) (lf 53331750363153)) (node (lf 942163) (lf 120959097602084) (lf 942163) (lf 942163))) (node (node (lf 46731190509573) (lf 89620667170844) (lf 891794097328144404) (lf 46731190509573)) (node (lf 93696104730989123407855638) (lf 1080981565829988368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191327264458147414166) (lf 1117015860944044096) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389500989) (lf 105015977803836) (lf 8389500989) (lf 8389500989))) (node (node (lf 85837127537679366701088780) (lf 100066497462326) (lf 909835981346619428) (lf 85837127537679366701088780)) (node (lf 139100906021037) (lf 9298167905236374257692) (lf 139100906021037) (lf 139100906021037)) (node (lf 16980386013) (lf 9150566962934502342742) (lf 16980386013) (lf 16980386013)) (node (lf 3178765) (lf 7305541231908302716936) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3539279) (lf 666609713080860684) (lf 1409392645)) (node (lf 1515657) (lf 123158389325908) (lf 7305793459875714990136) (lf 1515657)) (node (lf 129207314800843) (lf 8855274920576303972398) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974501) (lf 882786897200971796) (lf 1974501) (lf 1974501))) (node (node (lf 95118293049483) (lf 3359103) (lf 972858889278357524) (lf 95118293049483)) (node (lf 7583834159) (lf 1116988373152940048) (lf 972886378411655238) (lf 7583834159)) (node (lf 102158438020456222141603906) (lf 9298122883533751631926) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 991317) (lf 860288695306485802) (lf 991317) (lf 991317))) (node (node (lf 12282159251) (lf 1135014318951071772) (lf 828753594659684388) (lf 12282159251)) (node (lf 1515703) (lf 774704902646890524) (lf 1515703) (lf 1515703)) (node (lf 12691900403601495457864) (lf 138546787287112) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1007727) (lf 990899682979577924) (lf 1007727) (lf 1007727))) (node (node (lf 121506572181645) (lf 102258876825635) (lf 118754504278052) (lf 121506572181645)) (node (lf 4362575929) (lf 819749695819005996) (lf 4362575929) (lf 4362575929)) (node (lf 53332555735073) (lf 115461539487826) (lf 53332555735073) (lf 53332555735073)) (node (lf 3408159) (lf 8117233999950018412552) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764917767) (lf 3211609) (lf 945832893064970252) (lf 4764917767)) (node (lf 6862972516324592599178) (lf 1080983770423492698) (lf 8117513249515194957880) (lf 6862972516324592599178)) (node (lf 120960239304844) (lf 1135002771931070510) (lf 120960239304844) (lf 120960239304844)) (node (lf 68727060930667) (lf 1004423673115541524) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892968591) (lf 95668450738192) (lf 7748434233061047418900) (lf 13892968591)) (node (lf 837769598262853778) (lf 4832362512) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48933972369429) (lf 981886979388637242) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781975) (lf 1004411580500721714) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139157) (lf 1008913530458210348) (lf 846774590507466788) (lf 14564139157)) (node (lf 103916399583387) (lf 9297942725255005323292) (lf 103916399583387) (lf 103916399583387)) (node (lf 138003542139091) (lf 1008919572671791182) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 936859779543466058) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 778263) (lf 13086818368) (lf 8117540261217354580006) (lf 778263)) (node (lf 11953940559313576148996) (lf 1008900880973955116) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9445746397716005126304) (lf 882780300131205128) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326251) (lf 7674611221371986198536) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205138888510980100) (lf 3490145) (lf 7305739392490930634764) (lf 9740205138888510980100)) (node (lf 4094009381) (lf 85766202163216) (lf 7969930291925018607676) (lf 4094009381)) (node (lf 131405532717255) (lf 9298140893534214635566) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 122608700391460) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570256915) (lf 119857706909712) (lf 7674692292762348781588) (lf 5570256915)) (node (lf 4094107669) (lf 138546787188752) (lf 4094107669) (lf 4094107669)) (node (lf 102762089264516544363790356) (lf 1117005965339246656) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389615675) (lf 1004413779926663224) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537361555) (lf 963865988708352046) (lf 101162317971492) (lf 10537361555)) (node (lf 4094124061) (lf 1008892084880932892) (lf 4094124061) (lf 4094124061)) (node (lf 68725718605909) (lf 981902372551442516) (lf 68725718605909) (lf 68725718605909)) (node (lf 17249018081) (lf 1004421478253002834) (lf 17249018081) (lf 17249018081))) (node (node (lf 8191210140627507527822) (lf 136352529055808) (lf 7969930282029413957674) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 9298086849239174463532) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892547) (lf 76972189581324) (lf 1892547) (lf 1892547)) (node (lf 3391803) (lf 828737105475076104) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 90117) (lf 3375425) (lf 7748479262460251439112) (lf 90117)) (node (lf 4362346513) (lf 10939433032) (lf 6936804531906789441586) (lf 4362346513)) (node (lf 8486466157489704943750) (lf 1116987273641623596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990851) (lf 1004403881369075724) (lf 1990851) (lf 1990851))) (node (node (lf 1122439) (lf 3309923) (lf 7674692288364302270476) (lf 1122439)) (node (lf 7315234829) (lf 981870486713761808) (lf 990895279363031100) (lf 7315234829)) (node (lf 8781650092566125297806) (lf 9298239972726016966702) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 111057050353700) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161191059) (lf 131954482479120) (lf 7305793440084505690132) (lf 14161191059)) (node (lf 4093943829) (lf 1080977167783411728) (lf 4093943829) (lf 4093943829)) (node (lf 65426780905495) (lf 131948912214080) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980599019) (lf 122607895412792) (lf 16980599019) (lf 16980599019))) (node (node (lf 14698111123) (lf 1008901980485607470) (lf 945859281344233508) (lf 14698111123)) (node (lf 4362575917) (lf 1008892084880998428) (lf 4362575917) (lf 4362575917)) (node (lf 68725987057693) (lf 1008926169741606996) (lf 68725987057693) (lf 68725987057693)) (node (lf 3227907) (lf 990910671653404760) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204363) (lf 3424585) (lf 8117477194329896861704) (lf 1204363)) (node (lf 10847144907794593103878) (lf 1008919579315667022) (lf 7969885250431186681906) (lf 10847144907794593103878)) (node (lf 12175328519692063694914) (lf 6863008546213539004462) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1892551) (lf 81370236092436) (lf 1892551) (lf 1892551))) (node (node (lf 13624369291) (lf 3424633) (lf 8117513225325939146764) (lf 13624369291)) (node (lf 131403384971407) (lf 1116987273641295888) (lf 990899677409542212) (lf 131403384971407)) (node (lf 12396716465226540187664) (lf 1116992771199664182) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16846315731) (lf 14966161444) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 927848736091652124) (lf 909808495837659156) (lf 85771907383428)) (node (lf 135801968418983) (lf 1117012562409111568) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332287348821) (lf 113255335444552) (lf 53332287348821) (lf 53332287348821)) (node (lf 141304224522429) (lf 1004411581708681284) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86322065875085) (lf 107214598209590) (lf 936859778536783908) (lf 86322065875085)) (node (lf 138551150198940) (lf 783720897457799212) (lf 138551150198940) (lf 138551150198940)) (node (lf 1826911) (lf 8855446081551400173658) (lf 1826911) (lf 1826911)) (node (lf 3375377) (lf 630578721870413832) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630814725) (lf 3342673) (lf 7674512144379207122956) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 138549404860500) (lf 882806689282687032) (lf 90068884478223274941366282)) (node (lf 14832722117) (lf 963865983540789294) (lf 14832722117) (lf 14832722117)) (node (lf 7449976939) (lf 909808494965243924) (lf 7449976939) (lf 7449976939))) (node (node (lf 11610988677) (lf 3506559) (lf 7453232284685629177876) (lf 11610988677)) (node (lf 7583834129) (lf 963870381587218448) (lf 7969939310119389642832) (lf 7583834129)) (node (lf 133605361377491) (lf 9150666024534118629430) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121147507) (lf 909832139498405930) (lf 8121147507) (lf 8121147507))) (node (node (lf 10134659209) (lf 94568939257900) (lf 91266713174052) (lf 10134659209)) (node (lf 33539064487979) (lf 9150359765465805717532) (lf 33539064487979) (lf 33539064487979)) (node (lf 136354476007638) (lf 1008926169741606984) (lf 136354476007638) (lf 136354476007638)) (node (lf 2105567) (lf 122608700719172) (lf 2105567) (lf 2105567))) (node (node (lf 8117414157133615939732) (lf 927843788759089210) (lf 6936777503711955402790) (lf 8117414157133615939732)) (node (lf 565315) (lf 9297978762848117375020) (lf 565315) (lf 565315)) (node (lf 106390194929471083827036192) (lf 1004379691844468744) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3195173) (lf 846751500763168776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355786375) (lf 3490139) (lf 7453232280287582666764) (lf 13355786375)) (node (lf 1417261) (lf 1117015865977405536) (lf 7674728343549600366652) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 963865983540953134) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314407980) (lf 122606686879780) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 2214731789) (lf 107214866432016) (lf 7231952420594004721684) (lf 2214731789)) (node (lf 4094107699) (lf 123151745286160) (lf 4094107699) (lf 4094107699)) (node (lf 46734814781461) (lf 113254932742208) (lf 46734814781461) (lf 46734814781461)) (node (lf 8120901689) (lf 1004418177570586674) (lf 8120901689) (lf 8120901689))) (node (node (lf 828750302433935496) (lf 1135001675037114412) (lf 972875381952888868) (lf 828750302433935496)) (node (lf 7010609527555859234970) (lf 8855256896282189807644) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003407855771) (lf 8265105228598277226574) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658067521) (lf 1004423676739420234) (lf 8658067521) (lf 8658067521))) (node (node (lf 1564833) (lf 117658683621440) (lf 7969822195638356869162) (lf 1564833)) (node (lf 1630279) (lf 94563637723180) (lf 1630279) (lf 1630279)) (node (lf 876647) (lf 945830694914506760) (lf 876647) (lf 876647)) (node (lf 3244337) (lf 7305712368694143107080) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 7305793433487435923464) (lf 155659)) (node (lf 15100813469) (lf 119859854393416) (lf 7969822200036403380274) (lf 15100813469)) (node (lf 48933703852103) (lf 8855401020266358947884) (lf 48933703852103) (lf 48933703852103)) (node (lf 893029) (lf 1004410478438940684) (lf 893029) (lf 893029))) (node (node (lf 1812045835) (lf 3244397) (lf 7674728317161321299980) (lf 1812045835)) (node (lf 59927477723149) (lf 1134992876326060048) (lf 7969885260326791331908) (lf 59927477723149)) (node (lf 53331750412361) (lf 9150422830154240180278) (lf 53331750412361) (lf 53331750412361)) (node (lf 8657969261) (lf 122609505796132) (lf 8657969261) (lf 8657969261))) (node (node (lf 14161240211) (lf 878296495806578716) (lf 8117450179329202356244) (lf 14161240211)) (node (lf 11363464596172407341076) (lf 119852807913488) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 119311441748167) (lf 1080981565829988416) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846315707) (lf 1004411581171810364) (lf 16846315707) (lf 16846315707))) (node (node (lf 8043618171440365453450) (lf 1116988376039227438) (lf 891820483057057828) (lf 8043618171440365453450)) (node (lf 68723839311917) (lf 981870486714220572) (lf 68723839311917) (lf 68723839311917)) (node (lf 12839492372788973043740) (lf 1117015860944044116) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3326211) (lf 122610311331932) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597587) (lf 3293515) (lf 8117504215927661133832) (lf 1597587)) (node (lf 15503581351) (lf 1135020366734786638) (lf 972875383295377458) (lf 15503581351)) (node (lf 99740291233317385788735498) (lf 8855256906177794457646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 860280997248581652) (lf 16577781959) (lf 16577781959))) (node (node (lf 15944059559947) (lf 3187075) (lf 801722100888141844) (lf 15944059559947)) (node (lf 1071961176664260750) (lf 95661806960656) (lf 7969930297422576746566) (lf 1071961176664260750)) (node (lf 16174948559) (lf 981884780365381686) (lf 16174948559) (lf 16174948559)) (node (lf 8389599347) (lf 1004406082137194534) (lf 8389599347) (lf 8389599347))) (node (node (lf 3691175943) (lf 963877533110681628) (lf 936830093601931284) (lf 3691175943)) (node (lf 9076653869361651826838) (lf 1135030259721961488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1117005965339246664) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153060609606779068) (lf 936856481008582724) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 121508719730843) (lf 1008913531129298998) (lf 972891874627551268) (lf 121508719730843)) (node (lf 532543) (lf 8264925065921484406828) (lf 532543) (lf 532543)) (node (lf 778319) (lf 9298239996915272777818) (lf 778319) (lf 778319)) (node (lf 3293461) (lf 6936642379230459625480) (lf 3293461) (lf 3293461)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 765688905285795852) (lf 10000375941)) (node (lf 129204361732267) (lf 1080981571400237142) (lf 8117459206319666413624) (lf 129204361732267)) (node (lf 14027366541) (lf 1116988373153087534) (lf 14027366541) (lf 14027366541)) (node (lf 7181262891) (lf 945860935041040404) (lf 7181262891) (lf 7181262891))) (node (node (lf 3154255887) (lf 10939293760) (lf 765693307761541140) (lf 3154255887)) (node (lf 1466419) (lf 1135007169977434128) (lf 8117540285406610391122) (lf 1466419)) (node (lf 981902380672499858) (lf 963872580610555962) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986667575) (lf 105014769844266) (lf 7986667575) (lf 7986667575))) (node (node (lf 14563860617) (lf 927836092177694764) (lf 891806189405683748) (lf 14563860617)) (node (lf 94902964506261946789871642) (lf 783712101364776988) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 51133398212635) (lf 1080987063388209224) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056415) (lf 972886377069330495) (lf 2056415) (lf 2056415))) (node (node (lf 270363) (lf 981886984287633466) (lf 7969840207837843128358) (lf 270363)) (node (lf 1614019) (lf 8855274919476792344620) (lf 1614019) (lf 1614019)) (node (lf 141302345474209) (lf 122604673597448) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162407) (lf 936823494652755976) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355901063) (lf 3277149) (lf 765688909715030028) (lf 13355901063)) (node (lf 7315234859) (lf 1117024662070427760) (lf 882808888305942588) (lf 7315234859)) (node (lf 100949364644899552838074382) (lf 1116988373153251374) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584211023) (lf 122607492284452) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 13086818320) (lf 7748461254658811691028) (lf 5436088337)) (node (lf 4094058533) (lf 113254932742160) (lf 4094058533) (lf 4094058533)) (node (lf 5973385285) (lf 123151745351744) (lf 5973385285) (lf 5973385285)) (node (lf 17249018073) (lf 105015306715186) (lf 17249018073) (lf 17249018073))) (node (node (lf 972878685320429704) (lf 837765199141748782) (lf 882806686598234148) (lf 972878685320429704)) (node (lf 9224227823600260169882) (lf 8855274910680699322396) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 8265123242996786741326) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969249) (lf 1004418179583852624) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564827) (lf 123156241842240) (lf 7453367404769078444074) (lf 1564827)) (node (lf 56630687948871) (lf 1116987273641525292) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892581) (lf 1004423672310235144) (lf 1892581) (lf 1892581)) (node (lf 3506485) (lf 7231952413996934955016) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7969876220142187741192) (lf 1138821)) (node (lf 352291) (lf 131954482479176) (lf 7674692309255023198258) (lf 352291)) (node (lf 44535120437257) (lf 9150566939844758159404) (lf 44535120437257) (lf 44535120437257)) (node (lf 827429) (lf 945832893937762316) (lf 827429) (lf 827429))) (node (node (lf 5033517067) (lf 3285391) (lf 882782500026875916) (lf 5033517067)) (node (lf 11611226252) (lf 94562295316496) (lf 8117477227315245695044) (lf 11611226252)) (node (lf 53331750412305) (lf 963870381587300406) (lf 53331750412305) (lf 53331750412305)) (node (lf 17248952529) (lf 118760074313764) (lf 17248952529) (lf 17248952529))) (node (node (lf 1946329107) (lf 878301993364799516) (lf 7748524305053594992660) (lf 1946329107)) (node (lf 65424633258023) (lf 138546787287056) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 1117012562409111616) (lf 119311441649815) (lf 119311441649815)) (node (lf 9298289549712696230074) (lf 1004421476776607804) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 51131384569877) (lf 837769597188259894) (lf 972885277557686308) (lf 51131384569877)) (node (lf 8389107741) (lf 8265123215508996046876) (lf 8389107741) (lf 8389107741)) (node (lf 16980353243) (lf 1135043453861691476) (lf 16980353243) (lf 16980353243)) (node (lf 3227913) (lf 6789032397843495747592) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409359877) (lf 3440975) (lf 8117540244724680163336) (lf 1409359877)) (node (lf 12416508041) (lf 119857706909780) (lf 7969840217733447778360) (lf 12416508041)) (node (lf 15772377291) (lf 837765193840148526) (lf 15772377291) (lf 15772377291)) (node (lf 1974503) (lf 860290892853379092) (lf 1974503) (lf 1974503))) (node (node (lf 9887652997286160605194) (lf 3416479) (lf 891794094777729044) (lf 9887652997286160605194)) (node (lf 3154485265) (lf 963865983540641808) (lf 8117513257211776352326) (lf 3154485265)) (node (lf 1728595) (lf 1135007169977679926) (lf 1728595) (lf 1728595)) (node (lf 1024121) (lf 1004423674323501094) (lf 1024121) (lf 1024121))) (node (node (lf 1237127) (lf 1080971123422527516) (lf 972858890620960788) (lf 1237127)) (node (lf 8120639543) (lf 6420241642551826022428) (lf 8120639543) (lf 8120639543)) (node (lf 66526426865737) (lf 123151745450056) (lf 66526426865737) (lf 66526426865737)) (node (lf 1056887) (lf 972885278027612228) (lf 1056887) (lf 1056887))) (node (node (lf 103914654638221) (lf 1116999922186387510) (lf 990907372917112868) (lf 103914654638221)) (node (lf 1564859) (lf 819749694476828716) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 9298276037806919712880) (lf 1827023) (lf 1827023)) (node (lf 3490077) (lf 7674512142180183867400) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1105927) (lf 3473751) (lf 882782497342259212) (lf 1105927)) (node (lf 129205167055019) (lf 1008926174237950042) (lf 7969930289725995352120) (lf 129205167055019)) (node (lf 114362766885004) (lf 1008901980485648430) (lf 114362766885004) (lf 114362766885004)) (node (lf 16846250155) (lf 972858889748545556) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 107212852920336) (lf 7305712375291212873748) (lf 13892706443)) (node (lf 133603213631667) (lf 1008908577555300368) (lf 133603213631667) (lf 133603213631667)) (node (lf 51133264076883) (lf 1116994970222854202) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130743) (lf 882810542271004722) (lf 16712130743) (lf 16712130743))) (node (node (lf 14563942549) (lf 981879287706239020) (lf 990885382684229668) (lf 14563942549)) (node (lf 103916399648939) (lf 8264925057125391384604) (lf 103916399648939) (lf 103916399648939)) (node (lf 104576584825608357357961242) (lf 1135039055815114824) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2023615) (lf 990900776048754758) (lf 2023615) (lf 2023615))) (node (node (lf 221199) (lf 1116999922454822970) (lf 882796793678037030) (lf 221199)) (node (lf 1613893) (lf 94563637657644) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191888) (lf 1004403881100640264) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3162411) (lf 7969741112153366380552) (lf 3162411) (lf 3162411)))) (node (node (node (lf 40133315338247) (lf 3408225) (lf 801717706734059532) (lf 40133315338247)) (node (lf 33538124898317) (lf 783712100156669968) (lf 891816087560699964) (lf 33538124898317)) (node (lf 131405666967751) (lf 9150548926545760272430) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 122608163455012) (lf 7449731119) (lf 7449731119))) (node (node (lf 3422724115) (lf 13086916624) (lf 7231970434992514236436) (lf 3422724115)) (node (lf 417829) (lf 123151745351696) (lf 417829) (lf 417829)) (node (lf 51132995510293) (lf 113255335444544) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315055288) (lf 882806688410271800) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 3959660571) (lf 107214061240366) (lf 945857082320945188) (lf 3959660571)) (node (lf 35738222026781) (lf 85767544635420) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817045) (lf 9150593980134220103758) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050865) (lf 1004423677142073424) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826967) (lf 136347495432227) (lf 882798992701292586) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 8265069181109560524844) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876131) (lf 860268902083624972) (lf 1876131) (lf 1876131)) (node (lf 3506487) (lf 7748461248061741924360) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 7748524298456525225992) (lf 1138823)) (node (lf 10773348923200854310916) (lf 113262784577614) (lf 7748515314347014651954) (lf 10773348923200854310916)) (node (lf 12101460473106039095304) (lf 9298167914032467279916) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 7986798663) (lf 990868890211549196) (lf 7986798663) (lf 7986798663))) (node (node (lf 13624254603) (lf 3277173) (lf 7969930265536739541004) (lf 13624254603)) (node (lf 3154468903) (lf 963864884028997648) (lf 8117513256112264724548) (lf 3154468903)) (node (lf 62127843385361) (lf 1116992771199598646) (lf 62127843385361) (lf 62127843385361)) (node (lf 942131) (lf 120952655151140) (lf 942131) (lf 942131))) (node (node (lf 5704491029) (lf 107212853215260) (lf 7674755343157132083220) (lf 5704491029)) (node (lf 93696104730989123407757334) (lf 1117010363385823248) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002144061571222) (lf 1135030259721961536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8389369917) (lf 103361341546556) (lf 8389369917) (lf 8389369917))) (node (node (lf 85837127663781805736280084) (lf 107214598111286) (lf 936857579513495588) (lf 85837127663781805736280084)) (node (lf 139100906021021) (lf 9150666010240467468316) (lf 139100906021021) (lf 139100906021021)) (node (lf 15101304989) (lf 9298140915524447191126) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7453115184498247565320) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3178833) (lf 6567707499954620760076) (lf 2483134469)) (node (lf 12349390984) (lf 131948912214051) (lf 7674728341350577111096) (lf 12349390984)) (node (lf 8634058124478159274122) (lf 9150422825756193669166) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2040037) (lf 1004410478975811604) (lf 2040037) (lf 2040037))) (node (node (lf 10537246859) (lf 3383707) (lf 990873288056274964) (lf 10537246859)) (node (lf 7583686673) (lf 1135002771930857488) (lf 990900776921169990) (lf 7583686673)) (node (lf 102157552558725185994768402) (lf 9298140897932261146678) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1024101) (lf 1004403883382341674) (lf 1024101) (lf 1024101))) (node (node (lf 14429642899) (lf 783720904101576748) (lf 846767993437601828) (lf 14429642899)) (node (lf 16711622839) (lf 774704903452196892) (lf 16711622839) (lf 16711622839)) (node (lf 136904298930391) (lf 981902372551442504) (lf 136904298930391) (lf 136904298930391)) (node (lf 115457138689183988937637950) (lf 990899676537126980) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121508719730837) (lf 102265520652346) (lf 120953527566372) (lf 121508719730837)) (node (lf 4362543137) (lf 8043600165833586163756) (lf 4362543137) (lf 4362543137)) (node (lf 106390194929471084095537232) (lf 118760074371160) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3440927) (lf 666607518889443336) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4765048839) (lf 3277145) (lf 972854491231846412) (lf 4765048839)) (node (lf 8633913991695816810658) (lf 1117012567442522202) (lf 8117540271112959230008) (lf 8633913991695816810658)) (node (lf 1695823) (lf 927837186387722286) (lf 1695823) (lf 1695823)) (node (lf 68727060930661) (lf 105013293449236) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 927837190347636870) (lf 107214061027344) (lf 7969795161945964691476) (lf 927837190347636870)) (node (lf 1089973376620322978) (lf 113254932676624) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51132995625029) (lf 1008908577555513402) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577781943) (lf 909832140035276850) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416458889) (lf 1080958479508570156) (lf 882803388063301668) (lf 12416458889)) (node (lf 138001394393259) (lf 819740898383806492) (lf 138001394393259) (lf 138001394393259)) (node (lf 121510733439131) (lf 1080977167783460942) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 945866978798223434) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614215221262) (lf 113260637044800) (lf 972868786225610790) (lf 86441664369572614215221262)) (node (lf 97926681115941660810297348) (lf 1080958476085624876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397715736690848) (lf 1004410478170505224) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3359023) (lf 765686710691774472) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 7674674273965792755724) (lf 9740205138888510980100)) (node (lf 3020201997) (lf 85766739034128) (lf 936852083834486844) (lf 3020201997)) (node (lf 113813078204559) (lf 8855446057362144362542) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 108864469516324) (lf 16175194287) (lf 16175194287))) (node (node (lf 5570453523) (lf 119859854393360) (lf 7748479269057321205780) (lf 5570453523)) (node (lf 499769) (lf 113255335444496) (lf 499769) (lf 499769)) (node (lf 1761367) (lf 1135020364117164096) (lf 1761367) (lf 1761367)) (node (lf 8255332443) (lf 936849883938816056) (lf 8255332443) (lf 8255332443))) (node (node (lf 10537361547) (lf 963877534318641198) (lf 882808885621522468) (lf 10537361547)) (node (lf 8389107771) (lf 1080949679992602652) (lf 8389107771) (lf 8389107771)) (node (lf 51133398294557) (lf 1008923970718318676) (lf 51133398294557) (lf 51133398294557)) (node (lf 17248952545) (lf 990907373118521426) (lf 17248952545) (lf 17248952545))) (node (node (lf 1318945) (lf 138549404860480) (lf 936842188229836842) (lf 1318945)) (node (lf 1035945575865442498) (lf 963864884029325356) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892515) (lf 122604942032908) (lf 1892515) (lf 1892515)) (node (lf 3440955) (lf 7231970428395444469768) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 7969840191345168711688) (lf 286725)) (node (lf 6509830161) (lf 13086916680) (lf 7231952437086679138354) (lf 6509830161)) (node (lf 44535120453701) (lf 1135001672419541036) (lf 44535120453701) (lf 44535120453701)) (node (lf 1990819) (lf 860290892316508172) (lf 1990819) (lf 1990819))) (node (node (lf 1122437) (lf 3342691) (lf 7969840193544191967244) (lf 1122437)) (node (lf 33538124849165) (lf 1008892084880637968) (lf 7453376426261984362564) (lf 33538124849165)) (node (lf 8781650092566125265038) (lf 9298276001523035996206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 122609103093796) (lf 16040714415) (lf 16040714415))) (node (node (lf 12013723795) (lf 136350381572112) (lf 7674728321559367811092) (lf 12013723795)) (node (lf 499749) (lf 1117005965339246608) (lf 499749) (lf 499749)) (node (lf 103367511432038939215151174) (lf 136347495596096) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980599003) (lf 882810542942093372) (lf 16980599003) (lf 16980599003))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 972880879511109668) (lf 12550627467)) (node (lf 4362575901) (lf 1080949679992668188) (lf 4362575901) (lf 4362575901)) (node (lf 68725718556701) (lf 1080983764853276756) (lf 68725718556701) (lf 68725718556701)) (node (lf 3285391) (lf 118754504335448) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335435) (lf 3162443) (lf 909801898767892488) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1080977171206242382) (lf 909824988512075826) (lf 10847144912192639614982)) (node (lf 12175256455500754599946) (lf 819750793988456494) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1892519) (lf 122605478903828) (lf 1892519) (lf 1892519))) (node (node (lf 13624500363) (lf 3449251) (lf 8117540246923703418892) (lf 13624500363)) (node (lf 131403384938639) (lf 1135001672419213328) (lf 7969903275824812474438) (lf 131403384938639)) (node (lf 12396716473473078771728) (lf 8265069186607118663734) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16846315699) (lf 860285396503117862) (lf 16846315699) (lf 16846315699))) (node (node (lf 1237015) (lf 89620667334684) (lf 7748569341049868779540) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1135026961187029008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106603593) (lf 981897974504865864) (lf 48934106603593) (lf 48934106603593)) (node (lf 140754468946140) (lf 909834889686761540) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 103914386186389) (lf 963877534855512118) (lf 972888576092618788) (lf 103914386186389)) (node (lf 1135011022429847708) (lf 783720897994670124) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 794719) (lf 9150593986731289870426) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 666607514057605128) (lf 3457297) (lf 3457297)))) (node (node (node (lf 9463472261) (lf 3162451) (lf 7748299120674179547148) (lf 9463472261)) (node (lf 90068884532266470469812234) (lf 138551552344148) (lf 7674737348549831868472) (lf 90068884532266470469812234)) (node (lf 13624713357) (lf 981880382318706734) (lf 13624713357) (lf 13624713357)) (node (lf 8255283307) (lf 1004413777510744084) (lf 8255283307) (lf 8255283307))) (node (node (lf 11611119757) (lf 3539327) (lf 7674593213570546450452) (lf 11611119757)) (node (lf 1369155863667130412) (lf 1008906378532012048) (lf 8117513262709334491216) (lf 1369155863667130412)) (node (lf 120410953375891) (lf 102259413745722) (lf 120410953375891) (lf 120410953375891)) (node (lf 8121147495) (lf 990896932791222314) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416376981) (lf 107213926957100) (lf 828755793682972708) (lf 12416376981)) (node (lf 32439015923739) (lf 9297933718055750565916) (lf 32439015923739) (lf 32439015923739)) (node (lf 1794139) (lf 1080983764853276744) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 909835982755938374) (lf 2105535) (lf 2105535))) (node (node (lf 8117414157133615939724) (lf 102265520816186) (lf 7674674288259443916838) (lf 8117414157133615939724)) (node (lf 581699) (lf 837764092986343468) (lf 581699) (lf 581699)) (node (lf 123709890961617) (lf 666607518017028104) (lf 123709890961617) (lf 123709890961617)) (node (lf 3227941) (lf 882780298319003656) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11208351879) (lf 3539291) (lf 747674511205515276) (lf 11208351879)) (node (lf 3020251173) (lf 1135030262339436640) (lf 7748515319844572790844) (lf 3020251173)) (node (lf 100948774286038799349235726) (lf 981880382318870574) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13429788191944845590572) (lf 105014769303588) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5435957261) (lf 10939269136) (lf 7305739396888977145876) (lf 5435957261)) (node (lf 3825623077) (lf 131948912050192) (lf 3825623077) (lf 3825623077)) (node (lf 5704933397) (lf 5637734464) (lf 5704933397) (lf 5704933397)) (node (lf 13872528070710259286072) (lf 972882534818578482) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 972865490509791368) (lf 1135014320024813612) (lf 990889780730806308) (lf 972865490509791368)) (node (lf 9224227824150620029098) (lf 9150404801462079504412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 138003407790235) (lf 8855401038958056620110) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034801) (lf 111057922941002) (lf 8658034801) (lf 8658034801))) (node (node (lf 1826977) (lf 117660831105088) (lf 828755797172748330) (lf 1826977)) (node (lf 47834058006599) (lf 981879282807144492) (lf 47834058006599) (lf 47834058006599)) (node (lf 942187) (lf 972852292678778888) (lf 942187) (lf 942187)) (node (lf 3309873) (lf 7969795155348894924808) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 7453367386077380771848) (lf 548875)) (node (lf 1843361) (lf 123156241842248) (lf 8117396152626348228658) (lf 1843361)) (node (lf 44535120453641) (lf 9150548925446248644652) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693637) (lf 891817738975625228) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885787659) (lf 3260781) (lf 7748515293456293724172) (lf 2885787659)) (node (lf 103915460059277) (lf 783720896249823248) (lf 8117459212916736180292) (lf 103915460059277)) (node (lf 62127843434569) (lf 100060390490166) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584194641) (lf 115461539381284) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161436819) (lf 783715955829489692) (lf 882786898073387028) (lf 14161436819)) (node (lf 1499191) (lf 123151745450000) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1117010363385823296) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846250203) (lf 1004413780195098684) (lf 16846250203) (lf 16846250203))) (node (node (lf 1286173) (lf 1116999921649516590) (lf 909834881834975268) (lf 1286173)) (node (lf 68723839311901) (lf 1008892084881096732) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101305051) (lf 1135030259721961556) (lf 15101305051) (lf 15101305051)) (node (lf 3350935) (lf 5460866824533992112136) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3342667) (lf 936823496532164616) (lf 7158066364012550996100)) (node (lf 12282290311) (lf 117653516222499) (lf 7231970454783723536440) (lf 12282290311)) (node (lf 14698537163) (lf 9150404811357684154414) (lf 14698537163) (lf 14698537163)) (node (lf 16577781927) (lf 860285395295158292) (lf 16577781927) (lf 16577781927))) (node (node (lf 15944059559941) (lf 3219847) (lf 828743699055018004) (lf 15944059559941)) (node (lf 1071961176664227982) (lf 95662343831568) (lf 8117504250012521594950) (lf 1071961176664227982)) (node (lf 132506252353743) (lf 1008906378532257846) (lf 132506252353743) (lf 132506252353743)) (node (lf 8389550165) (lf 1004410480183771174) (lf 8389550165) (lf 8389550165))) (node (node (lf 5838659591) (lf 981874339434151964) (lf 7969939277134040809492) (lf 5838659591)) (node (lf 9076653868811560468630) (lf 1117024657037197328) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 1135020364117164104) (lf 66526426882121) (lf 66526426882121)) (node (lf 139104999932092) (lf 945863686705791044) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 88521223348365) (lf 1080963977066709046) (lf 990906273405468708) (lf 88521223348365)) (node (lf 516155) (lf 8855220876281263800364) (lf 516155) (lf 516155)) (node (lf 1843423) (lf 9150666047623862812768) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 7231790284410349322248) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3359063) (lf 801717702841630732) (lf 13221601413)) (node (lf 102815948431499) (lf 1117010368419266646) (lf 891813888537444408) (lf 102815948431499)) (node (lf 14832771213) (lf 1135002771931004974) (lf 14832771213) (lf 14832771213)) (node (lf 16040943819) (lf 945837291984273428) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301739535) (lf 117658683621443) (lf 6789203541226405904404) (lf 5301739535)) (node (lf 3959873587) (lf 102258876825616) (lf 972892975481421906) (lf 3959873587)) (node (lf 1089988771729391762) (lf 981886979388473402) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130803) (lf 93465736896554) (lf 16712130803) (lf 16712130803))) (node (node (lf 14564139159) (lf 94568939421740) (lf 909820588183601188) (lf 14564139159)) (node (lf 94905178124558541550665770) (lf 783712101901647900) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 67626072694859) (lf 1117015860944044104) (lf 67626072694859) (lf 67626072694859)) (node (lf 2056383) (lf 972886377539240006) (lf 2056383) (lf 2056383))) (node (node (lf 270359) (lf 1008913531397734458) (lf 846767996659007526) (lf 270359)) (node (lf 1630403) (lf 9297996777246626889772) (lf 1630403) (lf 1630403)) (node (lf 141302345441489) (lf 1004393985495842824) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 972852292208590856) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13356032135) (lf 3293533) (lf 6789203536828359393292) (lf 13356032135)) (node (lf 33538124898341) (lf 1135039058432458864) (lf 7674737350748855124028) (lf 33538124898341)) (node (lf 114912858300615) (lf 1135002771931168814) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584210991) (lf 105015708942372) (lf 7584210991) (lf 7584210991))) (node (node (lf 82209907356971112272592904) (lf 113260637044752) (lf 7969822183543728963604) (lf 82209907356971112272592904)) (node (lf 4094058517) (lf 5637734416) (lf 4094058517) (lf 4094058517)) (node (lf 48933972254741) (lf 131948912115776) (lf 48933972254741) (lf 48933972254741)) (node (lf 17249018041) (lf 122607492759602) (lf 17249018041) (lf 17249018041))) (node (node (lf 972878685320413320) (lf 878304193596047406) (lf 891813885987192868) (lf 972878685320413320)) (node (lf 1548349) (lf 9297996768450533867548) (lf 1548349) (lf 1548349)) (node (lf 9224371956933029609626) (lf 9150566958536455831630) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657969217) (lf 972891875097378896) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826971) (lf 123158389325888) (lf 7674728333653995716650) (lf 1826971)) (node (lf 56630687883271) (lf 1135001672419442732) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925349) (lf 105012488142856) (lf 1925349) (lf 1925349)) (node (lf 3359031) (lf 7305739390291907379208) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3260741) (lf 8117450172732132589576) (lf 1204357)) (node (lf 1368227) (lf 136352529055816) (lf 7969840214434912895026) (lf 1368227)) (node (lf 48933166948361) (lf 9298140892434703007788) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 1004418175020449804) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3441009) (lf 7969885229540465754124) (lf 9597722763)) (node (lf 103365704237196) (lf 94562832187408) (lf 7969930296323065118788) (lf 103365704237196)) (node (lf 62127843434513) (lf 981884780365217846) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541456) (lf 118753631862820) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 46731190509587) (lf 837759151358033948) (lf 7969885233938512265236) (lf 46731190509587)) (node (lf 93694038668630720082395158) (lf 981902372551442448) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 1135026961187029056) (lf 135804116164807) (lf 135804116164807)) (node (lf 2072701) (lf 990896933999181884) (lf 2072701) (lf 2072701))) (node (node (lf 51131384569869) (lf 100066497396790) (lf 990899676335603748) (lf 51131384569869)) (node (lf 68723570745373) (lf 9298140883638609985564) (lf 68723570745373) (lf 68723570745373)) (node (lf 14832853149) (lf 8265123247394833252438) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 6936606350433440595976) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3457359) (lf 972852293551194120) (lf 2483101701)) (node (lf 1515687) (lf 119859854393428) (lf 8117414170323392626744) (lf 1515687)) (node (lf 14698504331) (lf 7896044228741662457902) (lf 14698504331) (lf 14698504331)) (node (lf 2040039) (lf 1004406080929234964) (lf 2040039) (lf 2040039))) (node (node (lf 9887652997285959254020) (lf 3506557) (lf 936830091722522644) (lf 9887652997285959254020)) (node (lf 7583686701) (lf 1008901980485435408) (lf 945864780647383110) (lf 7583686701)) (node (lf 50033618231379) (lf 8265105215404137693238) (lf 50033618231379) (lf 50033618231379)) (node (lf 8121000021) (lf 122606687453222) (lf 8121000021) (lf 8121000021))) (node (node (lf 1499287) (lf 1116999920441557020) (lf 990873289130475540) (lf 1499287)) (node (lf 66524816023607) (lf 6715389547731715719196) (lf 66524816023607) (lf 66524816023607)) (node (lf 66526963769417) (lf 131948912214088) (lf 66526963769417) (lf 66526963769417)) (node (lf 1056879) (lf 1004421477313478724) (lf 1056879) (lf 1056879))) (node (node (lf 121508719763613) (lf 1135007172595253302) (lf 115455969345572) (lf 121508719763613)) (node (lf 1564855) (lf 819749695013699628) (lf 1564855) (lf 1564855)) (node (lf 1843297) (lf 14965792804) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 7748299118475156291592) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2617319431) (lf 3490135) (lf 891789696731217932) (lf 2617319431)) (node (lf 129204361715851) (lf 1008926176385433690) (lf 936849884811231288) (lf 129204361715851)) (node (lf 120960239353996) (lf 1080959575597318190) (lf 120960239353996) (lf 120960239353996)) (node (lf 15772246187) (lf 1004421474092253204) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745222791) (lf 94568939094032) (lf 7453286327881157722132) (lf 11745222791)) (node (lf 133602945163411) (lf 1080966172666970128) (lf 133602945163411) (lf 133602945163411)) (node (lf 48933972369477) (lf 1135009369000771642) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880279) (lf 882803389875388466) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416360585) (lf 981891932693938220) (lf 93465736462372) (lf 12416360585)) (node (lf 103916399648923) (lf 8855220867485170778140) (lf 103916399648923) (lf 103916399648923)) (node (lf 104576584825608357357895706) (lf 963883575726997582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958111) (lf 1004423676470984774) (lf 1958111) (lf 1958111))) (node (node (lf 778267) (lf 1135009371618508858) (lf 8117477210822571278374) (lf 778267)) (node (lf 11953940565910847266882) (lf 963864884029161516) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8302034753247350751392) (lf 1004406080123928584) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3195179) (lf 747672312182259720) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133315338245) (lf 3440993) (lf 6936804511016068513804) (lf 40133315338245)) (node (lf 59927477723179) (lf 819740897712504848) (lf 7969903270327254335548) (lf 59927477723179)) (node (lf 114912858267791) (lf 9298122879135705120814) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 107764957872164) (lf 16175194347) (lf 16175194347))) (node (node (lf 5570207763) (lf 117658683621392) (lf 7305757411287486660628) (lf 5570207763)) (node (lf 417813) (lf 131948912115728) (lf 417813) (lf 417813)) (node (lf 6241820693) (lf 1008919572671742016) (lf 6241820693) (lf 6241820693)) (node (lf 2056315) (lf 1004410481391730744) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 95668451049518) (lf 972878680487821348) (lf 6107144219)) (node (lf 68723839311931) (lf 963856087936139292) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 9298167932724164952142) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249050849) (lf 114356457824336) (lf 17249050849) (lf 17249050849))) (node (node (lf 1564815) (lf 136350381572160) (lf 7674737340853250474026) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 8855364991469339918380) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925351) (lf 666609717040283660) (lf 1925351) (lf 1925351)) (node (lf 3522871) (lf 7969822176946659196936) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204359) (lf 3293511) (lf 7969885227341442498568) (lf 1204359)) (node (lf 1368103) (lf 963883580894396494) (lf 7969876243231931924530) (lf 1368103)) (node (lf 1663051) (lf 9150666019036560490540) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 1004423672578670604) (lf 6912794663) (lf 6912794663))) (node (node (lf 11476787339) (lf 3342709) (lf 8117504218126684389388) (lf 11476787339)) (node (lf 91277957943849737030778894) (lf 981879282806915088) (lf 945863681135755332) (lf 91277957943849737030778894)) (node (lf 62128917192721) (lf 1135007169977516086) (lf 62128917192721) (lf 62128917192721)) (node (lf 7718199347) (lf 122610311200804) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 89620667236380) (lf 7748542319452104507412) (lf 10182981046450943836164)) (node (lf 93696104730988573316399126) (lf 1135024762163740688) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1117024657037197376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68726792364093) (lf 122608163848252) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85837127663781805736280076) (lf 927841589735833654) (lf 972886377069330468) (lf 85837127663781805736280076)) (node (lf 139100905906333) (lf 9298239962830412316700) (lf 139100905906333) (lf 139100905906333)) (node (lf 139103322218653) (lf 8855446079352376918102) (lf 139103322218653) (lf 139103322218653)) (node (lf 3244301) (lf 7674476113383164837896) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3211601) (lf 6789068428839538032652) (lf 4630618117)) (node (lf 1400875) (lf 131952334995540) (lf 7748515317645549535288) (lf 1400875)) (node (lf 14027415749) (lf 95662343979054) (lf 14027415749) (lf 14027415749)) (node (lf 2040049) (lf 891794096455729172) (lf 2040049) (lf 2040049))) (node (node (lf 11610988683) (lf 3408255) (lf 81371108507668) (lf 11610988683)) (node (lf 4362444817) (lf 100059853537296) (lf 7969930299621600002122) (lf 4362444817)) (node (lf 102158438002440724053245970) (lf 8855446061760190873654) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1024085) (lf 860290894329774122) (lf 1024085) (lf 1024085))) (node (node (lf 12282159239) (lf 819749701120606252) (lf 882796790993436708) (lf 12282159239)) (node (lf 16711622839) (lf 8043555121041219354652) (lf 16711622839) (lf 16711622839)) (node (lf 15101272279) (lf 1008923970718318664) (lf 15101272279) (lf 15101272279)) (node (lf 2105595) (lf 1004423676336767044) (lf 2105595) (lf 2105595))) (node (node (lf 121508719730829) (lf 107214866481210) (lf 6936741474914936373286) (lf 121508719730829)) (node (lf 8657575993) (lf 8264961094718503436332) (lf 8657575993) (lf 8657575993)) (node (lf 106389051217826615441096736) (lf 120959097626716) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3490079) (lf 765686706262540296) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9597689991) (lf 3359067) (lf 990868890009763852) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 1135026963804553306) (lf 972878681830260792) (lf 8633859947400709554314)) (node (lf 44535523139655) (lf 8265069182209072152622) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 81371108990996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1140973581) (lf 100066497314832) (lf 8117369114535909539860) (lf 1140973581)) (node (lf 1089971177395601554) (lf 5637668880) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 1080966172667183162) (lf 6241820755) (lf 6241820755)) (node (lf 16577650871) (lf 1004413779524010034) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563942537) (lf 1080971124496269356) (lf 891810587452260388) (lf 14563942537)) (node (lf 138001394393243) (lf 7600878299267658596380) (lf 138001394393243) (lf 138001394393243)) (node (lf 138003542139083) (lf 1117005965339295822) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067577) (lf 972888576562495562) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319067) (lf 113262784528448) (lf 6789203553321033809962) (lf 1319067)) (node (lf 11953940565910645915652) (lf 1116987273641459756) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 843877) (lf 891787499385962504) (lf 843877) (lf 843877)) (node (lf 3408175) (lf 6789203534629336137736) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1188989884648439812) (lf 3539297) (lf 7969822179145682452492) (lf 1188989884648439812)) (node (lf 7315234853) (lf 927827290380009488) (lf 7969939299124273365052) (lf 7315234853)) (node (lf 131405532684431) (lf 9150593962542034059310) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 108858027065380) (lf 16040943823) (lf 16040943823))) (node (node (lf 10134659219) (lf 123156241842192) (lf 7969840197942238478356) (lf 10134659219)) (node (lf 3825508373) (lf 963883575726948368) (lf 3825508373) (lf 3825508373)) (node (lf 48934106587207) (lf 117653516222528) (lf 48934106587207) (lf 48934106587207)) (node (lf 8255266875) (lf 1004418177973239864) (lf 8255266875) (lf 8255266875))) (node (node (lf 12550643867) (lf 981880387217866798) (lf 891816085010481188) (lf 12550643867)) (node (lf 33539064438813) (lf 1116978477548437532) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725718605853) (lf 1080981565829988436) (lf 68725718605853) (lf 68725718605853)) (node (lf 1157563659344281824) (lf 1004423677276291154) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 2214830097) (lf 138551552344128) (lf 945849387484594218) (lf 2214830097)) (node (lf 963883583311200390) (lf 981879282807242796) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1990891) (lf 1004393985764278284) (lf 1990891) (lf 1990891)) (node (lf 3506491) (lf 7305757404690416893960) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3440961) (lf 8117414143935113560072) (lf 548869)) (node (lf 6510092321) (lf 117660831105096) (lf 7305739413381651562546) (lf 6510092321)) (node (lf 48933166964805) (lf 8043744281021662281772) (lf 48933166964805) (lf 48933166964805)) (node (lf 8929278100447367282850) (lf 882810539720867852) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3178861) (lf 8117414146134136815628) (lf 1138699)) (node (lf 59927477723173) (lf 1080949679992307728) (lf 7674737355146901635140) (lf 59927477723173)) (node (lf 8781650092016033906830) (lf 837769590544482358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 114362027737124) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161207443) (lf 136352529055760) (lf 7748515297854340235284) (lf 14161207443)) (node (lf 499733) (lf 1135020364117164048) (lf 499733) (lf 499733)) (node (lf 103367511432038939215151126) (lf 138546787287104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980598971) (lf 882808887433527356) (lf 16980598971) (lf 16980598971))) (node (node (lf 14698111115) (lf 1080959579020197934) (lf 990895278289027108) (lf 14698111115)) (node (lf 8389140541) (lf 1134992876326420508) (lf 8389140541) (lf 8389140541)) (node (lf 12839492374438441861204) (lf 1135026961187029076) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3293443) (lf 122610042896472) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1597579) (lf 3244363) (lf 7748569334452799012872) (lf 1597579)) (node (lf 12282355879) (lf 1080977173353726030) (lf 7969930286427460468786) (lf 12282355879)) (node (lf 12175328513094792527882) (lf 819750795330633774) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911047) (lf 860278798225293332) (lf 16040911047) (lf 16040911047))) (node (node (lf 7453250302387237781643) (lf 3506553) (lf 972854492574449676) (lf 7453250302387237781643)) (node (lf 855780147877691534) (lf 819750793317302288) (lf 909835983628353606) (lf 855780147877691534)) (node (lf 12396716473473078722576) (lf 9150512902146787754038) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16309182643) (lf 1004400584578973734) (lf 16309182643) (lf 16309182643))) (node (node (lf 3691175955) (lf 107212853379100) (lf 7969930269934786052116) (lf 3691175955)) (node (lf 9076653869361651925158) (lf 1080987063388209168) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882133) (lf 1008919572671742024) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754468946108) (lf 909834883244310596) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 121506572230805) (lf 981884785264377910) (lf 990902974870536228) (lf 121506572230805)) (node (lf 1135011022429847708) (lf 783720898799976492) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 778331) (lf 9298167939321234718810) (lf 778331) (lf 778331)) (node (lf 3490065) (lf 6567707497755597504520) (lf 3490065) (lf 3490065)))) (node (node (node (lf 10000343173) (lf 3227987) (lf 8117234002149041668108) (lf 10000343173)) (node (lf 102816082665643) (lf 1008923977362178134) (lf 7748524324844804292664) (lf 102816082665643)) (node (lf 14832722061) (lf 1008901980485582894) (lf 14832722061) (lf 14832722061)) (node (lf 7315742795) (lf 936830092729516052) (lf 7315742795) (lf 7315742795))) (node (node (lf 774704907278172292) (lf 107214597963811) (lf 747678909252026388) (lf 774704907278172292)) (node (lf 1369155862459154448) (lf 1080963973643681808) (lf 8117540284307098763344) (lf 1369155862459154448)) (node (lf 133605092909203) (lf 927843783054721082) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 990885382885965866) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563860629) (lf 94568939323436) (lf 846770192460890148) (lf 14563860629)) (node (lf 67623924949035) (lf 6715398554930970476572) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398278219) (lf 1117012562409111624) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 936857586962661446) (lf 2056439) (lf 2056439))) (node (node (lf 8117414155484147122316) (lf 107214866645050) (lf 7969822193439333613606) (lf 8117414155484147122316)) (node (lf 614467) (lf 7600896322462261133356) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 105012487553032) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309861) (lf 891787497707962376) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13355835527) (lf 3178845) (lf 6936741460621285212172) (lf 13355835527)) (node (lf 4094009387) (lf 1135030264486920288) (lf 7969876248729490063420) (lf 4094009387)) (node (lf 100949364644900102929465358) (lf 1008901980485746734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13429788193594314358828) (lf 122606955348004) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 2214731785) (lf 13086752784) (lf 7453313349478921994260) (lf 2214731785)) (node (lf 3825623061) (lf 136347495432208) (lf 3825623061) (lf 3825623061)) (node (lf 51133264076869) (lf 117653516124224) (lf 51133264076869) (lf 51133264076869)) (node (lf 16712130777) (lf 1004421476105519154) (lf 16712130777) (lf 16712130777))) (node (node (lf 972878685320429716) (lf 819750800632234030) (lf 97863783039012) (lf 972878685320429716)) (node (lf 9224227824150620029082) (lf 837755296893321244) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675210) (lf 9150548944137946316878) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034785) (lf 122609103372362) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269911) (lf 119857706909760) (lf 7674692304856976687146) (lf 1269911)) (node (lf 56630151028807) (lf 1008900880974020652) (lf 56630151028807) (lf 56630151028807)) (node (lf 942115) (lf 1004421473286946824) (lf 942115) (lf 942115)) (node (lf 3326257) (lf 801715507710803976) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 7674728314962298044424) (lf 77978150488493595035746308)) (node (lf 303139) (lf 123158389325896) (lf 828760195219259442) (lf 303139)) (node (lf 48933166964745) (lf 8265123224305089069100) (lf 48933166964745) (lf 48933166964745)) (node (lf 7315693605) (lf 909804096918732812) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033271307) (lf 3309933) (lf 7969876222341210996748) (lf 5033271307)) (node (lf 103365704237196) (lf 819749693805658128) (lf 891820485607211076) (lf 103365704237196)) (node (lf 44535523123217) (lf 927841584031465526) (lf 44535523123217) (lf 44535523123217)) (node (lf 13577380161132323242064) (lf 115455096930340) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7748434236364146507923) (lf 878297595318222876) (lf 7453376399873705295892) (lf 7748434236364146507923)) (node (lf 31339772796967) (lf 131948912214032) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441748119) (lf 1135024762163740736) (lf 119311441748119) (lf 119311441748119)) (node (lf 16846250171) (lf 1004417078730031164) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537050976269) (lf 1135002774548742190) (lf 936856480001851428) (lf 33537050976269)) (node (lf 4094009373) (lf 1080949679992766492) (lf 4094009373) (lf 4094009373)) (node (lf 139103322218715) (lf 1117024657037197396) (lf 139103322218715) (lf 139103322218715)) (node (lf 3178761) (lf 630578717038575624) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1089541) (lf 3359055) (lf 7969939270536971042824) (lf 1089541)) (node (lf 100617059360903) (lf 117658683621460) (lf 7305757431078695960632) (lf 100617059360903)) (node (lf 15772278987) (lf 9297978763947629002798) (lf 15772278987) (lf 15772278987)) (node (lf 15503777959) (lf 1004400583371014164) (lf 15503777959) (lf 15503777959))) (node (node (lf 24740957921293) (lf 3375485) (lf 846758097832935444) (lf 24740957921293)) (node (lf 8781505959233624260750) (lf 927837185984806928) (lf 936857581392625734) (lf 8781505959233624260750)) (node (lf 16175079633) (lf 1080963973643927606) (lf 16175079633) (lf 16175079633)) (node (lf 1024115) (lf 1004411579695415334) (lf 1024115) (lf 1024115))) (node (node (lf 5838921751) (lf 981891931620196380) (lf 8117513229723985657876) (lf 5838921751)) (node (lf 1515577) (lf 1135039055815114768) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 117653516222536) (lf 53332287332425) (lf 53332287332425)) (node (lf 140754468700348) (lf 945863680263340100) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 103914654638229) (lf 1080971125167358006) (lf 114356457701412) (lf 103914654638229)) (node (lf 516151) (lf 9150368781461153497132) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 9298240000213807661152) (lf 1827035) (lf 1827035)) (node (lf 3391773) (lf 7305577260705321746440) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13221666949) (lf 3408215) (lf 828739301008506892) (lf 13221666949)) (node (lf 129205167038635) (lf 1135024764781297750) (lf 7969903268128231079992) (lf 129205167038635)) (node (lf 14832672909) (lf 927837185985019950) (lf 14832672909) (lf 14832672909)) (node (lf 16040943787) (lf 1004418175557320724) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 119857706909763) (lf 6936777493816350752788) (lf 5301985295)) (node (lf 3691405331) (lf 102259413696528) (lf 990907373990936658) (lf 3691405331)) (node (lf 1089990970752647314) (lf 1008908577555349562) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712130791) (lf 1004403883919212594) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805747849) (lf 107213927120940) (lf 936842186350477348) (lf 10805747849)) (node (lf 94905178124558541550665754) (lf 7600842270470639566876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 50033349713947) (lf 1135030259721961544) (lf 50033349713947) (lf 50033349713947)) (node (lf 2023663) (lf 1004421477447696454) (lf 2023663) (lf 2023663))) (node (node (lf 270351) (lf 1080966176089964602) (lf 7674728331454972461094) (lf 270351)) (node (lf 1663171) (lf 94562832351276) (lf 1663171) (lf 1663171)) (node (lf 123709622460577) (lf 1004400582565707784) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309863) (lf 990866690986508296) (lf 3309863) (lf 3309863)))) (node (node (node (lf 7305658333200028598407) (lf 3318163) (lf 7231925394598193938444) (lf 7305658333200028598407)) (node (lf 24741897609229) (lf 1135043458626453624) (lf 7969885255928744820796) (lf 24741897609229)) (node (lf 131405666967755) (lf 8265105211006091182126) (lf 131405666967755) (lf 131405666967755)) (node (lf 7449960527) (lf 122607894986788) (lf 7449960527) (lf 7449960527))) (node (node (lf 1204243) (lf 113262784528400) (lf 8117396136133673811988) (lf 1204243)) (node (lf 499763) (lf 117653516124176) (lf 499763) (lf 499763)) (node (lf 5973385237) (lf 136347495497792) (lf 5973385237) (lf 5973385237)) (node (lf 141303956054201) (lf 1004406083345154104) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1269787) (lf 95668450885678) (lf 909828284765110308) (lf 1269787)) (node (lf 4362575931) (lf 85766739329052) (lf 4362575931) (lf 4362575931)) (node (lf 9224371956382669815962) (lf 9298140911126400680014) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8657838145) (lf 990906273405468735) (lf 8657838145) (lf 8657838145))) (node (node (lf 1237135) (lf 131952334995520) (lf 7969876238833885413418) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 927836086876094508) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990885) (lf 74774039224328) (lf 1990885) (lf 1990885)) (node (lf 3408183) (lf 7453313342881852227592) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 882780301003620360) (lf 1335429)) (node (lf 1400995) (lf 138551552344136) (lf 7305793456577180106802) (lf 1400995)) (node (lf 48933703852041) (lf 8855446056262632734764) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876165) (lf 972854491702034444) (lf 1876165) (lf 1876165))) (node (node (lf 10403029131) (lf 3482023) (lf 891789699281633292) (lf 10403029131)) (node (lf 12617883788) (lf 927836086473162768) (lf 936856481880997956) (lf 12617883788)) (node (lf 62128917192777) (lf 1008906378532094006) (lf 62128917192777) (lf 62128917192777)) (node (lf 1990771) (lf 122610042732580) (lf 1990771) (lf 1990771))) (node (node (lf 1946329093) (lf 878304192388087836) (lf 8117459186528457113620) (lf 1946329093)) (node (lf 93696104730989123407855654) (lf 1008923970718318608) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798002144061571270) (lf 1080987063388209216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389501021) (lf 990895278490615868) (lf 8389501021) (lf 8389501021))) (node (node (lf 85835946946058649289785356) (lf 107214598045750) (lf 107759387836452) (lf 85835946946058649289785356)) (node (lf 103916399599773) (lf 8855446047466539712540) (lf 103916399599773) (lf 103916399599773)) (node (lf 139103053766813) (lf 8855419057754612645974) (lf 139103053766813) (lf 139103053766813)) (node (lf 3326217) (lf 7231754255613330292744) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3490127) (lf 990866692060708872) (lf 4630585349)) (node (lf 1368201) (lf 123156241842260) (lf 846777892263657528) (lf 1368201)) (node (lf 15772246155) (lf 8264979110216524578862) (lf 15772246155) (lf 15772246155)) (node (lf 16712081637) (lf 882810540257738772) (lf 16712081637) (lf 16712081637))) (node (node (lf 9887652997286160605188) (lf 3539325) (lf 945837291111481364) (lf 9887652997286160605188)) (node (lf 4362461201) (lf 1080959575597105168) (lf 8117540278809540624454) (lf 4362461201)) (node (lf 63228026216531) (lf 8855401025763917086774) (lf 63228026216531) (lf 63228026216531)) (node (lf 991333) (lf 860285396771553322) (lf 991333) (lf 991333))) (node (node (lf 1761431) (lf 1134996726765027356) (lf 801731996492808228) (lf 1761431)) (node (lf 8120705081) (lf 774704902110019612) (lf 8120705081) (lf 8120705081)) (node (lf 12691792317210438565960) (lf 136347495596104) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1007735) (lf 990899676335603775) (lf 1007735) (lf 1007735))) (node (node (lf 103914386137229) (lf 1135014320695902262) (lf 990910671452045348) (lf 103914386137229)) (node (lf 1564847) (lf 7600878308063751618604) (lf 1564847) (lf 1564847)) (node (lf 53332555800657) (lf 107764958093380) (lf 53332555800657) (lf 53332555800657)) (node (lf 3359007) (lf 7969660047360073564168) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 936825693676011532) (lf 4764803079)) (node (lf 129205167022219) (lf 1080983768276009050) (lf 7969939296925250109496) (lf 129205167022219)) (node (lf 120959836651660) (lf 1116988373153153070) (lf 120959836651660) (lf 120959836651660)) (node (lf 1126030764498567338) (lf 990873288258060308) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13892706439) (lf 107213926793232) (lf 7674647256766074994708) (lf 13892706439)) (node (lf 133603213598867) (lf 1116994970222805008) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973385299) (lf 1080966172667084858) (lf 5973385299) (lf 5973385299)) (node (lf 16577880247) (lf 1004410480989077554) (lf 16577880247) (lf 16577880247))) (node (node (lf 14563844233) (lf 1008900885470511148) (lf 828760191729549348) (lf 14563844233)) (node (lf 138001394393267) (lf 9150368772665060474908) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733439179) (lf 981897974504915022) (lf 121510733439179) (lf 121510733439179)) (node (lf 1958079) (lf 108858899685446) (lf 1958079) (lf 1958079))) (node (node (lf 188431) (lf 10939334720) (lf 936839989206581286) (lf 188431)) (node (lf 11953868501719538221060) (lf 981879282807078956) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9445746397716005191840) (lf 882810539452432392) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3309867) (lf 6789167505832317108232) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188959098322862084) (lf 3473761) (lf 7231952416195958210572) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 837755296490422288) (lf 909830486070214716) (lf 59926403964941)) (node (lf 131405666967695) (lf 8265123225404600696878) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 107758515421220) (lf 16175194343) (lf 16175194343))) (node (node (lf 5570224147) (lf 117660831105040) (lf 7453331363877431509012) (lf 5570224147)) (node (lf 4094107685) (lf 136347495497744) (lf 4094107685) (lf 4094107685)) (node (lf 5704818709) (lf 1080977167783411776) (lf 5704818709) (lf 5704818709)) (node (lf 8389615707) (lf 1004411580903374904) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107389979) (lf 107214061338670) (lf 990893079265738788) (lf 6107389979)) (node (lf 4094124077) (lf 981870486714056732) (lf 4094124077) (lf 4094124077)) (node (lf 53332555816989) (lf 9298276019115222040654) (lf 53332555816989) (lf 53332555816989)) (node (lf 17249018097) (lf 972892974609006674) (lf 17249018097) (lf 17249018097))) (node (node (lf 1826959) (lf 136347495456832) (lf 891806191956049962) (lf 1826959)) (node (lf 127008023109831) (lf 9150512896649229615148) (lf 127008023109831) (lf 127008023109831)) (node (lf 1990887) (lf 105012755988492) (lf 1990887) (lf 1990887)) (node (lf 3359035) (lf 8117396129536604045320) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1335431) (lf 3342663) (lf 891787500258377736) (lf 1335431)) (node (lf 56628540203047) (lf 981897979403911246) (lf 8117450195821876772914) (lf 56628540203047)) (node (lf 58829979639883) (lf 9298239971626505338924) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958119) (lf 76973062479884) (lf 1958119) (lf 1958119))) (node (node (lf 13624270987) (lf 3252619) (lf 936825695555420172) (lf 13624270987)) (node (lf 96218744414351) (lf 1008900880973791248) (lf 8117540277710028996676) (lf 96218744414351)) (node (lf 12396716473473078771784) (lf 1008906378532159542) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16577880275) (lf 12818677796) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312403) (lf 107212853280796) (lf 7969903248337021779988) (lf 10537312403)) (node (lf 101717107957927) (lf 1008926169741606928) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798001593970114710) (lf 1135039055815114816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 891820491177246788) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663780156267462668) (lf 927848737836482614) (lf 990900775847247908) (lf 85837127663780156267462668)) (node (lf 103916332482716) (lf 6715398563727063498796) (lf 103916332482716) (lf 103916332482716)) (node (lf 16980353181) (lf 9150593984532266614870) (lf 16980353181) (lf 16980353181)) (node (lf 3293453) (lf 7969624018563054534664) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483200005) (lf 3244369) (lf 6936642381429482881036) (lf 2483200005)) (node (lf 32438747504683) (lf 131954482479188) (lf 7969876246530466807864) (lf 32438747504683)) (node (lf 14832771275) (lf 927837185984954414) (lf 14832771275) (lf 14832771275)) (node (lf 136355549855972) (lf 1004411578487455764) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 95118293049477) (lf 3441023) (lf 6936723450620822208532) (lf 95118293049477)) (node (lf 7583834157) (lf 100060390408208) (lf 8117504252211544850506) (lf 7583834157)) (node (lf 102158438020455122562727954) (lf 9150593966940080570422) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172049240148) (lf 882810541734133802) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 14429642887) (lf 837764099630121004) (lf 891803990382395428) (lf 14429642887)) (node (lf 2039993) (lf 8264916049926136627228) (lf 2039993) (lf 2039993)) (node (lf 16711885015) (lf 1080981565829988424) (lf 16711885015) (lf 16711885015)) (node (lf 2105591) (lf 107764958199876) (lf 2105591) (lf 2105591))) (node (node (lf 6936696433977169445004) (lf 102265520717882) (lf 7674611237864660615206) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 8855256905078282829868) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 106390194929471084095537184) (lf 12818677855) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3522847) (lf 801715503818375176) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10134560903) (lf 3391835) (lf 76973061996556) (lf 10134560903)) (node (lf 8633913990596238000266) (lf 1080987066810892384) (lf 7305793462074738245692) (lf 8633913990596238000266)) (node (lf 61028331806795) (lf 9150512897748741242926) (lf 61028331806795) (lf 61028331806795)) (node (lf 110016824881924623630630956) (lf 122605479493652) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1140957193) (lf 107214597963792) (lf 801722104780570644) (lf 1140957193)) (node (lf 1089973376418857106) (lf 117653516058640) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51132995624981) (lf 1135009369000935482) (lf 51132995624981) (lf 51132995624981)) (node (lf 9150697582724241866934) (lf 936846585403932722) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 14564139169) (lf 1116987276527599660) (lf 936846584397053988) (lf 14564139169)) (node (lf 102816351084699) (lf 819740899725983772) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003407855819) (lf 1135020364117213262) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658067569) (lf 990902981514461258) (lf 8658067569) (lf 8658067569))) (node (node (lf 1319063) (lf 10939433024) (lf 7231952432688632627242) (lf 1319063)) (node (lf 15369543813) (lf 1135001672419377196) (lf 15369543813) (lf 15369543813)) (node (lf 876645) (lf 1004411577682149384) (lf 876645) (lf 876645)) (node (lf 3178801) (lf 6936777487219280986120) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188989885118226438) (lf 3162467) (lf 8117396131735627300876) (lf 1188989885118226438)) (node (lf 4094009357) (lf 85767544340496) (lf 8117540273311982485564) (lf 4094009357)) (node (lf 8781650092566125297862) (lf 9298167915131978907694) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 122608834625572) (lf 16040943791) (lf 16040943791))) (node (node (lf 10403094675) (lf 123158389325840) (lf 8117414150532183326740) (lf 10403094675)) (node (lf 466981) (lf 981897974504865808) (lf 466981) (lf 466981)) (node (lf 65426915254355) (lf 119852807913536) (lf 65426915254355) (lf 65426915254355)) (node (lf 8255135803) (lf 990893079467360312) (lf 8255135803) (lf 8255135803))) (node (node (lf 14698127515) (lf 1008901980485435427) (lf 909830483788398628) (lf 14698127515)) (node (lf 68723570860077) (lf 1134992876326354972) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057749) (lf 1117010363385823316) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 115455969452114) (lf 3162371) (lf 3162371))) (node (node (lf 4362346525) (lf 113262784528456) (lf 8117540263416377835562) (lf 4362346525)) (node (lf 1035941177349128326) (lf 1008900880974118956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925315) (lf 860285394758287372) (lf 1925315) (lf 1925315)) (node (lf 3522875) (lf 7453331357280361742344) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p37761 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16bc2b7456b8b5e15aa2b4c5af0ad115b62d7856c8bab16b42ea45d38b5a174a2ecc5ad0bb150661e69418a82b0cf4a0a53df87a24f7a9e3c217278d4cb62d8932c839308640e45339876a4ce23dcc7b903b550860d281f8a83f01041ed541d8fe6215643d88548fe322943f8541b82fa06fa152c759054a07e2a0cc06d0c5e100aa0bc0d501a200b21edc3c307b550561da86d3026a0ca2a09c5a50ede16fa896d12d2823135c27784eb220d44b689684e509c24422896d12d09ee4a62266c3d10999503e0ff837302e6066aa06c4e525354ea63b385a9280612d442e885f117622cc438884f27520734283540b8ece14c42c093f528130804a03c87d280b066c3dac80d0f69500e0bb86ff096a154aa00c70706c94ffe9e991912162137c8ca45c38b4a170a1f0c04907c14ff633b86750c0d4fee1da813506494fe60bc802ca7ef21d4451c8a511454fd62d282010b0216fa9f9c73f0e8e1c92266c6a709994fae9f58934a7e305ec05c81bea7df1dcc39344cd821a13329f6c77326ee18b430353eb93f20dcc4e953e9879e1954303436787660d9a9f3c1dd03ce058a3ecc8010fb14f969ed93e38412079c0e153e18206133a269d3e109b6134c8c953e1a362139c8c853df8b5e16c4264462d8c5a18a43ac53dd848e0d929edc20902c54f6615d8c4aa7af0f4408184cca7ab1c1c1b353d3a7a642dc26d90baa7a713cc27191b2a6ef1dcc9bb53d187a213323cac86f0f294f3e09a832aa79b0f3431183fe86d30ecc1b453cb87661c1c1b453c982fa07129e3c655014a097a156c3b705594f1615493c38d0619fc303453989fa14e21ebc3c307ad0916109808d04891f4e13b87d288df10ec2378458a783315c67782b715ed4efe07280e91f254ef609b851aa77700f49da53b983ba079c0b253b78426024c12253b58c1a0f723e9c60d0c920f0c109808d007a09143e983dc902f21bc40b53b383ba079c0b547ab90de1eaa9d8c20b0e961cf4254859b0bb140c681884e120294ebe27a84e520614eb62fa85f70e254eae08d819aa75314c42df53a78ec60efa9d2c3c30c1a0f62985c60b26154e8e346918e8ddb4e143b887588dd31ba43768758a743024c121539f8c26182c8cb416d8c16184494b416982d2077c0b6539d821a134218cc3af06314e6e01b83d9273301e49cbc79110214e5601b83d8a7270f3403380d908050b5601692fd05aa0ca29c8c5b125fe4e3e016817903f11f6e45d87daa71b16942e08199271721cc9c4c8b30f5d4e1e09b816aa70b1c0c3808606a7071c142cb872aa70305d42aa44838b660364241537f901221e643d8878a6fb012c07e802ca6f71bfc0bb834ea6f30ecc38793778cea1d620e4c6a7021a0b720e3c1c703ba07229a9c5e926a619929bac61d00b60fca9b9c21b00f64dc63e18791915a1e429b7c67b0d291e0630b923f24ba1e0483e917506120c1417990ed2466482c080936d80964dae0db8122a6d3015c03e53678e0e1d629b2c7730e494d8e10d866326c3222c3e2535f8e0a1c929aec7170cc94d6e01880e101614d6640d880ea6af17c42f583fea6ab17a49a9c887115621fa9a8c6470cc14d3e32482770cc14d3638c8662a69708240b35349818e068c0d681f8a68f0d640fc53458f96221a9a1c3d90cca4d06409888b913e222a99fc1b3018d4cde14d91e28fa74cdc3e9533d889a41f23c0d175051200ec10786090be617bc1e1933b0612482c876830502020b7c919834106a6478c0468649048a1f4c3c0880f110e0f7435e8664a6770bcc8ba53398dba05041945333812e4cca412c825266f22ac4075335904a22ac3e05333812a4cc60a7814303f14cbe308804109ee0f72996c6dd0282146a995c20103b616fc3db88bb10e14ca641288ab0f314c9e0c880b6a64b12ac991c6790d294c860f081df055a1d3c195531f8cf60ab298ec6e50fda22ec450531ba63609f413d8fa2a6373e3c1418fd0a633026406345db8b5a176a333c6e70dd61d62331c6670bbe198a98bc151262b05140fc47d78c8e199207ec0ff01fa07e2241c68509050aae1db82aa8e5f16cc34284868e5b1cb439e872e800f001c00187d6a62716cc24147d1a5f607e23c6c78d0fa12076437881ca62322ac412481b8f02206a987c44b235d4536324864722994c3645587d2800b0014001864904854c2e38c8664a3d704dc0fc48498c92191c8f547858f0a21223ebc647084d1e263c487d6a6131994415c8251156221a3e6c8ad0f990a9e1db82a68f131e2441547d58f9a22b43ea53078c2e414a3e5c8ab0f954c161e583e0a607040c091530190ee1e9644b87a4a5ff04ec09f802ca5fb04f409c802ca5f704cc098802ca5f31c140bf856aa5ef16bc255842d09054bd608082dca5e709f413d826520d54bc68dc828320b54bbe0ef81e703894bb6104813502d54bae3a18741079a0f3c24352e983c207a40e2421b841e086a973c2150bee0b4c11852e3a5ce4ba497152e785f64b9a974c2e905fe4562970c98913e2239c15d897093134b844c482b712054b8e97192e785de0c148ab52e585722aa61618aa8a5c745a41799202a5c30ae416188daa5bf1d143a192dd80ca01a40fc52db85720b0c55c52d9867204d40b452d78096048a96ad2d525ae00c401a9038a5af4b547d2803b1f194b560198039007e3e3a969c207077d) (ReplayFast.packedGroup 6 0x20caa6bc12f0d964e02a6ac18303f1534e39e87410ada53460f49312a99f1cfc3a094c08ffb1ecc3fe48b782e61be445b819ca99b012c06347af8b061ebaa65c249055553261d687f70f160d3c09282cb0651531e0ba8552a98b07a42b654c3867252fe11382a9054e1d3ca5f54c1844e0ab4a5fc1ef065552f6317806d080152ee12393cf81b24f3aa2fc11328bd52e621488270f0552de3bd8694a903082ca4054b5808e017c01654398e0a50e2a59c13502cd528612694a0a963214443a54af90be21caa56c19d29571ecc40454438eea510aa54c77326dd529e3a49452a94b2134a51c8710b855286168802ca93f091c9e5548382e6520aa4ec17902f600b2a41c3812905526e0be93caa9331cfc3a3872aa92f1e8444854958daa1d62a49c67308cd1a863508758a923202443c85c2a90f05f4a43548f8ca60982a46c24728a607a49e5548b82e60dcc0ce54898b061d842e05487848e514ca42c74906d1520e37c8350a9031dec2ec51eb8b6247aaa3fc77b273551f6090811f005951ee3b99324a8f320dc442547790a21422a3ac53d270d51cea0b82aaa8e30a9c156867f04bd51be3e48818a8db07bc0b1546b895e4dbaa34c20d0bad519e2579444a8cb4bf41955463819e11a2a30c7110add517e0b8819aa8bb14a4a2dc3e528b31b2c0978508a8af04d419454558e16060416b836aa8a7091c155545190ba1eb2a27c43b08a522de38f87b5116d51361688324a8970984149544983c207bc0b254478cd21a529d0d3a10b81511610685d8a887082c2ce85d8a88316642ec539b84164e6aa1fc17f0ad950f63358466a8771bdc2aa5439885a15b2a1bd3610cc950d62168482a8670624388856ca8631e9c404542fa7160672a16d37f0b8150ae0b9819ca85319ac1f28468a8070f9420d53ed82ea1bdc25a8552a7bb19ec15553cf8d0a0aaa9e2c0a905254ed63c28814a7531bdc2a953a783de05aa9d0c71f113621ca9cdc59b0bb11f663ec87bea72b2204438538d8f1621c202fc05d00be07e23c3c7870f794e060ed8884a6ef19ec1545373821a1a9c16f535d802200740915349842a4fb2152c3b705494d0e025934888df0f3c23742d5876a0b52995c5a526554cfe1e19342a64f1b1c9d45321876a4f3a969c3b727892316100938c91870f0c9cd48c1806a4dca45fc039264d22ee305935c9167169ca0148b18e064dda456c3b727b922ae1d593a6914b0f0c9da489f87864e5244bc64b274121ee2d3938090df078c9904863808a4cfa120c2130481090e109824288570f1c21545c18b4a17021f9c3c507e50c6e1d7831a844b084411242238422088a110c2110441109e1e38426863b0ebc18e4317875e0c5a18ac3af06290d361d6834c853b0ec414e480d87564b4a1dfc3ab077d0f661e183d887ab0f0c1ea43dd87860f7225ec3c909790fbe1e283ee87e30f141f843f5878a0fd225cc3c9097113061e484c089770f2425d45558b4e1552233c5ab08cd1eee40687ba9017203440547ff901a1ffa3fac80d0fe9076e43d81da8f6721ec3d9483790f620da400c87b10c51e9e43d87a6801f200400747e790021f9a3e4c8010f911e8640087a08f2f20043cb478790de1e1a436c86f10d9210643788408f3f21bc3cf4835912e20d2425c8a510951fa645287e890a322944284823914a208a44dc8b31161217e459885e8ff322cc3fc4881917622023c5c8bb0f15217645d885c909b22ec426482f917620ba3fbc8bb0fed1fb645d87ec9127224c44d486b912621aa42dc89310b521a644f8868907f227c41f4827913e209a3f1c89f0fc51e7644f879c90b322b442c483d915a20f23f0c8ad0fc121fe455887e8eff22ac3bf48459156211239dc8c10e7522f6462873a917322f439d488591861cea441c8bf0e75220645c873a8bd322042f4487f90fe17a23dfc8850bd11ef644185e883b71ef40ed47bb8f7e076a3dbc7bb03b51e2e3db81da801f1e2c00747878f0e003a3c1c783001d1dfe3bf800e8f5f08042d285c110e622cc3d7817303361be443888bb0fee0bd41a75427887611b422c434b875a0d2a1a7c3ad069d0d461d683508aa7169c2a945058b521412283c5a90a0d14262d4850888cb16ac232446b8b5611aa231c5ab08c511a62d58468884b0f1c2124429878e10a2211c3c7084512fe1e484be8b7f16942df45bb8b4a16ea2dec5a50b79504e1039412a8030ecca0043e187960f829dec5b127794fa610b93e8a7ab0ecc9ea53e187a24f82a12c617232d4ede32593b6a73b1a9c9ce532f87864cba9abc06326ad4dee1d6937aa6eb0f149ba531f876e4c7aa11c61726094be62cb92f885530edc15442af876e0aba243c5b3090d096610b825884bb085c12e425b842e096a2b3c5af0acd10ee1e7843aa5eb086497a44818b66120223fc5b308fd12162d98484864f0ed4193432b876a0caa196c3b5065913261e884c886d70ecc1b5436587660d921b1c3b306c508c610a823084bf085c12f42d984320b6216ec21905b913461e884d089970f442654401879a100228fc5b10a3d14762d8851c8a3716c428d4325876a0c92194c3b506510b8610c82e085b7086416d42df84320b7a130c21704c1100e1e6840287ff0f341ff43fb879a0fea1fec3cd07f9133e1e884ce8a2f16c428b45198b6214622ebc5ad0bad4bde33c92f68adf)) (q (ReplayFast.packedGroup 6 0x1c5474f860d0c9209ac33255d1911e0ecc131828d1d3e39943068649018a0e8c38a8664ab9b0104ae3c817114a3a7a746d5cd2b8e3a32ae7c4f71c41571eae38e99037a13dc710810325ad573627184d51c42056474955cb85d239a2ae3c4f31c42571602595c4ab273a3474c81032b2557160db9302ab2706e4091478d8f1a2062730c6232b25392e72595c51bee39d41d983b5076e0b64a7682db004638842fe82611cca572c73083a3074206f4ae38e990e2e3a7a730ce751c421d341d987450e2a571c730839eab8f098c74f86492b8e223c33255cb9c420c1c73855c98f96088aae2c6110c163cfa725c6132b8a56f472583091be5392e1848e4aab371924330558787ba4d043304e4b87660ed416d95871c9613842fe959b1c56010c132946eab8f205c997546fa8de086aae2d5bd061238daadfc05500ed56f61d983b529d9566e1d983b72b59562e27183dca8df562c3e3514d8512086a7a8c64911753d1e047854708513ce69b086609c4f389c3e04f298a8212c2752c0df1d4a086a75cc08f084d3a1e15982bd1891389e98884269c1b0aec1618c3c9ba3389c11b81f103c608d40b18e27046a08dc7438e0d05fe3742706ce870c26389c11a80351c1a086c17f8eb89c1b51bc7438035229a184c71383b5076e189411880532b361f1c3ca88171e5210247a383dd09e23d442268e0c9e531f1444587c70f3e00d43098e272b363c7cadf840d1e523ce470380df2b7a02c2a37ce8705fe51ba79cc441089a3cfc7928f390e2e1f5aa37ce87006a45343098e27046a3bc475c946f113d56ee11b816aa29b389c1da83b70c4a08c400894229d0f389c1da83b70c4a08c400d8053002208dcacd8e7b2b8a39c474394231ce93a1e6e386112b8610241ec88190f2e01ecadd80e9036e3a1ca668441089a098c1468e9f1d32453438b933eab8b371ca118e750c22570c20483d910321e5c03d95bb01d257147434f478812104c7a355c5888211347408e991d3e191c306871d05024cfaae1c043006e371aae0c5fd04c156fe13182652b323afaadec08d011e3afcad38f24ab77037c6fb5399806e4e641ed4e0d80fa01dc20480df1c1956e610d87c7102e0f6275cc26304ca566475c47bd903a1ef2adbc64b0fb24edaaccc3b3076a0edc12d959904b156d63f887b6ab670b0c15d8c40ab47568c1ed55b180ae568c1ec55af85b60b642fb801d046156b604c8260ab57023405855a9902e227aad3c3b3076e569632a80a504c1568e40c879700f9568642a8508ab3f4dc410d559d8b56033c0ed559b876a0edc317c62f00da08c2accc5f52b2f006c11855958f821f1c3e293110f3e222c21380b1092a1982ac4c08f2b11564e285959180c61002ac7c0930c9610a2ac6c08f0169562e40b83dcab131f1c3cf80b4ab0f0ecc1da9585821a1a9c1704ea59d4a02c2ac1c3b3076e55e2730c1bd0e49389e7138e60ab03023405a557f81be02c2752c79d0f89389e71382f31d4955f60279422aaf706e496b557981320962ab6c61703e2078cab655778a164f5aabac50b2ae7188c20055718d3a03ec25e4e2787660ed4a7683091c4d55be0279304aadb4c14ab5804f02c555ae30b83e0aa9712b4aa55569870e22aaab3c3ad0df22202a78c1e103d253c2ab2c375025e1b2c1668331063222acab1c7ed10055586ab095631a4e12545795563893a1244575556195ea34a42498d4aaabf010c1ea946fa8de086aaaec5f707fe5562aadc217042a0aa2aacc4c70a3d1a8635286a0aaaf325c64684991579555636482cd06660c5a38fc6f90e3d554e874830922e1532e0169417299555460fe819caa9f0aac156824b0456181aaa6c20d026e175c39f851caa971dec2ed554983ce15baa49c0cf2925551e09b8164a9ef081406694f70b85214e0668853109a20d443884690e6a54c2aa2c055006e01f4aa1d39707ad55060c487110ad554fe3bc9534aa7b0834a20c775288154ee0b986f9069d4f2e1cc93caaa7316643ba83990e5554de3b085750b8154d610585d6aa671dbca9852df8e824b7c1565531840a12642e1552f8d9604bc18d552d8b0606723fdc7f10ff554ae3fc88b8aa5318541ed48b7870222daa93c10700594df604c821726f954962be857b1b1950be10081750aee50bc2df5523850609f482752f1a10209ec8bc4b3d967a30542bb8b44967b15d42c18b3ca14f4bc413e827b214d54860a0851ea7431bdc9d0551f82f206fa083c10b020e07e2a8ec3b302fa07e2a8dc17d06d154660bf84330ad9545e39e8694aa2b1a1406c8484a9bb04bca6e5513a9da4b8aa88c7f91009526e1cd949aaa1f3464677848b19f134ae6958b0509162bda695c499092634aaa86c59f0e554f560be93d4aa170cc456455098b3a082c9e4550782ea15ec9d555058876115aa4fc17d293d540e09786cb03b61fcc18c550181aa08bc15654ff808a031aa6fc68529bd53f615381ef065953ee329825ea9f31bdc38f47fd8ffa066aa7bc46729eb20d443b54f3818a0e5c9e454f1818a06faa77c2cd26f5539e09794e6a9db040416c54eb82821472a74c1370a39539e2d483ad0d960b3418c87f51179539606680cb18bd4e863b093a0a9c7505c15654e187a20f3c2b454df81b20ab2a6ec6cb0631536e24193c7279d5366174937a886b10d40c3856ca9a710b4a695477a8ee) (q (ReplayFast.packedGroup 6 0x9e413291e6acf303940748f8eacef086410b9675874259ce1d4817d06d559c60468649048559be308841507b559b60dd8122acd703f409154eb8dba53aab34c61f0c421d62b33c6c90631599604c80950555598e2e08d25a9ea11a257fcaff1a862bc42498d24aac32c04ab0566182fe15aa57fcaff0932123c6b54aff963e122c57f565d8e9e1d2435493fc9acb17e42f8863e95fb359458c848d15f93596247849b1ac9407680e8413081a4a2a80ed01d080a404aaaec1e703be07026b8c01d02765572580d65d1602123c24d8d7096035974580848d164d597e326843aacbb126424b848b1605596e31383feacb31d5c3a785b1027e1474b2bc06703f15956116832aaca733d42478cea994b32942478c9eaca303342498464ac9f593c07480e51f3d593e81480df2135593616082c3179d592e18482f321ad5926179830921a5591e1799216ac8b567c03b564383da07acb20c6a105bd58fe09786cb06620b34283941d29b958f62bb85be908f21a4423563b8b4a16a46cf467d8cfa181ab1cc58d085a534ea6985d903ba07842b68749262558de06684950cd611a2b01d5210c8e116cb018660a6e34dc403b56358132097ab19c7410e921c92a6ac5af29a958c60ba962aac5f148c45994af0b7958b6100819aac5708040ce548b83fe522ab14c2bf05862a7aae9d5d31c15589e18482f51cd5589642284bcaae313f4ab85623836e026414694ccab2b56545c6542f8ece50ba7a3cd5b1b12124c58748bb8a8e22ec7a353cb848e4f2ab10c81d0f8d587e0199368ac0b16c42d99604ac3b0e6c394561b8202048aa0cc01126093bde0db94cc9d4f16c42d98ed928323a9a754c5b10b663bdca0c8ea88f1f1f2c3c756198132097240fc797103d585e6ab857f1add16de02183d8894f16dc2535615803a031496b561385ba0daa7b3cf670a8e3e02b08c6b91b21583e0118122ac1b12d46ac560b80aa2302b04ccd1057630c2b03c1591cdd581673194191cfd580e34484b0abe316c42d795f08a97005498245498a9615249c04eb39d6650647aa40fb8a8e03eab00c10105bd57fe0548456abfb4fdc37255fb90a21edaafcc8251149209e32388470f0a209c40a842900062292afbc1bd0e4d57d638b8d86abe7191c2a38422abe3132c9ef80150bde4c127a8c2771ea113462fe84d0abdf16b42d78b911b0e15dc6c655ed8b5e16ccaf5c0a50caa10eaaf4c01b018d579e45186e4abcb0d4c1d055e38b6216bc9ce55e186a60e7a42cc53710b22042aefc0f50d321e1aaeec39d0e5554ae37f952b29dd576e0e685c2abb3567c04055d78536088aaeac5b10b5e5742ae9c4e11c29574608184caa73b0f449ce55358eea1674a9a559597222e2e2ba8b8aab27191cac3c60d2b0d51fe257947ea6cf1dcc9b3536386720caa7d9c5cf09613ec602d82229f4f1fe41a74a0194020bcc17a8fa494033e9c1848fbe9177179425f47ab811e191caca46e188ba2bea1f6c79f0f8e086a1efc3df0d32012400a83c907da17dc30c83091fa20c1c7e1860b05ea3efc16f834106a63ef4109959287db0f7c02483ed0bd30c247e843ed8c160f7c272869901ea0124017801107920c243d582830dc23f3c22484431f963f240478fb12a4220b44149311104e1e843c28887016212f433084fb093610045008fc7001e0fb42f446e189ca03d40c886e111753ec622d845d07fe3f1a3d5c02f07be012418486471f92110c21e8fcf1f960a0c38b87ab0d1a198a3d5c19109ca03d4370c88f0f5604721efc049009e00bc00883c91f4a083c309869907be11242218fb31f763ec414486e1113a548422d845d07fe3eba44ece3310591b8632386190c4617a47d7882708ba54821efc04f00921a647d283df005e3ee426e8fbb05121c5cae886e11f6603943468633161d1b8630993630dc21afc719889ca6c718fc3449362aba301240278fa505121a64309820f00220f2421e84491f623ee404786470e2e22ec2a39353110e18641e49311108a21fc21584b908b60fac27d84031f5d57363828566ab97038405b55c788b6548207cc08f0161022e1e480f901161dfaae1c15f029a07e2ad1c35305bd54860479520ab2719243ec8244aa43191c21342458c9209dc12247cd8f9a086aa84c31f05b94c2636e95209f2f023c3239309084d3bae1cd95089d6f00ec01a8f969c5b4ed41ee47cd8f9a1f0a715c55727c137ce021861507b90c0e0b2823902cd0bc61768e4b06063b4c1788e368d3b3afc14d8dd086070c0c1768e4b0d3a37fc1788df28d3b1a7417984f71c591a76768869d1c563b441788eb69da30a34ac1469d9da2396c1788eea81f703ec34e546f8c2a010c10d4ed184e23a3630a804328dd38ce3e4821a8d3b1a7425f430385da392c1818ed105e238ca181c2ed1c960c0a736ce4b05d63b4a181c2eb060638b2710c6490cc92b46378863e89cf202c45442ed9c9639a474684e71c420bb473844e79c9639d46fb95cb1d1a39c47368e69076a056474984e715a20b341b78c9095a339d40ac8e9309ce0ecc1db8c3319920adc56844e78096135427395929d1b392c73a95cb1cda37dc1d98e8d073e06dcae68e209d1b572c7368df71d1a568c71080411bee571cae855a39d1a3a7c30681591d2637440aa8dc72b86015420a95a2ab9b3a34ae6888f07665744ac183a11cca) (ReplayFast.packedGroup 6 0xa0cb778e872e131a14b848402ae1f1974b4882bd046a185c2f58e8719da1a14b8096f105064f3420180112d925bbe98d90a7082a4c1ab3cc0e92cf20a84b8e53a3a37209ac8a8465d856a0b0415f969127462aac56c86852e0212c432e96c115d14e8e16082bf2d222b649d1868d2e014e8e8d58fcb235e105430b93a2ad231bc4b879691165a5bbc743868509625b043598b2ead235c3c74386f12e1e5bbc34284b12d820af4b48570f857e0b0415a8aab2dde08d415f82c10d0a12c42e796c115b22ba432e970e84d34554134905ead970344b655679acf203a4b0c971d9fa209ac7de5717850609ac8255705a35e5bdc14182a12c32415ab7bd1af04d6453ab77d6ef1d0e1d049a38617046a5bdcb82939b28820ea2b7bc6852ac25bdcb7682832e2d5c6eb8d83beaddb3f2cb76918eae37139c3725719857a123c67b56ef8c2e0ad416082bf155608d43428ad915b612348d782832dde5c5e82b970b2e134f3400896c8ac231accb08570584161724b8256df83d25b7c153570780d6144c200539386aa0b7a95ac4b525694d1e57a82bd19d93a1e7438ae505622ada201d707268e1a143ab875508064e4c00d9708ad831d243a096c0ae0f1a14b8353478d0a1d5c3aa85132cb6006c06a9346ae2b415c06f8fcaabd30044af456f9adf218ecb61d6c318395b5e174915e97835b5c5e0833117b95b9e8b596e71f815c4e1a99634a26f0bd489b57118352031ab87d4251fa21024b8591a0ae1b4d04452570b8eae1d5434293cd00360354b84c06b268f51c49a382a6ae0f596c1fd801b01aa5964a388359054d1f563ea8222903b1f3c40e9374ae0b58cc1d45703880e466a9abd42526ae46e2b78d6f12e063f142038fc6ae07103c20a918aae0350947e8841523715bfe07e94b4adfb081ca4856fb88e601b41ff56f98c765acc35c96baadef558425891aeadeb1b1c296884cade714f4a7456f19f9a464c204919caddf3f2c9d196ed8812466a426c3e5280614244268820add711ccb74c06d27995b9e204916cadcb593454a56e3901e0fce40d83f2adc300cc7e253578822101c9ab91aeadbf0d640509470adbb0d6412f56db90160efab6cd3632daf0ccc19b8bb2adab1d5c3aa82dd05b60d54b69c10503f15b461039696ad9f0804b4b56cd83de4becb65c099054d5b260f081b32d8f4c6415356c587ca1422b61c6b918015b062cc8724ad7f081c29a9490ad7b0cdc5ed56bb95320b0c5e9537fa8264dfc40654918ede524440656b9979e0ae45d256b780ae230ab5acff901be4202b59cbdd2d070b0c5515613866e2a8a152c7490e82579c11382a1054a1c940de80c7073e008c04b9612854b0a843a487550e821d3c1d083a902fa06ccb4182a4ad63427c06f902cad5f30143598c02ad53008c06356898d722f4ab41d68906d5579eaf382bb05722a4aaf3cba3151b0b0c5464bc38e921d04b4195e717860a048b487272d525abc15e863b2d255abe31d969097875a0c5e187410e921c9c60f863b2d4b1acc60e4bc38e821d245e187270e325a7ab4bc5352bfb57f42e14c21844e0caa5e1c7412bce1d243a791690e4e5a5c5ef863b057230845d8833517865a6e1139362ad2f18ecb4b82c32d3559f63cf80f8abcf1d243a087272d4a0a04b3e87490e821c9cb5287192bcd5ab636486e4abcf0a04b4f40b790ea1b24af340b3816e000c05956ab8b8a12c2b52c7490e821c9c2f686090c2e45ecb52826b04fe451c04c825d054244ec11c8fc300aa5aa4b558d1f057a2cbab55c717230e5ab415e96ab11855ab667696ab889a104c8c056a9857e0b0432e8ae8ad4f018c9e656a58c2e45ec11c863b1f8600dcb528c1f17d21af438b84132b26461c8c0843f22fd5a9634691811f8617acb528bed082a10248c2917d08e60fec285918309c23012b52c68d23023f0c38b91872d36037c2269050ad47124c5fa56a1889a461ab4fcbdf2d2b0b0c5525683a3121d243a087272d3e5a5415f9682ad2b4624b41918905825a52b4fc7490e821c9cb4f8c1f0d7a3002b4fc7490e821c9c31d9699ad320b0cb4ecaa52d372a8c3588a98ad332f7cb4bc6b317b95a561c88ae8ad270cdc59656919a3e1acc68e568f87223132b46c2a10d0d2f36b46838706de2f32b46cbc506f62f7ab45c6bd0d723082b44c10505b95a1e01b88190f2e0202b42c06307fd5a0e1c883831a3d5a06239965aa6af4d5c8d0567f86724bd213fd67f050209fc82f567fa0a20a0c8c4535788e64d5ab3ec719183d05e60bc810eac8b00d4b2255b7878e56daa65d55b2995553e9e1954eaa0716a4a8155178e92545a237c64d08dd0b5630182d4a67f183499f562f8ae658baac5c0412b15572e01895caa74315d49d04853891e214aaafc6152abd53de24994f6aa5b0804a9653278a564c9a3d7c37b0f5d59be275966eac870424b21563d840258f2b18c5772c61453601d914ca6cf0ecc9b35671807a0f723ebc60d0fad56761d8959caa4b15dca9252df81aa4b7aa43c397290d50a62469428a7db15ec9f645b78c2a16dab2ac2772ce104f609e9654a6c704d49b14eb780863adaaacc6d52ab1553629e954caa770e04a9d55398e0e54e2a4fc399293d54662ca9518a9130804a4454398b2650e2a3ac20d28e94eee1e193ba912f084c44b480d8ede2032b1cc4a92c714be62d792f8acf7)))) (q (q (ReplayFast.packedGroup 6 0x88a231c46304fa4bcc13d82b52d924c6c15086850c2e424c9a38413082a102484f90a7212e12c42e7970a88c718ecb5995e70d0a118c048d6c70961003698685ab112e090c120800d01220eb437c8467106a1cec36186c510fd118e23186090c2e3adc31d96b32bce1a1457e96e50532114c22c886316423a1c052965f0b265cfa431c21b0f8e205c3e0930d1fb2595484586b11149118eaf3868515fa19a431d96b30eca1a3c44c88370c12185c75b821b0f8e205c3ca87c10f964c34b728fb30bd6118c25896c12d3e218c7ea91f723a656fc8659016a3a7474c865c6b107b93f5614c8669019a58dc23383e307d20f9c20e822308ae3f542e2928e90c71d943478899106e3eccaf38299047a225c431846701920a9a7d9cbd105862a5a431d5e7044e08d4b9c947510c62a4c99a83352101218e1618bd11f662f52231c8632d62114c1f18a97083a118a7edc4990ece4c027eacfdb05423f527ecc649000a19927d9c3e52c6d3a1e7438fd896431a1415082292cb63f6257ed73d17c2125454a4863a05a4a5c957884d88121f4602195b8854b19243308005910e224498687c9000a086a0e5c65d0be217b43ab87550e820a9413c827d04ca0ad434281cb010621343e884b1041a5cb40ab814b03f20a8c86591e88fa317c432e82a510c6072c15a827904fa0994041884d008a1a149a385ef0e821f44b8c9561041a17642ed858d0a7a4e6c2648b21161e2bf498c84b523f9072e15a8685268e099413e8fb30476185c15082291fb647ccb2d81ca9f670ad4342934704ca09f42f68741256a12c41068fb32e594ad6342826504fa09e42f6874126ae558410685db1f6705648658fb290c70a9415a8685268e1974132827d04f217c42f78749057e0b0456d848d2e12020cb2d884d0fa212c422684412a9a15b456f84c915c20f9495a8adc8fa301143ab875524f647ec04c82a310c61f42b84c68515b61234b849356a3ef0a848fb57098d0a12c431d96c12dab2b9ca99c6b315d14d5e2f5902d24f647ec15086172e121f3694b8409255d0a9605486690e9e0a9403887cd17b62a845f482b704062eb43428bf5019a123c07687a30f4a20bc43b846907c60f9460581370a3a148429e9533182d1f36152865d0e821d3caf396e50d0a08e4041965b2d361f34258844d041a175c2a09356ad8f5aecb60931d8d625a7a426c045012e4fe4a7f47cdabce1a14b9e8299008a01c405486090e825ce411b86170c765acc3b2931d109a0cd491d91c500861f32426c6c915262f44066930117b2176c290853d17aa04bc4265301840a14d42e1930101d947168e292451f6318747d8531d83c20824b6342a5854a2f6c5508be9056e080c5d6868517ea123cb4c823b0c7608741138c1d177e1da436483352d2e305ca3a8c0b0a5a4c74a975699867e5b0a152d5e70d0a0a94258863b26af5b04b4c42a5adca579c342973d0bde4d5c11d863b044e5acc5e095532e82012c1525357adca579c342973d0cba17bc2f685eb0e821d3c19f96b3046a5d0c19c974126ae5c24b2596d505ba07240f780d1002a147c0b280c72736150aba0c7490e825d02ba1c765065e579c342973d03f6077c0f082a72c6a5d0cb9c86c92d2e0834b14d62917b15d0e3a487410e9e0cb41a997418e4e5cfe359969eae7b126c2468a96ae7748ec7f8840924893f668f691f508123f62b9ccbb305862a3a9c9c10927255cde0ff838d11555cd642f8804ae531ab443f533580760fb4ad552b980760fb4059501fa51e40d480f8407202d4a3e95c928f081e4a8295cc409082a4ae28fbd6fb1fb647cc0e5c40923ed068699a8428833f067c0e581a0ae4700fc10d56ff8b32307ab7cc4692ddf0f8c28e56cd82e6502e08d940aa0e70bcc83956c984f24f4e13e827b21114d5e3ab8755036e53340a280d1012e07e2865c30921960bccb1a835321bd4c1e2c19489271606827d9c27904fa0c2488047af8ec21eba743c5ed0bd61a1c5e1c3ff01aa0a9a32ed6f90cba2f0c74382690be20ad434282a12dbe0a8cb5393472e524d5c98384052e4a3eccb5593d2a60f4c1ca1253d38eae1d54b1983a90742070412896fea2970ccc55e465d97865be432e8e87008a17c42f787570e921d543a782b50d0a185c31d82372d4e4d1cb6f96c926c65b340fc82a301a2505cb779723229653fc08f8405037a059cb7b84b1088214f42b684c927a65c74b99cd8f1a060cd4657571d857e5c5e1608adcae0b0afc1608ae6addf45e4b3cc26b22893a1e32e96f91d0e0ad411d82a104d13a1e32e96f90bda17ac11d86171d0e5becb3c96ef2c325c5ab3cc5eb2df6185c150971d2e46452c20493469d0f185c2f697052cf20ad430485eb0d0a08a415083ff2e3a5c8c8a584132d6d0ad674382bf05820ad45555717ae3a5c8c204914a84d35c5c1345357a14e4d5c203930785064c1a32ec2390cb95cc612883a0ae5f42cc17a915cae475c8c8cb514ba29609ac8d05347a68e0afc1608ad8ae23025cb88572d896211342eb572ba32e0a0c8295729a0aa5c9e14191a0ae4b46bc1419056ae4709ac8a456efadde0afc15a8c3cae431d9cb4b571f8b261c92b80d7012e1f5c3c20b84111f895c3e8c784151f955c067e691ab0826464ab77cc55056233b2b48c18906d51976b7c8bc30bd65a4432e86172e1e08d457a97012de2) (ReplayFast.packedGroup 6 0x5b94292833f20ca5d2288ad109222a10247db4fb383a65d2c34186850cd21d3c7d996e52e7a5a6c19f85412e724194b1483fb2e922a4c1f2833124915ace1c98b36a71f4bec9c75629858603348e98bd4a0cb5bccb42947492bf04bcb6241d383a658a241cc22900dd19fe198883883a75b940e9852f2d75074e00686830cfe5bdc342867b2dca12c414c90650e821d3cb6482c3040e2c8443a887110a21fdc41796b303a6257c19f974d8a7e1bca0e9cfb3044e0cecba68327297e0fec54d82cb05a608f41f29429152249140e982fb06955ace14c90652d92081c590887511461dac3a796b32e7e5a6cb9c56c98d0a3ecc3b596e50e9e2a4ca988871105e58dcb64974aae9b089c19d86c2ae970034341867b0c7d5d265ea82c315355bdeb7b82c312862514303413f8a36145c09f83feae8f0f441e68516ae8b0dbcb7e574384320f443538606ae830dbc548495f952e2a3ca2e8a9a90df089c437495992be2584303495792ae2564303573f866a5ab2b7dc6cb025e1d243a788510fe25beab97c2f522c55cb637f81770aa55c668e98c0a981b30342968525180530365fd853318195c2e24780cd23a55c2697f851cadf7141ca6e84b305961aa2b7bc8d711aa181ab77c3e32cc55726ae48c4cadb35b64158969eadb330f41598ad8acb35a141fd83ff2a8e0074b2c81a702452ebe55182b7175d2e965d282b715292eae5d58a9ea3f747ecb7b56d38a663402a95d52b0566311ab67c52d23a55b261f183e517aa04dc29f851cad8f05fc0e056bd826e5bba2cbc879106e16ec9fa94930ae629e420e859715c15ae606d81f8ad6b080453c56b18b2615b2006c63900195a7e61e82bd1559568645383e5025e5682b4cc6c92d5a0b34b4b88a1039a1fb4b33564b8d9259263b396ceac7f2a5c2458a94a3e747cc2de562b8236501e0b9848b0a5e08042c09406abb3027412e55b98ade079c28f51fb84fa47ea9d1d5b92745474e09791d2ab93312cadfc6b1188147ee8fd8265235d474e1f286cb23a556e6132827d24014bce364969684d34bcc134552b95c651de1588ab48b2f165ca1f4bab97b20adc5d5542d86a6096a95ac5a7256950ae3b385c2862b1fb418a5407a80e16f2a04c023003a036a18ac7f7062a4d5e14d834ca60f0e4c9835345825e141a98ed6cb28e14ad61d7952aa4ab50242e051f7893a47da8fed6a3154147de2488a96a3eb4e2c2df515fac9642d417a915ea3e74e2cb15481d903a3ec28f0c4210f0d475e2c685d2a3a751dc23451c583025b4c1b351bf8b060e349bf50cb856a579a832d06517562f9c342848d17e5419624b84912d721a145f0506180220ffa7ecc20106fa50aa7eac3832df93a1e3b7942d1019389e25a963e96431dac2e14afd8ed616ea44cd6492e5d22562c7856c90730e14b7e47cd83ae11a23d1c2b52bce088a006c5f300191b8eb6f81f88d5714d4347c48b2df9197e3e6902c8cbb04240fc4645806a5762201c38526fd072e02a96448123010c713821a801b19740e5800d0d0a0ad4342809104472a845d682b717b5003632e81cb012217b42f58687001a09f4979827b2d920a8411185eb0c2e424c322909f096217b4343931b268e105420490a7212e173c20146458c8a4c6cb429097080a4d1a322c41301d22bd2006c5ed0bd61a1c14c865d0396024430486690e9e2a845f48bf50b56033424786170c76307400684b12d82307c3ae865f00e208e411b968517b60eac101868f0d5645343e2888b0cc2191c3228467106a1cec36486c7177e302c361c14106551aae03880cd113203b43d1882f08ce11a43238fb1268a1982347c6690d1e00ec10d87c10f8e1f2c40b91d31f621b8c234882f10411a3eb5e90808cbf18ec60e861717d2123c06682990c1219a475b821b0f8a1f8c44582c50406197c11d832f0d1e198432384671072202c38c88aa8d1f080c75b821b0f8e205c3e087cb091e03348e98fb108d220e440595688cbf0a6430486171d6e086c3e287e3058a18ec60e8be90bd608d415096fb044e2efc19a96b528ea0a9460583e523c1003632e81cb012218ec60e861715422fa45fa848f0bda17ac34382990c121d3c0068239046e5a1432f868f229a1f043e287cb0fc6471416283352d362efa347d6bd20f5197e17f9254801b19740e5809115422fa42478299041e182433496b11d6e086c3e087c50fc6222c1628769001a2c84b4c823a801b1924006865e8cb3125c54f44638812425a048c463012209ec13e822384720bfc8404091abce1a147d9829908c6083c30485eb2dca5a143478617047218ec11b96b3044600ec8a687c10f8e1f2498687cb102e595404883e70d861964b4f95e70d0a2bf444a96c1096119661e286590d561efa44ad5e70d0a114c22c91cf112a46fa048d5e70d0a2bf404895e70d0a114c22c928723ea2256052965f114a164c98e4223abce1a14b728fb305321d3c44a83e907ce226411187cb0f82086cb6c804320ed226617f9060912b1d3cb6c90788d1f17ac23195e70d0a5a1457e96e500e21824334874f0c2e08e431d82372d661d94347889510461b8c44c87cb0f82086cb6c803b21012266af386852dca3ecc14c88990076086c3e388170d863a1a371d24d0dc6106a743d5e70d0a2bf48eb91d309625b04b4f4899a0ca1b0c84b4863ab921f02361c3e907ce)) (q (ReplayFast.packedGroup 6 0x4aac81492950c1e2132bcfc4092c155e7609e82d4ae135d1cb845349a69227e25b6c36f070a0e1c5b6579b85260a5c1cb8260af33085c1495797af325e5cbcd852b140d5e66bcc8a62af3714d4bcb4ca3866e328abbcd7791a9534963b4876d1aa131166228d250a5a149c6725799949a14a450a5797948e14b450757958a6a14ac673575593ca265c4ec89dd12e214b4baa4cb58ed20cbc5d2880711465cfc37286c719692e6e5ab82b917355e4ebc98b968d0f1d5c3a487550e8259a444a85ed0d0d5e4e15c8b52af231acc6784ce1a95a05d40b98ce0af1f339467e8c9123a633cabc6d37f0ae258cabc5c60d118552ae0ff8385174a52ac0cb54ad83fe0e14a568ba4af131d249f756ef988e342467a80cf2ddd5e0e68086bd1a352d261c2836f16915dfe1c2836f16d52e765ce82b916b15df66778d0d19f2474c64d4b59870a0e1c5ac4b9d870a0e1c5ce4ae18eae1d243aa874115c15dee35c8d009b5b36b468c82b918f958ae9bf8cd319de33e45be962b1a095de615c8c52aeef1ae464856ef99d633d48e98c96adb71b1c41956cf93b20e1448f55db840e5d6a419c3e508d220cc417885110e2576cb6256bb8eae1d54a51c097012a07e2371c7570eaa0a8415186e2a60f004400980da8f9b019c1ff45098d8e0f943e68508a5f3193c12e522b859a53724afc0a103f1073e29691d312be073cb6d88569a4b33bc2928d04988b3434673853319f92b863168230955f080498347dd8d66347a33bc2f324550036a51816f001a1d3c33c867b0cee19d4692976f2db241841fd8ae126c60ce409a90cb06521f7415e82b12efa2abc559860707ca0b4c1c18337245e5b041d047dd801a19d433b874f026a0ca4ba182cb219619ec0b796d90cf21d243a086690fba5df45558c3f1886181c24780cd0d8e14b41f282d308d230c4419883106ee21443fc96c526f60744622834f0df231342c792f9073e1ca23eec16f001a1f74bc14ae1a0c219ec57082bd05625b04bbd4ae18cf65b6433c866915c22aac6128c3f1886123c06696ce95c319ecb6c820d0cf21d0433483b105662b6c55e8adf019e1b2429691d309125a7c2ec8ae928fe16343ae8add14f23ecc570569f891254f29a4c9fd0d622782692c67b0cf205bc006874f2efe5dbcbbb936306721f74bbc969f1a4a14d415e8aaf07060cdc3474d258cf62aac33c8c3f092603343b386750cee05bc00686692ec25a7c62185352a620f9469247dd8cea19dc3a794572e860b2c10e86790eae1d243aa866905660ac456d88e7019e4d241698acd06ee08fc14e87dd0ff24dec1a58ae102e64be453c45978d9219e456d80cf0cee19d447388e50c0e1d9c2d283b10e9219a43a78ad90a6a122cbaa8adf026e2b742cb88850dfe2b84b5d84c314f2147c10085812ddd5dde0b797890cf65de433c969f0a6a5e2c15e9777155e122c7ea578b8cf61ae4620578982de0acc15897878d722b72631c5310a56318abbfc67b02de5dfcbb7578586663092bbfc16f2f0619ecbbf578382de0acc1589532af0309f48f4577fab7e0af4bbd55bfab7e3132bbec971057a236abbdcabb0d622ac2bbccab5057a54aabbbc2bd066a2a9ab3dd67b2302099c8a7577583d20daabb9c2170432279cb4889baaee325b44b593fcaedf5dbc55c82bd18955dbe15982b115cd5db61f1851eaa5b1fec1a55395a72a170a8fac58323ea54b2bb5c01b01aa51c2bb4c27d04f64122a91c26b228d4bc6a9192f0aecf1d243a08726aecb5d9448082bd13dd5d9615f82c111c95d8ea7e89f1057a240aa7ec2bf0582239a111c217042a0864a7e416f82de18f411157618e9e04f499c81412cb65d0c28f575f9292251c303575d906e2022badc48b07ca170ca7a9462aeb31264b1f519b87ca0bfc8cd5757803e0ffabaac0cf0916474aba9c6c912bd5d468af8a01081a2262ad0c6c92b425cfaba7c33928ae058c080957aacb312bc2ed5061841a19dc33c87410e9e14f4b7985d720c259625d2c1ff070a0efa39dcba5179d05be39d816f175d4eae9d58168ae97130c3545739856e2a3ab8cc2050926170a39dc6b902de5bda111c73b02de088a201c33708055bfe2fb85fd0d0d5bde5e98ba7056e2a62b72d65b0a3d5b260ef851aab3b05ccace56bb89864be2b14c59f2c652ebe5d78bdca947003444a53ab826e150a8fec17306f24eaa865c21504320c9a832c64f2c313ece2d493ed0dee217c45c4bf58b0a54ec1c081730ff9225630f863e906b4e240cd473b8d1205bc865467d8d0219f2341c2bb1741074e06683e510a611a4284882f0e66528a0b7c6850cf6074c5fa8aa1019a1a0c334874f18023ecc0b7969b067e2efc5f49065091e302c29291d282df2254342867b03a62fd4066800d12b625749e187410cd21d3c60e969b041a2f6c5df85db066a080c3b486c909121cec6058527025e5bec0b788072ad2307a39dc20d0bb612241d585d70b564ef4a7484c307c6304423488350e761bdcb7f489583a61484342867b17ea0334334874f2d3614f45df8be91816154624791d282df0ebc36385ab0e9219a4b7d88330f6e220c233816f0aa2107444a8c109f67074c3a0874f1f6647f419f86f2a3fb074c7d9867b0d0a305c8fe8bf515420334334874f0a425a6c29f8bbf2e322fa27d9c67b2d85074e7d981d32e961a0c342874f2d76) (q (ReplayFast.packedGroup 6 0x2c6c59881ff27fa5bec403956897375ef45cd978d158a407454257c18d221484197979f0a7a5f04be2d78715cd5f0633c832f2a7a5f043b487dd114e2154be184e703fe29ec5408a7d2ea629d2be1c387070a2a2abe0cb110d7a2cc2bcfc6792f7a5e7c56c8abd15b62b8c53c848b2c955e7e33c874927de2e6e5cd979f2f8229ec54286ab14f95f060ff91bf2c161b24562579f960e5f045954b9b97365e7c1c397c195f22b2c545848b0cfd5ef65738a8915922ca4695867eaf6b080c15b960b0d9230bc3588c26af5327e415b898caf3f29f41c68b06af27033c2a85779a9ca5de415b977d19f2123c6775779a9ca30b462b8c5f0aa231ca273c7692f66139c3ee571b93ea0adc4c5564592e60adc4ec56118eca340aadfc7690eca2b92615c901057223925afc2b718552a9e15c8aa695670034062809116be2acca93ccb52d82472e8e596109567148419780a90e921d0419c853d196a4b6c55986c72c561d9415c95bf0fba29e456e87270e4a229c08d836d0ae2549ab15ca8708fa2b92adfc2b92a652d7e04895bf0a420cbc65a8ac30ece081462a84992a625a5c43e86c910160ce435c8b5f174a3242adfccb515861484197833925b65e1cacfc2b92b3e2a1c1c2978cab3f2cbc15c91bf150d024600680c5012131c66388cb8965f2aec15c8b2e9c1b08342ed4c71996a1a1c6388c559c1a3152638c7410e9e14b4638820d2de611cc2ed55278f66067a9ecccb50e821d3c3438cb70a5a08342ed847329d22aca048c0910e8208342eb844d0bb511f60ff847ca5b72aac5398aa7203b07fc364847c996f2b6465b8af4964f31c4559d2db15652b0e5618b2698e331c415d82b71a1502466d68090958740741618ac298e3310c1618c70964f5f0c59352db95be0ae458c4dad9b5a480495e92db19d60adc62952dba57a14cc63382b71a014af629a8531257a0adc67252bd8a6214d46285201a4022bcc2998b0ca40314d42988aec9b5b36b48e29033a06633bc15b8c56a38b31f415b8d18a06714bc63582b71a0936b657b8b290a5e2c4265cccb5197236b480e853518a9407668b82b718f536b616182bb188e14d461e4cb999722c9c29a8af499735f0c29a8ad9196f0ae45564cb5996a32dc68e82b7190132de96d93d8996b549c5964ca5ab3e01f2561c2bb188d1f7637296ad0d8e2b0a0fdc48b160d024611c832f0c3e02a400682630e921d3c04886390d2219d433c80bd01861f74ba3813f2e860ce4a7483ff260a007c00e93fd0246130c9dc95472cbe4af40fd84512f824804148836b0ae22bfc1b68cb5196e5decb0586c9194a2b1265bc4992f7932d6b158a0101d22ca23eec00d04c6187c11c80910c721a4433c80c307f64c143ee4b9daca62b8a5cdc84d056e2d62426c38515091f7619792ab109a0ce457b8ad9157e2bcc53d86c9040e11f61c2960a812308d411c861f001a098c3a786871aca5e9c31f86090be602f4061809125fe5c2423e851b08e60fe423c81dd02a200b422892d9098a0434be092bd0b425c0490087152f6a40cc10d87c51402222c20986632541024619c82390d0e5e9c30f863f001a030c2f985ef0c12116c6b2823504c61d243a087dd0e4e1c941cc844d088e0b6cbe092ab2e0210040488053003a048c50080e92c891f7622d832f001a098c5cd8b9d08e611e422897c10ae25c040488cb5196e1f74bcf960b03fe5c6a65ac49709365ea465a8ae2973b0cbc5ce8cb70fba5e7cb0591c5040e4074bbc4b9d818602f497d832f04c61d5c3aa8dad091211dc5ce806f06da0e8c016818103f207ec8e2978319725e428e2c32f2dfa32d4bc94dada55636b25cec0c3017a4bec197826308ee01bc01691c503f62e748e5c2c3057656fa5ced1cb173a2b6465c978297372e6c96d93d915cd32e63b38489089a11ccb4b8cb9196d5f0e55a82b915c5549e96d8ae688fb1d3cba3861f0eae1d54343863f0be64bfcb84851b07f211f4a934dada0521a346d657ad8e9e5e7419497ad27f9421680280df2109476e7fa80e924a521368ed80e910995f0681491db08a203a42b88af715b22afc57997bf8ed2504c9fb973ea0534a54964902923555ef6245942f14f948068d58309224d36b681a80e91b5940ce24b849b0d1a480455a4c5598aa0adc6764cb996424fdc3b3928f20665a5cb5686c70e2e32e2adcc7490e9e56e2bddc17323e557761bc8cc48cbb1d5c3aa81050cb916763a487410b3a5772bdcc76d077d5ede05097aaaf6b010c01f9108af671da41df51c58eae1d243aa8291238a5eaabd6c02b05bd459e85e82f522cd5e96a5097a52f555e7e5ce97ac97372e6c68e4ce183fe582c3638ce0ae374dfcbc950df85e6437ab05c7692e354af63a4828d06ce5eaa6d6d1b9254218546d6527980ae23028fcc60d2d6d476e7e69035202640a630787d09b6701a4570409184c640a494a92c9257a00d432380910436024c3e291f911160a3498592789b5b40d48dc960b23b532de36386c9196d2e6e6d68b9b237e36ca8e5d267200a49bc8e5979f230940ce94f903308124ada947d28f206948068ed829b24015ec68ff829b23b15ebe179921caf5b347c1c98b7aaf57193c13052aba03a40a494a840925555ea6bc98b78af4f185c44a544b8026512abd2c02305bd5e8e31383fa97372e6c5be57a180da596a426d1ab2592) (ReplayFast.packedGroup 6 0x74e15c8a728123074c04886ab0c3e1a443a0874f26c604d41068501046e058c2ec802b2af5187e0e986ab01224b84280c74f027a432c9b1813528ae083411b96bb02c6012c080947d02450d2608684ce85ab163c39241d381221d3c355813d2196187c054800d0cd21a1c31c86910cea19e4b6883ff05aa4d8ca2b8dad043a08dcba18aa703a61404419964519d630f46718ce727fa16943b382050762032c36392e72e3256b4662887110e60a44ab387db11024e241b68cf1053a0d241ce8301032e2dba419c6790d222d1cb298832968f1a4424c883386020bfc5ab957d2169140633c8d0d19de33e4a87919a83a7080c15b83bd066e53948e28c7318be315c69583e503a620cc28092a8954f150c8ed42d581221d3c355813d0d0e19e4b6886910c720034334936328ae36b456f8aa7066e0b5256fcae715b22aac56d8ae315be033c24587672db50b5633c874f219619a45538b47040e0b544758aef27fa1b1c973960b06de2b3a5a3cb170d8e11f40628a8485ab19e43a790cb168e122c05e80c311de0b549fe4b478a86494a553caf715722c145948b1b0ede576a343c0910e9e1aac09e90cb0c3e00349708cb50d0e5e9c31f8ac3197217bc5538c5509324d8c09a9457046e2d1c5a68337169e2d5c23c84010a16114409a820501521d243a0874f0ae25d3c0ee82090ade5f142d0872706da0e64a1797bb19992d36970861f169a446a553ccb501221d3c355813d219604d4a2b8aa7066e5e1a5abc2ff2dd92d3e17f9700968f1d243a080c5017a030c226802d2f4a1c941688ae587460a42553ccb719722b0c65a92e10c3e003488d8aa715ca125c5a38b4daaa6012c0a981012d7600b25a3c7490e8211343929532954f32dc5618b47154e1d243a08b4d0d661c945974b47840e1d243a084892922031422687252f852a9e24b8ab7018a567a355c7410d5614846d6820d0bb61a4463893d88d5719a455386ab169e1a4433c90612ef22d1c19b8333191a5f2ca9e9792968f1aac3a0820d169e1a442ec86790cd22a9c8309779015200345a3953d2f221accbc94b478ae21d243a0866904060adc5ab859d0b1e1c9c3b4836d07325d846708b4696af0adc54083872f692d3e3559527154d2d368b8955305e655ec08092088d572a9c04890c50c721a443558b4d066e0cccbbb4b4d8cf20034334874f29ca5c6cbd491c52ef24ff46958d710f6233bc67c80c51a0a081405492d716fa160408d85bd225221c443b844f105e1e948828469081203b23d8c2b7066230b2355c67916ae1aac33c87b12ef51aae0068203056e1aac5a78385018a2d325abc679001a19a43a7971b2f524714bbc93fd1a5635c45ab80c51a0a4b5c5be811b21d12d5e33c800d018a2d5a862ccb5218a0cdc1998d2d9a5a3262862cc55196a2b0c3b3953110ea228cb5686b9184e0aec6574aa7801a452c8628aa70c721a4433c906125b65e1c3b487dd1152202c5d28a7d0b3a1accbe452dba0c2452c57380c52ea52a9e862820d2296024430f8741196a1a1c31f95bf0f0214f459387dd11421fb425485d92f0e1b1c553812f2cce0b2c97181bd25b60ae4b1550c5a2964bcc862514baa16452c573550b866e542a979c679001a5ef4bc3800d018a5e7a862ccb5218a0cdc8a550c5996a56fc5618cb7001a1d243a090c50e4e0db41ce978d14f22b9455e8201092e4bca862ccb52a6632d45978aa70d925a5a075d6532aae03ac86257d18932594abcfc6792f3e0db45cd57cf8f9a147abe6c6b315f11aae15b80c50d555ef606297bcaf971ac46485793993a313467d97931a1d2a066178c6118b25c2c63a4969856e59144b48a8113092d365a38b5315022d32ad0cc2f18fe3164540c6c9066a139a53ec76914f629f453a95a115015f263b48af915962c1cad08b1caf8f2be45958acb160e122c3648335033d5a5e65a95bf196e32e45618207237e5a5c24b80c5150d5f165bd97c185762d2abc7cd1f05763132bb0c6c9066a582ab77c6150fa15b4630f86390cea19e4bb0511b99721e0431f5111957a2a9e5538ac69a5b0aec6124ab3892634b24fbc7612cc527ce35986b91625024600680c501211ec610290c52eed139e10289f2843f5bbc1028767218a32346478c252eb6324a0cfc7692da1024655986790d2218e40488521046a0cbc30f866902b2057c19c84e72f82087c29e83fb2ef2067c5a58b6f16b62dc4bc98b74833f19e40cf8c8d191e324c648848f07ca046c888419f8e8217642b880a92a7a19e433489f713b2275c6788ce719ca4ff41c9811b2df61ec40cf49f793ee033424786b92f1d27de3598cfa843f087c4fb977703fa19e4290977b218b1b243b389f32d5a338c45388792e3127de5b78b7916b6081436489f38ece1264b4b421f8cf202a40068263238a34acb8d89f916fa27cc6258c9b13ee4ff468286970236160485a912b155e4314894860f043e111c9a9864722355f0633c8521065e19a4be0853d2ef254f415b8b592f695f0610182b70cf21484197874916ae1aac5a7836d27dd2d3eb05978d0d9230a2355d7c1169a2d4c5a78b590d555f0623e86c9185246fc6174b57856e47146958b570cfe30b2273c6912f825f141b686790a420cbc5cd853d09ce5d4ea9e901c89cf1da427387dd03fe229c53d8a8114fa29d442a9752a03b2a244838ac9120a))))) (q (q (q (ReplayFast.packedGroup 6 0x5e640ea821f0b2e1aac31c88330ece081433c86690e9e02dc1998997184a323c64393fd117a324c09b8c910a62170c438882f10ba518c1f1851f0966130c64a85732e5922f6006809103aa20cc6128679191e1d9c10286690a565d6c64640b7801a02440ea821f0b2e1aac0758833257a19e4bc4836d073a02dc6438c912d9a2d6a05bc6b9016e33ca419c2050c7219e415b8337238a5e643a78833026e215c40696fd1006148429887f72e8e146c6138c3329de4ff42618c6490af0db45658b489067318c3b394910b860dbc43a8c3518465becbb847b18ffe0a52355c597043e03ac0ea86790e8200346428d2b160a53942d282050d56334c64d83ad0f6220cc686812f0f76215ca2e8cee9067326c6258cd303aa19e45828687001a0244bcc8749026e18e49fe8d0510661eb445e91fd16fa0e749f748bd8e921d042b885810e560e745be48338e9219a43a787f7105e518c1f1851f0986344c9f7836d29dd1ec60b9817716fa344c1ce93828d5719a43a782b70f6230ec6168833059a0dbc290880d100e20243f8883729ba11a4b5e8c728b2f1aac2cb86b91619165e355821f01d6075445e8abd159a2aac31c8596917b1aac8a580eb03aa003488888bc94ef0db453b8acb95960a52355d14b043e075433c86690e9e32145828ab915ce2b5c5648d2b019e1dbc10382cd06de1aac1df8521100e20243f8883729ba11a4b5e8b1a95bf1d24006839927de075210fc00d2a7603ae006809101d6087c56f4ab3883a1fe60c3856e843f0244006874f043e187e19c87f8843f087c559861f0d663272559c61f043e03ac0ea8091001a2acc3598b590cf230bc5a68cfb016e14d46784b598cf20adc19b91c5040a19e4334874f16b20e1cab496bf2dfa202429088370a3a0f8c62780cd08d12d6610287670cf231840668b9b16b25afc62c4b9b8e9219a43a78209072e4f240be83670ae20724bb696629567187c10f81d5001a024435986790cd2343c33c8ab3056e0cdc63a852b052e0db4b7e461f843e03ac0ea8679190a34ac30f8b0529ca2e6c614861f0d7a3412614c6690e9e1ec41c3880d2dfa202429088372df12e6e10f81d50cf2539430f8c851a5619a45cd90332ef92e6e15b87b1070e31ccb7e852918ad087e006809101d6087c56fc29705260e8c565c2090ffd25a63a797a10a3d0c5640187f703a20c5245ed2012f3d087e4f9821e91071acc595421f83aa19e400680910e9e087c197914b0ff3515c3fad5570525087e573861f070e32143b08207101a202469588792336170410483970ae24f22075c1d50cf219a40928137026a1fd445e87f901d60cdc1998b4d1852321c6478c930eba169410283ad0df2124c29586c7272903ae0ea8137026a1fd445e8669024a1fe433c86691b5a220c075821e91070adc35995a08ff3321430f8d212c762b2c3b08cd31896343464d83ad0df20b34365888311721fc43fc9357063922f609b81350fea22f40ea8135026e19e43348dad15be1accbe348bd990a187c5738ad716362b2410395648feb04d46d981d50cf200340488669117a1fd409a81372f320a4c11d824d010a4bec3438ce112d25d523fac00d01220a5c1cb836d026a04dc0ea86790cd2452c6d687f4917b05240a6832f026a04dc0ea867901220034334829706da0e5c3488dad2c9e1fd65cd8ade83ab22f4b6081d48fdf102484741d583aa472c65a41d5917a0834048800d0cd2549c7d390c50b3a2ba41bd86f903aa076609a87ff0525075665a95bf22962a9c16687f503b207543f79666a18b549c45e820d01225b047d38cb52b7e00343348ae907461be414a87ff026e04d4593914b29ce2a9a45eccb5001a43148e59111196a4314ab38ac32b3e5f14b04817306f2502c45e559f856e0b0cbbf8c3916aa05cca058c68917b56cc68147ff8eae1d5432782612f6e02740fc47f5875a1b2419982cd117a1fd43ff966703a307441a75567801a54ec65a91cb2189555e1a9829696bf2d7c161978ea18b2b0c00695272aae2ba48888fa7196a43140b9837928160ae2a93d52715d2555e3598cb4aa4f1d0400687492a4d54ee3a487412a4f0e6439350c5a18a2a1aa87c2050b7e170429a943e9f4f3e9c56a550d89261264671550b8a3e2792a1fc49319c550be9828599095e116262fd3bf20f6037c7f84b31842e0a3a582cb0518be0adc67c461f8c3e2cc29ecc7f92a754bce2478d4e816f1d9c05b97189567126455952dba6e64c228edc05b0449471624c8493189d466e5448b311a56522264ecd1b056e31fa617cc9d056e30ba88dd5a5052544461ce87490e825432862c1d314f13e9e9728acc8fdf3e9c3f74aa7954e4442687ccf11a1e14b4bc94a8198b22a042968c74963b0de41bd8b7e960f5de462b8c730a4a31aa565c2b70406187c6168c3b2aca31ca53bc38506de29da0e7c76915962c1c58e8af90d92073a696c591287d34861c3837b19a5260647e89eb056e2602670c8ff130a0adc4f64cb9819a032c62e4c29992e0adc6144c85a38a2ca2638c53d02cd2d3ead98b4f1a052d7ebc782b719052d3e15b8c6885732b7458782b915612d361998c9c968f081c2e14b2f8b02100a574cb2f15d12a9e69682c316bd197632e802c90670adcb7e836f18751aae573974515ad1a1ebd489068c3f321415b8d208a031d9c363852b2bf9) (ReplayFast.packedGroup 6 0x12a422584411a5a2f543118c2897bb2f74b828d1c98530f3405d80c118ba4becb4287cd185131762fd975697ab1cfca7487450e7a1d6c0628c5d18c235945ea8c0d8bf617cc31f4bd5818a02ec06080a925f6215c0b28c29067206dc08f81a3282e31bc1b482b5181a2f34933926f08122f52637c2592bb20d9c2fe92f498c714945204c29817630a40b24c5d8e7e53a43a2873d0eb6031405d8c6118c603140548c6f018a02ec0608c7503ce3174b3b976325f531d606280bb185254740b3823328e20ad2639c6c70a5a5b12637c07118e62f565ea81d718de03345fc86b317ed31be54b8aa32dea2a6a5eacbd5075631bc54b8aa115462a7454d8aa50b5619aca1486f70d8e51e2639c36d179a05f462e4bd597aa2f6c5e88bd717be2f742d486c707ca14b433594290dee3d2ca3c4c6f98de0b0c19b8c1c98c71cfc3a0808303de036cb4d955b0472318a637c20301da50c41df4c6382ce06dc08f947d0c060b749714c6198c24d1c5e74c6198c24d1c54a4c6185864d1c5f44c5da662070a4a3c947129200b262cc5f70f99315e5768d35189f0b0c6724c3b8cd65c2a61bc40100ce4c4a61ac39d0e59074640388030fe21fdc0e88318986718cc31c9384985f08342a08c2d8ef2176a614c0c52685309e2b993268c53193c3144c238daa35c25cdc0372cdd2dc6307914c8d871b743614b6b827655625acc70d2a312d4e1cd93d4913b183c44e45498b4e15224c1cb53130635342918d408b7f1d9c2df459784ea165a4c1cb530a62260a5a9cd331a6e14ac69742779496296425a8a3e84eb09dc1458275050e412a13bc27720a209c48334277851209da5a6c0632cb52d262c3886990d2204a58dc4e521192c1e27084f7216d2c1641e88890cc52b9e44886628fb3192c3ec88968c5318a4b464adf850a41aa13bc2770516451a56bc4f107b92b4e0ea8bda8f0f016c3c34acba366139485d4ac9842e0a42559c05500ae44fa544d0e309c243aa540c4f709ca48f253eca7d1f5a13847da4a7d89ee13948084a77a322139485849b98a5a14cc51849838a4e34f24bfc54312d304dc28f48bd85424be242bd2fb02d52136b43889e906713ac27092cc8cbb086432e47f9851250da3eed053081241521a4c6a706911f6e7eb82711f811ec61b989cc8dfb5c9413e909f04f65c9235bc26902dd1aae6a883351941187e0ff97608b3b4eac0b14597a11247a413791888a0b041c26541d583aa2d041b88b6a87d744bc270910a853b05d42bb962c843f1b2418b41d98f66065a0eac38906e62f2a0e7c26f266904b6363850481d7091c0be839706d1033e1238399052102de37b81750afa154a048c6b30d72341c15b8c6c80b302440068059041a033c0ec800d03aa19d404880cf289601648308639016e03ac09686790cd21acca178d0e825b19e4a1781ce81d750bc4f940b783aa016483086790cd203ac0ea8679160a033c02c9061001a452c5648ad715722b9c58d80b7025e0b34365859d06322a243f981ff2b39033e048800d0e9e187c09681d50cf201648308adf019e073c33486b31a1d073e33482b70d662a02096c0cf15be01640ea914b2a66418410686790e821da409684890bb614843ee88a910162e94a3f8a7c825b4184a3f86690cf25f0c35981ce819f075402c90610cf219a406780ebaef2311415b8b06819f01640069539016f075433c8741160a2ae4067805920c22c6c5738af71592452c10680b7091218e42ed947f0a42407205bc66923a61494588405983aa19e433a800d01225e643a087490e9e03ac05b833926c604d4a2b813d0596087ca2587b126e625a435588330b2e5eb404393ef0e4a0db42b88059197204b46678cf516f20fac3d6965305390fae0fe857123fa340214ec7490cd21fdc417937b08ce2acc688412d997219a43a783ab056e080c3b48337186e25fc4c18c5d16a631bc5d285ab02e6202440194c90f1652b441b86fd0dfe04a409680e5015a52e423340598e821d2419c874f28ae5e6409a8675289604f42cb97ad00461c942b893ef06da0b7c33c936326e625a43d882cb043a1d9c426950f10e221cc9c4950d105e1f6c3b382050d2e19a414e83eb2f2a081406686692cc61fdc9bd80870e921d3ca7b841d00b21fe45bb4059878a1fdc9bd83ad040a1694a2f97bb02e602b4a64878b06961bf402c821329710fae5b891fd19e50a761318ccb137230c466380cb053a524ca3183eb0d6e56da2cbc5f10b2d213633c82b7238a081419b885718c65242419c6ab0e9e02dc9b181d50cf204d419c9457043e4dcc4b480eb05961d043a48669190a34ac58294e527de1c941b685711066334c8198571040a16f443887f726f6164c6894833840a0adc3b78c732cc60f9462b46ab801a024407580b7026a087c3d887410e921aac4198ae315a62a144268769066e07fc1df8725101215c43d991fd161920ce35580b7026a087c006809101d61ec44198acd14f205cc1bc940b15b920ce35580b7026a087c006809101d629dc19b92012f191aae05b83390e9e515c09a80eb03aa19e43a08091001a1d246428ae71a561fd43b782070f622b5c54487250ae21704439938923fa2c422cbd7990bde5e9414940b78b2e02dc35588332ef51ec6104839d0f6120ce15b86b918cd02de3558597043e075433c8091001a20cca86800d0122)) (q (ReplayFast.packedGroup 6 0x137c94e4d718b6e20fc24f4d41a79a188c3e6806d263d20fe41f88129a6f07f41ca80af033934b6383836a869b54441a64d2b8eee4dba690c6cf0d9a181a68fd25709c248fa687c33d2641333e0f78484998f03e4994952099731b4cb4d42cf859e0c6262ec76b18b932de3b8872498bb081424e85c2981740e417a904c975b4cec9054081838202a4178407f8da21472000c081000201fa42ac04d28451cd600e83fe886b166ca3f820b0e6a33dc5d68855026e14f4aa684350bae17540f5817f02f61cfc254851b18ba302c67093e1181b17dc2f7863e85732d3c15c4c0b879a018c042939097df18ac3ac4bc7acd218fa42ac59b0e6a16b4105947f19ee1b8c5d68cb71a1e54d43ba8eeb1a42071c0e0817b198e05fc1ce8d1f160632e421d845704d22f1c42a93e70092303242ac52110a92f1e1fe83fb002217ac6674855867222645f78bc710a92fbeba48c0a978f0f945db8bd117e22f1c7138bee9a43051c69081f90e9a1c92690c1a50e5930360418c0d2939347eb2196ff2725344688d84569a1f166c371947f041633dc4f94cfb86662a9a670d3b9038132de39a8bad0dc6082c2cd85ad09521764a2185d50e82121498994bd086210bc65b813300c654741308293074234340e34cb789522eb42cd820b0bb21d04989843125d6121420085fb0e6a51f40e0842f0dc605f413081c728860a4c1d04bad8416166c39a81e925d2070465b93b10952034c06b944308aa2eb41e7947d052659da21ac7350b36082c0e086e30a7a10d265bc59b0e6a338404f8cfa98ab315465b4ce18b361cd41058cf725d233841ce86e328fe27ce65a809113e5338637180db00ca07a402e859b19c2082c39a81c125d20e84a9a8d0d82b208ea670cbad0416166c39a81e903824ba4a3f83971dd62c0c6708d0d08765504388967706d651f426680672a9934362cd873519f7082c0f481c10242508c2cd873508ad33861058cf7185317d42f6863e975b082c2cd873503d2070409092e90dc62eb41cb95d90bda19546674bad84c2569467046e38b361cd4371811f02422eb467d86e31852051c29e820b0b362eb410b87350b5a2c0c64e88391a1752f415686852f4530a6105859b19ee2eb410b86e30242047c614873528fe16b42eb95350e8233ec685816b25de2c0c0b58133042e215ca6597309a170ab40a28d650452327267dc2171606505a67bc7790a82175a5d6c73505262eb264ec121023e0edca0b8cf6975b2eb42a08c9c99ef07e40bd947c993b1b8c090811f28fe0034aad82ab1aca505a5d6c6e30242047c39a859b0416175c3a08b032ab651ca371cc9d0416166c39a81c118524ee42a086e305260032371cc9d0d0a082c2cd8735038205ec0bf8c29277255742a081c728fe1b8cbd38bac99c317b4667d30508ad332e2549514998f166c3ba839d04be32e63818724993b082c2cd8735038230a40f482ad2aba08d40b14c29876e082c2d68c29028632740bd80d103f13276105859b1852055c2eb87410242047c39a8b0318e9326e161890698eb556c016941700c20ab2614c7350b36082c0e081e902fe05ec63a939b0bae12a42a08c2919360aac125843b1925326eb2f8c93aad6115a614c17b02fa07a4614800d055531d639a820b0b3607040f4817b02fe05f4aae8741055a0aac63a823302cd31d63a0853d0b9a30a4a5e824b090a10ec22a4c6f842a0aba614d3c704be17b41f084569073020c41c4bd58bd64c125d6c24b2a0910d6105859b0baa12a42eb87450e7a1cfc8f596f3277a1f3403385f701b610d49f04b2d86f60e1c6644b19896a0f949594b03879e0f2c22b4965826a058a39acbd50a82031405d80c128fe082c2d68735036e047c0a38b19001a2cb45d6896512c6307c58195e6965b5d94bb18b2d19352eb6a3f80c50d7a229a596d41705692c662cd872c9607505c6494a9b879e0f2c22848a98476189431f48a7914e30a416182bd1801229e4538adc8e6b0314a3f873518c1215654a964d17d11cd65ea8541018a02ec060859b28fe082c2d68855160622a439a8a9b03860e6c5ee875d0eca347a581cb030eda1da46c74b03ac222f7239ac5ad041651fc2cd80c1017603145ea85410eb64e6c25487350a7a148445481c307424fcc54d8bdd193a56fc3b28d0b17b633dc2a882b52d36326254dc76d0ed22a5e59682bd183922a600681e9193622a43b68769183922a635c8bdc90ab2154105859b06da070c0be81e903ce2f542a080c501760304a3f85ad001a326c454968917b922a6ba082c3056e25744ad8c93175921565ea853d0a821484062947f18de32e46658855198e229e58782bf153121565ea853d0a82031405d80c128fe229c454885510160efc0e68a9715422cb458c890312020ad463992fb18ea2c0a54bcbd50a7a150406280bb01820afc46a88d715362a8caf392fb18e631d454b4ccbad260afcb094cc7998e0afc54d8aa3066e1b1c3724cc78d722cb265cc2c3057a5b0a649c3b72a3a07e4649931c993b03245ea8541018a02ec060947f041616b40068c9b128625145498bdb2bce4bec0668c7517a1326ebb29763056a4bec1db82ad03f2324e11493f898df51fc0628bd50a822f7435c8c6e98eb082c2d684a901b25474a6d4c6fa8fe30a65e9971d1a052f562cd947f041616b42eb85d52a6a1cf43a287790912) (q (ReplayFast.packedGroup 6 0x35da69dce3d1ac210b421985c9010e16ac2d185a5144235cc3758d591a7636f46db8f7b09c2139479d957d1cad36de1e791ca9a7716ac2d28d61085a38f46b98d591a4e1bac5108433079e021c2d184f109ba13d469d8db71e5e472e2af84c3239538f66b085a50b5610b429e86b91ab137163ba935e9ac3172458a853d0b4e16946b08d431b2e16942d38da51b8a1acc6d34dc58b4a169c2d5947b1ad536e635c8da49b2f36e46d14d618b9214fc58a4d3b87c255f46e28e4d081a142c71e4b158b4e16a42d284891b2a2c546cb877b28892c562d385a9162a34ea2e4c5a70b52169424485c9240236542e38d3b1ac2365c58ac49b162935862d385a90b564c8c6b052018b5616a42d2858d085a358a6b7c61126ad35263e48b708b9317242218447240214f42d385a51c12039458f45c98a7a48046b785c91a92028c21d85a70b4a350c6c1841309ee1384966850b25d14b360f48489090a19e4709c5a70b4a384a2e4d2010b4e16942e492cd1a86104c6c184f709c24ba69778de2a59b48042d585a70b4a17246b581e10912142c24286791c27368c6a18db989362c7a6a4d2010b56169c2d28d490a7a35aa6a4cdb90a1612246a481f50eae12126a4d2011b72143c28583cf0b4e168c2d281f9013e14f45298d8309ee350c2d18405082638f46ee81032969351e6988d490d62351a6dcd2cd240235bc1e780870b56169c2d185a5088e4ba42708db91c2614f45298d6b236610c4975851f25fe011c6f180e1163d4bae289847b03f14ba62d385a50a7a360a966c611088e4b34270933b0f0a205499783dd007a37d2966ce4d06123a3a900c5ab0b4a16342c9842d1ab21af46ba51cbacd2181a8d9c6210daa181a6b7c4331add45363b986949adf16ac2d385a5085e35ac29d85991aae35b66b686b11add3c1e2788f829dab01349824e539cae13bc7c14d7189d213d4729464b807a204441283d8885716ac2d380930c9610aa421c2990c5d021e30b80869077055c72e4537831a4ae2260c5371b91128694e91b31b7d127e1fd96851bca142c6f14087893e021c26085ab0b4a3d04250884310764b32582c2872615210e988929d088e3c9a250c0871e82382473b92eb1cee13042f780e500760a242d585a50942210c3d095ab060a3b041798f071daa0404ad1483d8d7a3e5a24fc08709823d0473b8f3b0e2e16ac2d2868d04fa2c1424f48118b56169c8e54087898217bc043914d101e35c498888111bde372494e804325ba37846f1855727c20c246e24811902220f42d585a524014536304889f1bde372402193a49ae320544358d711bde37a42788dbe9ae3203c40d85ef0c1216ac2d4803726ae35c427584f109ee3e0c7bd8e572aee45347a94d718c1203a4974408789821824043880f0b6e0f5499784eb0a6f388c0ab8e94810f211404384e12675021e0439311253a17bc3048d7102ae4c9c1ea853710294c9e27584f1264d14de435885b0b52169429b8dbf264f3e0c7bb8e2b1eb935c604385ab0b4a35c4711932f102220f49664dbf8b4e16949934d71810e1a346b840878c123a8402193570b6e203c988881b1efe4e5404383091cb9021e6df85f30be216ac2d385a3008e040c0168087084a4e0c7b253958b5616a4029806307de3d5a9c1c0a3013e4cc29abc4e107b64ed499dc5a70b521a6425c52e98b561694250883f07a9130697484c11e42102c2068f331bb239dc184932982ae38e2423c5a70b521a6426e9329108e12e2994c5a70b4a1c5c26e858689834ba473b84c125d70c2471c44c1a5d24bac7978f411cee17b430493291bb200d42608e0926761f04182821b1e0e098c13882f31d825c4c76a533b8d32169c2d49311108a4a7425c8f2709ba111c79d44c1806a1a642d385a901c20a245b887c10f8e21143cf84c1001602c2994d33b1ced4bae9748e7725d63ccc20b8dd9265238e499dc2ff02aa3bca99ac09900594ca697483091ced4bae2f785eb26514ba62f985f10bde18242d184130822101497492eb1bca3d346dd8e952d4e018c02192dd1eee4cd41ee932f09e2394c9f08f83008e040c2ad802d01a64cc299ac0630be617c44079311253a3d741848e53008e040c218802ca5d717bc2f592eb1b92377402192dd1bc64ca6285840125f300749e852dd8b4e16a496e52eba5d64be473e52dd89c21a6496e88a4a5f30c2497c53278e2e161a97cc1571c794bae2f595910a164bac74785eb2b22142c18492ef82ae3932975c6090b4e16a4270869909721e1440a83dd265e010c0ab8e22a5d318242f585a70b523d5c7508def1f0a5644021850b1efe138434c83dd25bb4ed425c52cd8d1a127a95ec09501364c4a94ec5ab0b4e191c211526f80f61e5c421520181d212828e5c08f084947160c88588a3674c44433519b820600b28a6c05707dd35c62d585a51ae130d62cf8c34a27f191c214512f8c2a086a03fc53f00fd446e3b585c08fb3084c3ec4e87840e3a1a888c3b50da61d62318c6370c62181a868d2dd046140ce819830905e64342862cbed0d662faa833c6d90a3941862078898a0970d6ca7d5033a1620bd48ad4fe58d420b6a7f1cfe51fc6101c7f047fd82e61ff4a41501da03a291435c8a6ea03b1af43598a409f4f08d498f4f4b8d461a7c3ac4eeb8daa1d64351851e9c4f13748c84db389c246ca26fd10d2546) (ReplayFast.packedGroup 6 0x34c2043c6232b21012624485c9009207d48eb804903ea163404384890b9201240fa849f0ef61cf42d585d503ba15b41fb8d231ab6126c57d40878912172402481f508721cfc24f8087260a163400885d503be4f3428e443983ea01242d585a90872174c3bc96391acd174e24485c903ea475c024443983ea01242e485ab0b52122421c889d0d6222c42e985db0b1e07845298d689163227435881f5009216ac2d487751aed22762d585a91aaa127e0fa9639009110e60fa80490b9212243a091d68307060c01643f787ee13ac27484d71e76155c79743f79e6613842788f770aae3e0a0fac5c9010e16ac2d281f51a4e0fdc4c083e10872102c20b8ddc88733d342068de487ef188c2d285ab03ea349c2d48d630b92021c1ff801107ee04fc3688d730b4a16ac6938d59260a14cc7bb84e11e650fde1ff80112d0a172404384b3260a299424f84131e6507d602485c9010e168c2d28489146e0f4458a84c3113a2834699867d162e14541fb87090c0e10e4241931318a607d43ac8af311620aec6a548b18b46169445887771a9e1ac46a64b178cfa11fc242843903de419c303489d946e012458a84c307a217240438489113a2604982842d002e19f423f498193023ccc2028f4c9303102c2088f20913b01242168b1507ee28dc02484c307a2172404385ab0b4e26041f09305002e00bc02686070c822c5c20b8f5d1c2e3a5444e8f84962f16ac2d38de11b8237246f7889d88460a2444e49818912120c58a83f9146e145402484c507a217240438b2314ca2c5c98980d30b4a02144c0802c964712242418b1507f228dc28a8049098a0f442e480870b4a3ccc2098de5162e4c4c0698981005a01142294b178e8219e444a82390de52c5602485c90b52169469e842d16462c5c311959116292c5e2d485a51a7a01242168b17164716a42d284891b392c5e04386232832100251bc049085a28da58aca651e66104c6f24a65882e10446ec4a378b52169451b804925de1af46bd4a37809217242448a3714ca1d3c3a484792a92146a532c489009229940f78a5294cb12242e48a370092146c3a385cb14a710b498945cb83d211ec2b740498b92169c2d485a5091201242e58d951a862994529851b0e7e2c7c24d86951b4529962e58b1494a7169c2d285a9026e365251bc5190a2e07bc3a784848b97169c2d484890b9628dc6178d98946f16a42d38a531b6e172e52980490b92021c2448a370b9629946b683f70c7e0834aa54a65985a1b44b644a37946e172424480490a36077c2ed877b185a145c52980871646299251bc4890b9216ac2d3873f0e9e176c0f08a372626355a51bc5c90092122439f85db03be14641e686d90da21b5452980870b4e29945198a3694a712242e487750b32174a2e5c20d185a176c39f87410eea14746678a64809301242e485a70912172c2e9877914a5172e02485c9091238340248599162e021c2d184890e821d143bc85cb0ef62994083848509962c8e1fb863e962f17242d3848903c230b42ed8a538ef61dd46a38a53093636146d486b11b5529962d585a71ada355a529cb0b16461ac459240498b92021c2d585a70b5216942448d951ad6350c53283f907ee145458b81e103ea034c23d80d9163e31dc24d8da30092294c229804b008a551a529c5a50b4e294c2d48d9507a2168c01684c70206181c6c18d711162394c22985a1018a0acc6074049a60a169c2d285a91b2a013c0249546962f16ac2d385a51ad6122458a93130b52365453283f71a86294c1e885c9010e10bc3038e13162e18f46d24b178b4e16946c185a30d6214cc6d38dbb0ee63d2a58ac5a70b4a350c2d58d6b0cf2365a532c5a50b4e16ac6b585a91b2a0f442e4848914ca12143a794e894cb16942d38a530b5635ac2d48d950b92021c24481ef20ce14743a786d508fe28de21786068b93169c2d28b150b9216a46ca8a370d7214fc6d2470d88fe12043a781ef0a3d17268e58b150b92021c2d485a525d61c341e88d61162e36845328dc4962f472c2e48489162e164c9744b178b92472c58a92eb0e1a358433c85a90b4a142c58b8d3c9ac316a42d28489262611fc0f4850b28723682386d2eb23962c542e480870b4a1224977870d079a36bc9898d6103d22994382856e9b5f472c2e48b1525d6122496685a51b5e164c6a74daf8b9212248e58b1525d64b342d28daf0936164c5954daf8b92472c33c8b1525d6122496685a50b2636ba977c489259a16a42d285931b414bae35e8a369b3b11fc33c8b17962e126c6ce52e988fe12043a494c4a59b159c2b4874929a148060c49460a3972c5451b85a50b5616a46b1853f0d7235ca71ec5930acd36f62d385a51b0528de58a85a70b4a360c58a85ab0b4a356424480870b922c546de85a51c7a11fc1e68a371ac138f633c8b150b4a34cc6c4849b16193716261867c9b7b2c542d485a51af535deb1c8d68962b35dc29e8b150b1a169c2d48d990b3236de6bc86b11b352c5629e8b150b921224a69853d0b5616a46aa85ab0b52359c3588dc51ad135b62d585a71ad9358623f93130a160fdc0f487090add1c36adc847e8e131c2438686069a7719e498945c98b5616a469d8d61085a17246db8d670b4a358c6e28d690d6235526dbc5a90b4a16ac6b18d77891230ba69dcd61085a17242d58e3d1a7614ec6e28d5d0d7a)))) (q (q (ReplayFast.packedGroup 6 0x118697592cd08c23dbc49c92bf0c7a150c963c3cb07a24aca95fc72d07a236ec80e52b3a596138494f4a238e5a24e49748a5514ce288c523928d0d62298a946c3d11b75288e1e583cd07a212d494d92b3080a0f9496284ab14453dbe1e8852f0a6614945318dbb148d3cde0628b029273180c2f885ff079617e41e7893908ae031447f8957057a27b249cd2e907960f3c2b98457018a23ec4aa892f857a27a2230d2eb259a0f3c1e8893108c215fc2b989392b9a24ba230d2eb12624b344698499040a14bc1e683cf07a216f44388f37258e3dbc95f92c5255a118449191178cf211fa79bd2cd1e6e4bac49888d3040a14bc24c85bd10ee1e940158019079a0f4494692b309c6048c88b528d8956248c0668931093208141e583cf081257fc0764f37a5d624c496688d3040a14bc24c85bd10e20f2c1e683cf07a24a7c94d928d25263cdc23084ab1245118649885a5079a0f3c1e883e508c224ac984853f122624d44bf87670d921d1c44085670a9a24ba977c74712fd4bae3bd9466a5d305fca70527187960f3493492710812401a96dc8e7128a0acc4b852cd924e495e58189e111e6031415e894ea3af12ac23f51d381b21cba8e5c30522c5466e35184c8a2670cf4a59512784125472885c2092d8d436e25596e8a0d714d42978d049f235b4c68c434d8df20d327c5cdbb26e650527bed101061246227bbc305060e0bbc8554f73a9be596c156455f8eb2157c7aa483f907e128a7b1c24707460a5a7a6d5931d012d365a68f4d0d293d567a584ce9e9b12acb534f3fab4a115a79ec535066e5bf2796c39728353c96792832a9c6f11d471b4f258c561b74ac84f1fa6620702782d29509ee449a778c2010aee4952772c0a308753b4e329835b04c12d3633c8b4c9da3528cb5c4ec9a1720bcc86d4ebf8e7a1aa2759c5570b413a9655096a3182d3a76bae846a9d272a1c15b8b549ceb04349964e6da32646c427190b89cb35994a7f4e53893a1eba5eec209193a059a54bcbdd152e5c14b414e518726335271bc47b08a538ce26b923c9c3b13a48854e1389ee13ac8994e0789d613848504deb807a0f626f2c21700c60f3402293349bc30a049a647fb8bfa1fea6eed337238d375e33d80589b8b0a5c04c82909b834dcc99c4dbb826e1b4429f851a9b6f0334294942929ea31726d7c205285536ae1b6827904fd36a62ab83489b4b093c387836a8ff7092c969437b86f60b34a7787fb29b9368e02a807c9b3b11b4b744d9988da0ffa6cbc2f3060a0c248674d77844e0ab2687c6d31a1d06760b9838103390fe633c83f9090935ce96d93389ae308e492942a584e2183c14d868d054935b65b68b1d16cd35a627896709acf0a6cb2a4d618bfa133a6a5ce9307660ed418482f31ca253b47724d47a94a517269ec5b12929349e2268296999f1dec2578694869705cc1a54c7781fa048c0a3942098df011c8cd47378a6a1dac24b96988aab1704a578554869f1cdc1a74c2dac4e38924afc259013a257a544ca8115112c8e1a49308962f123433591d2962b18d431d860684db417c136906a85170a2c8274a0da47e495c27190ec8bbf177c94547d5842e31ba34ec6d3065109066e88b171bae015458a8e4b1da63cfc5068ebf0c921a743ea82631cea183c01a821b0f824c343e58241059a088258bc2391cea2c547258ed305ca3bc258aca0d278a1f52529c46d2d4d283673a8a0d1c0e294c06f8dd7162a0edc1d995a51e4a3cfc6e88b710f821f2c9888fb12a423c7c22d96a6962b294c15d8f3f141a381c3ea8263076e0eccad28f250c8e39d4532c60f1e722dc2529ca0d1c0e0edc1d995a51e4a1f541318f3f1cea2dc401d8a37acfa1f1a506ce751da23c140548e6c8fab0ecc79f87d52b06381c51b8a0d056e0edc12d85fd076a096401182e11da60a0c54882cd151d283679f87d52b06381c14183b517660ecc5e283b704b617f412c802305c2283251bc3b71e7e1f54ac18e0705060ed45cf83b304b617f412c802305c23b4c1668ba08fab3cfc1d983b5076e3afc34e826b17422e7c3ea94ed14191f561da83b7173e0ecc5d08e370faa28361668ed28fab0ecc1da83b72b0a3cb42728ba68f0f011cb3581a7266102360468e9c81df08443c3408d8faa02340778f3d0b5a16cc22595611ee526062d885b30b951f560778f3d011a112c3aa87430d2903be30a8043011a1f542d685b301de11042588f630d123e2c3e8c64707b71984719889081df260430a87d50fa102360468deb01de55ac79e40ef9c3a00ec3ea861504361f1c40b83dd09ee138472c95d51ef9023670e803b0faa083c2d885af146e184c5298f632bda3b24046821b0f821f1c40b8a651e7a0f0c50683db0efe138407784cb1ef92996af68ec9087a073c0708f7294a7184c70e808f00761f547524a378b6216cc02a80571d6528362d885b30812172c7aa49818b663dcc20284131eaa5a9c6f547d584fa3e2a2efc4e1256112fe07a84e50d3212fa2eec615082a1f42121c08d1302177c2ee87d50485260610d88630f82178c986824290c7218c10d48b18af222ca44ec57b298d1cce2bd950728a222ca283c7330e6212d42838553109f217c42745d39f220bcc7c745cb8c460fea0c3c5931ad5060e0c381828b934c1400893cc893f08240b24439972e126c54243f788fe172c98941f5ac72) (q (ReplayFast.packedGroup 6 0xac16e96f10a120bcc7f14509879a1024301830d00560b741799222896f0494502441f8ef251a21a8c03700863f320ccc611273105c63a3873d0de504b630e91da82533ec43c685b6824b0f2c1e8912c815b1d1c39340758c7a0adcb9f898c80e708143b780ad0b8621dc3d28875114624e431e807300ea5cfc5148125019a02a4076412587960f3c22b8a6f0b3e19fc49a407580e618f449c82050ede170c43b87a5024a04a407680a90ede170c43a8823079a0f4403a8a291366500c9848a4c80eb16d41e683d100ea0d444bf9746825319ec49c80c9019a35dc4cf407587960f3c22b857100ea29442cf84031255049631e8205079a0f4450a899b2612281c03ac3370a0101ce31e82050ede170c43a88a300e62854b9f8125133501ce038863d127208143b785c310e21fdc43a88a300ea01cc0b88e3d033204943b783c1079a0f444d9899f118e26a41a8812912d22692094c2050b8621c4417887510a2208c1f2850918e604b40949651083219bc3388611096e47821a8c6c1066e067a0ccc67b0c7a24e43b785b5005600641e683d12e7e28a44298a4d026e147c0cc93dd05520a440f08235073a048c2ce41999c7a296c11e824713a605dc37f835106da4fac2cf949882e318f43b78a6f024a5cfc4db41258c0600ac19c8227297e4fec12382de81e308143b780ad0b8621d445180f10c7a52a4537973f136e0ce4a67936e81e30adc4c8877301e104663b994a901e31a5431e8058815b122424c849323ae27fa007c0ab25c202ac4b888e701964b2c4fe83b111920f041e583cd079e0f443b9916513c21f642b8859f0b26166448d89e913da07f40ba85a713e203c422984ab13ba276445b887110ee21e4417878b0f4a11a4233812507ce0fa41f28421083e27942d893090a3e265c36087470e9e05c409389f90ece221437d854d023202b400786b50f7d04661e583d101da102484640f191ce4b2c4fe8019004e1f642cf89e10d1202a422680c723ae098c4ee89d9259627f42cc89ed13e2164c4f485a70b3e246c0ba81fd0ae24594055897101960ec446483c107960f3445b887110e621dc417878b27121e942348467033203b41f4842101e20464038800f15ce197a3ecc9e1259627f48b280ab12e2239c06583b107960f341e783d108c62c0c1bc845113d202a44f684890956169c102857313ba276493887d9123616f40ba91f310e20db4417878b293211a409283e52a1549c60559270a59b12ac8eb49f18912127424989f123ae2772938c0c525b513fe27f8552a3af0f341e791169fb304dc7ec5165815625c41e683cf0cd219b433989f123ae27728a9c4af185d44461e683cf0cf212b423f4fd9879a0f4429e851892ab0f3c1e8817502e625549008940937b0f3c1e889c12402282a4a2c9ab2612291a462c6c11101222646f930911ed1f7e3b385bb0a6a23aa3adc75b14c61dac535475b8eca1d9c53046e3818a0a5a356c913261224aa26fd16505d245da231c3cf07a2573220dc41b0b0a160c51c441b924e15fc49842c5848e0a52160c1370a3105c688886d1132e2794291812f271a16f2055c2c10d12239c49c89dd05320f2c1e7865b13da02ac22b80a913b2106c4a280c5123605c431e934882e31f641e783d10e2a05c42bb932682e3124c10280cd0b7a21dc3d280ed02e20b1433187e11111106e160865b13da0f3c1e580ab11ce24e44ee89d90fb2115c054802700320f4413180c7031a4ba44f4841b13fa27842308573036e118c26f913509c64b3a231c2630926081406680270bfe16f443b87a501da0a0413e826b00e249c41cd825f22a5106e31e86e282e30f2c1e692bb08124a8a055c0ab058218f42cf9348815715c449c89dd11ce0b0432d89ed0926081448d80ab26de52a43ad89fd26161702055c57111ce113423180df0582196c4f689d90fb2239c102893913ba124c48d88b710ea208c2b8844d08c602b405586ad04c61a2406688c905320f041e683d10c7a0b144fc87df0ece106ca0183e913ca1dfc9848171132e0ebc093932a916f15c42de87d98a5e2782231c9d90d5a239c160865b13da098c49c89dd09261a2406682990c7a27e43b39301058a1f9c44884630cc61b8e38a934888c70f2c1e684628d5b246c49c89dd11ce0b0432d89ed092608140668027079600641e683cf07a2251406380af13b218f44fc87672602170443993891fb226f490089e92c620a04231c4632125196e3bd946a86f312bc54d42c1918a0f2c1e782c108ae166496642c1918a239c37189f10582251449c89dd019a02a406292cb13fa54e44de891b13b224e44ee89f113c235940b983ad0b560f341e883790236065c3d6882f0f1650a409289e50a7614620cec6f9075a1d7c3358495019a16ac2c2819d116e1eb432d87f7105e22043569483287a58dc30d87d8918b27c4473893913ba12544f6820525d6246c99a88c513fa5224985c8732712160c1e583cf07a24c2c22948c593e21dac49c89dd092a0f2c1e7845108a615c42c980a913d227840ba811b11894cd649c84b0a64f57344f4530b815206744de920113d20e4cb1852eb93e20b044a280c507960f3c22b859f259b27f4965c6bd13c14afe1068cf68e3f0e0438f46e383fa1b8c48d4e3d879e0f443828e3c92731a1449c485387ca5174294885292730f341e780d9090d) (ReplayFast.packedGroup 6 0x166c2c68a17140a153426993ed0a4e05d44328a15282a30bc4cd84a9075e04bc47589ff03fa03343dd43c18782106e20d8a471462281c2998a4d185e12bc52588f705860aec284441b946214bc50343278f660a72173c3c108360b9c4958a310b3613fa173c41b05ce153c2f385e10bbe12dc27583268bcf1794291859f124d17962cf89308bc3299c2918a448bbf0e1c007454f8b3615364938525123d134e51a85251415106e20d84d30a4e14b450244d388360f042694509815625ea269c9b9140d106e1e082e70a12106c518818d09a6153c00744d380560f2c00c84d30a9a048c879454f871a1664528441b8a12106c0078389071a0dcc2a789c7129e54e452245b7927225da2a7c38d0a4a166450b441b8a120b9c0c684b70a9a00ac00c8a410246106a2a6c02b00320f442a74509831a0f04173802b00320f44284854d096e0c9c2a7c4d309aa048c87d454d870a003a284ca3109ff3dbc50344d387960f4426c84ed24c912de1e583cd07a2499427e925e884f169c0ed87b9110a217c27f43c18a420fa2173c52107d20b9c301802b0cde28c42698a41084e0b7419e83c0884f109c18484b688371484301802b079a083489982dd140a106c203889889a70b9c4dc8a04896f0f341e8916109fa4572213c3cd07a2436427e90d288370f2c1e683d1243613f490b43e9879a0f4416043c18a420f341e89309026a28c40b3820d064f28e42948a0485cf00ac1e5801907a259b4a0842e383da1d62112ce07211d03ee17980fb22ea008417a867e81f70f2c1e783d105c60b9c17291852172464c8d291b109a619bc8db878d01f6209c8dc41dd8da60c9a08ac17d06c502d625b81dd044a02d41e0811507d24cf411c8020822b00841e6840502290fa66b88020878302d401083c1047245d21e0c0b500420f3c1e08239249d0f0604782250c2a0f0401e8021225e1f043e387cb0f3e205c058967107d2055409243e9804202d411b91c708363ec21e0c0b500420f3408ac239249102d62a685090b6e153c2f08509044a010c10d87c10f8e1e7c40b85e1044a0f7498885e70bca08940ee8571096e0f041e683d10d324ac420292c3089a42840478427085202d405883e902ea1bec2a981fd0efe219408a94048a1308940ee83cf234a49d430a804304361f1c40b83dd0cde14222dbc5b70a9a08940ee84b70782153c10786150086086c3e087c7262221fc3cf88170ce20f2c1e683d107ba1ad420285de8d6b0f441ee86b5089a138496146b587a2381a338c22503ba15c425b83cd07a2023c05a80b10852109c0fe848f01ba05d41f3867108d24ac4418958b1069153e11281dd096e0f348ce84052356153c38c844d20b61ad48dc471989a6461235ac03d07ba564c40c87a101f2197e161800e8b6f191c17f91b888370adc00742258796464c18482ff0e3107761e583cf07a2089420d92912532151c0ee83d10796118e26e92988837089427883d108363a348d8441b879e106c74691a4883708942a381dd879e0f4451a846329c24ba42b38a4503ba1cf42eb841a844b46dc1e5929f008618541e692b70042009c2ff8239046e086c92d91d90f82016c30e88630f960a64bd8822504c20c3c91483530a9a49fa25bc6b50cbe00842db8155096d16de17f860300560f2c1e7879b247e0b7c2db834106a6203c986878a8f370bcc905478ba49e4edc8f146b58cbe1ad401082ff061248cc0aa90fc8e3300841e5923f02aa442235ac3050cbd19fe0aa90b88cbf19fc35a9185079e46941e591930cbe46e235ad1850796464c0108041217205542a691748cff2814269c02b079600641e884d31cda048c0dd91b68cdf00ac00c966c8a9f18348dc4509879e0f4496084e3223d090e01d8242804300841e592a10a1209f48c9450987960f3c01092910a1217e495086470be218fc344901323260f6e01a860f07b514261e580212326180c0158509247e0cec16e97ae8a130f2c0109193005600642a692670a12423c9b5832f02d114261e58021202600d41e6928b00ae0f3c948827b01be023c058879b0f2201da1a8c0350c3a218a010c00f0a1200843df89492dde461433f866e804314241e6802106a21854b77878b057a3e7cb5b909486a314241e68fcd233a416c02b80df2f1646e2010c509004226f41b683cf07a21efc4a496ef018a3f348d291b111d6247c2a78350804314240158021004e006435a891f0e3203144a387bf857a23aa38cc5090d6a247c1a080270bfe1c642b892e914161e34b77878b04c6099412f90688f1b0f3c1e891a50a8e46c238cc5090d6a247c38c91b7214a1e2e13d96ee8e330f2c1e881bb225a281235ac3410e323f3428496ef04c61ad238cc17306da14241a888ea8d6b14240158021004e17fc00c894704be4e8a1a8c50903fe0d441e782bd058603a406f96ef142646948dc91ab095e191c99f8a0f0ec247d233fc00f2c8a5b3c1c3836f142e527c4e0466f8a1223aa32fc6470e324cfa2a6c3b9001d142628483cd07965bc41a8854d0cbe10247e9812d0f961f04897827d251d197e2a6866f0cbe08ea337c3cd079e4a941e596f10c2a0d442f885f90c7e1a24947827d0c8e3ce4897465f87960f34b78860300560bcc911833b05b9153611a83cb079a5bc42a6840905fe49222a6c3cb079a5bc417f8ff48a130f341e58603061a))) (q (ReplayFast.packedGroup 6 0x3ec007833f241500861738021001e00641e583cd0de23fac1de8fec883724e45134403851a412a1f4c00f07960f3491c841324890ef62028ff0867b1f6c7fc4277803218f413b8019046e343a13bc019282a0cf41e683d12612180c01583cf14260ef413b920105bd0ef600783cb079a0f44923923d08123fca1ddc44d037d0496106859919ed02ae2c091fc801f003c00c80ab0c7a0064173841b04c6150405a40ab880624e41de83bb015600641e880f12ac2049432f8a271b7632e41f44125927202acab0801905ce0f4447788ff120636ec65c8b2111ee049446f441b8836235c15f89028837197c15e895c8807006431e898887d30b9c4d78a611a8e292a092d4b128b903c631e801881570064475865f00e718f450940278da60caa00cc0f105ce0f341e88019004e02d42a19309203a02ac2cf8f3709f22502013c0270bbe23aa013c263031a03c480e80ab00e60b9c1e583cf0b3e1144244802708c20e6c4e6800f066e3f52013c0f1203a009c2ff84b11272134c2db40198032234c2f080f105ce407405589170e0e0f341e880b5121625fc1cc873f0e4d006607882e7004e00640928543016a098c06390a6824b359409283cd07a204dc28f87470e9e1cfc27d86950ae21224201800f01e2407430185f10bfe17e4393836d07d2253c4ab895508350fa603980f105ce16ecb7e82bd066a0fa22ddc2bd11fd100e80e800f27de03c480e80ab00e60b9c1cc8403139904961e683d1026e147c3a3873f0e4a4072078d01d024a03c2162c0c5058916de05589d112da0aec471454d81d2230a27fc7670b7513e6301802b05ba2d4a269c25d2935106e039836d28150f061bc884f116102ae80e8e3d015504962578d648157359405584af01e30f2c1e7859908a102ae03982e7024a02ac52a8767078202d447d820501e212242e188751146106c00740f194aa1c5400782e701e223ea20dc07314aa1d9c17383cd07a2150c984973f13510f0649788fa8157049400780ab078223fc1a0807305ce0f2c1e683cf07a2080c20d84570bca0af41b980b50a864c24bb089aa883723fc1018a0f147201cc20d844d09a6288c1b685e689a723fc1018073083613fc2f343c180e602ac20d86ff0b4e1dcc1a083ad07960f3c22884530ae2167c054800f0ed2134c3d69447110102ae05583c105ce01cc49385770806003a1e0c59f24ad02ae1a080270bfe0f2c1e683cf07a215cc055859f08ae031412f83c127e625fa1e0c2e7016a47fc8db827125a102ae2b98073184e1d9c96686ff0b4e0eb417383cd07a213e41e0892312564c2448997bf0156243c339888110e216ec245891e89f315cc03982e7040216dc2a6412580e60f341e88125147e298452c8c270ae6292c98489af001e0b9c19a937f06e20dcc4ae8c351265049609284f88b6f21cc9c491fc89f3003c16188fa824b049403986b914710de625a9344824b1d6c09286ff0b4e0eb403983cd079e0f444798c270ae623dc1f486c906f2220443887df0912124438688ee86f319ac33688ef1272236a092c6ff0b4e0eb403982e7040a127462e887106f21b1cb17812486f30b9c62e88710b4e01cc1e683d10d7228c498489a30d920496440866b0cda16dc50d4075a1221384851407380e629ac3438c9b015501ce52080731c7a1af4537407387960f3c03a8451259a28a409280ab131a19cc1d88a5b00e629bc37b837914c61d8403a8a410ae60b9c96385a5079a0f4424485bb12fe23144384125824a258415e8906824b0de45318a4114b615cc173941310e64e240398a6f00ea0f2c1e784570152031449a838d2c6101ce03a837914c6290452d8573259a28a417386030be217fc1e585f9079e1c542288457091202a448380cd040a16f443a887711461e9407680710042003c15e807280eb296c27c859f024901ce4ac890706f2298c3b782e7079a0f442a19309136601cc03a4125926a05d41bc8a63040229042b992cd14520b9c33f812502361ab43d6938910ba21cc9fa85bd0e62227443d845d0cdd1ab63b983cd07a2066c1b692ef0e4d19fe0158019024513e627c8a6e8ce308240df44f98d7a29021bccd6506f216642c68a5b1fb213e4526466f87960f34270910289f33594a3f8935148229bc2c284af222228a41e583cd07a212d49f68861109613e43378a1507ca13dc944466f879a0f3c1e8911d224a117488944f99aca12bc8888a290ef6290417383cd07a2044427c820d0bb628540ab83e52552104c80d45e785ce003c19b960a8bc30af400745df8bbe0acc4b945df857a02aa2a7c8eb092612744ff92cd142515363b3963c8a130e1c19b880c883f19ccbad441b879a0f4436386c912890fa61e683d111110f061e683d10d8e1b2435642e78a420fa41e0852105ce142420f8a390a9a106a284c50908350f061e0841a8a9b149450745098a1228542938a048a1314b463144ff8f6224c2269c9312916273225bc4eb1c65109e10481bf03ce059a1e0c5290a462812173c42705ce0f0427d863d2f2d109e21382e7078229842948a12884f0b9c21384b7130a0aec47f44b785ce109c05582c311fd109e1e0865f0a5223aa173c3c105ce166416584b70a4a14b42b88a41148a166c2c69415185e153426989a3095e12a40ba86f7075e04bc4798a3f143607f43af80cd0cd6109a25bc5a90b32) (q (ReplayFast.packedGroup 6 0xa6c09f4115868a066c1318219042e0e2c1ca81db022a24621a2c19b027e0ac44fd43138dea1bdc37c977283372b240cd813f06230adc46a42bf827e085410b9147053644ea0cdc13f033618f44f782bb11c9088e10c8215033b0cec0ee419b93f61acc4fa4177a37a44ec13891cc80ff04dc03f413f833605dc09f819d078212c20cec19b062606741b8834509260f04480419d8626066c0ce8219042a085caad9377054e1d3c3348749120203240f4822306d61dac4728311057e2352188c8e5040e238446e85a5068e0c441bc890906623a1c2bf88f086f30e7446883311d0e16044784311875e086410a82172426479c18891c8868f0db41e88378833b066c0ce955b0e9e088c4ca819b2ab6085410b9377033a0c4c4f782190e920a9c0f4836b13760d1c20d832f067e27d439b89d68837085c10a82a703de556c3a487550e824ddc0bb83b70be608ecb5389d7178e214c03f89e2868f05dc4ed419d8626066c1a382c30682085c1a283c108360db4148819c883703341028177042a085caad82a70e9e19a43a481e903de088c4d6841b065e0cd411d8a692d4e01fc50888531491106e3b783ab101a3a1cb7e88090ae2148441b846908ce0f8c20e851d0ada292452b86cb025e15221a3c19b0586086410a82172ab64ddc15387492eea273a1a2c177042a085c9bb8a24862704fc0cd83c114be23f416189ea86230d141a3831106264e021e0c215042e4dda1bfcd2d073d0dc609f819b02ee0dfc1b888fc86ff04fc0cd8177093a1254510437991ca23841b988d086e3124447641db928627ec1bf89ba833b256c4f78371139d05de06c86850fa904fe21a819b2ab6085c10a82a703c207a43a4874129be181401480250c0204fc21d858d0ad6175c29e93d0827f066caad821529be085c9bb82a7019207843a7822303de07a43a487410c0a00a400f813f0bae15b429084cf083605dc476890111ba23d458b88e882ef066caad8741042e085415381e1027e176400f94df0e9207a4b4085d70a4215b4064874f044608641b5866902ee16a40ce81fd03b6267450c89c3143e0ebc365812f02e615ec37f85072701076e3028029099e076c4d389a1133215ec58c41db8aa21b2c5048a03137e0de42bd884f1165067649089110aa224720bbc19b2ab60854a6f8217054e04fc3a481e9003e07bc30280290ada133c20d819b042a085c9bb8a490586278a09fc19b2ab60854a6f821726ee0a9c06481e10e9e088c10c81e90e920dac0f787410cd21814014801f004a005c2b8813f0a421714a20858d099e106c27c854f09a602a4063826305220db40bb8a2f149e27244668929033a29220bbc19b2ab6085410b9377054e1d3c111821903d21d241b5866902ee272c281891482ef098c2d5819b2ab6085410b9377054e03243a782230cd20eb40bb893714da26d452e81fd02e6076c365812f0dfe1a2c9c04177875a16ac0cd955b0e9e088c10b8215054e032433493770df20f045198a3d124a26840bb875f03fa535a1e0c19b2ab61d3c1118215042e4ddc1e088cf125a295c0cec1fd03390f0645983c102ee219448887b52aa1153e48488dd11c223e447883c111e913e6515899d143228744e183c1143d134e26984f9122224544968925078224da27cc4f91396140e4c989c5139e27541d786cb0ebe3eca0edc1fd03b6290c3998a5c83b705cc1d681fd0b561be43af871f116a22bc41b81db1102140cb1b44f9842e09a4bcc895312c624f44a683c18d960f02269ca2f0d7a293a20dc74f2dc904fe2ed844d0c0a00a42f986010bf6085c2c682692f32133c09f975f11aa24f44a6894b12a214942a843e984ca5e021e6d52323110d3e10b85968337066c49d896f057a23620cdc21705225e640cd898f01520f3448683cf12d605cc1b6896f03fe0d3c40487b30836065a1a7c3e9069e0db44b783cd121a07fcbd9863d1315066e1e687150335118631e8dd68337263c48683a3033600ac4be43cd87a20e741e6441b823625d21e7c219042e0e64a00419b92de07fc1e7880910021ecc40387f107d20e3410a81750afa1bdc359819b0aa6262c17a84b31a1e36ec4b394dd12f10fa64b78215066e0cc44c58d0f12cd0f460628b30879f25bc1c38219042a22ac197833127f6259a1a7c98712de0b0c46c4319869e0c621e6c98f0d7a25d2015c18900550f2e3b396ac877b142ca5e427786ce0d8c329961881f74aac13b80fb0822101c80c42e7801e1c2c387863084ef03ec805840b201d03ee2078417082a4a1a078c4eb09ae4a6a05ac57b0b0a16046d34073840207fc0fe8ae28057086410b871106d5008600781ef01a6035c0b58c6f02cd00661c383851721003e00794fd00e5003e00c82e7016a00ac007854100e6125c13b400f81e200ac17380b501f60084007815702c2554a13bc49b11fd03ee007801907961bc41f48409247500ae13b80fb077a180c01583d1079e480416f85450ae201cc007801905ce281c4de858d141e153c57e88750fe248aca0a899a877b0b9c05a80190a82283c13b80f105ce02d45038a0b140a12d42a7800f00320f44378925084ef4a3400c40fb953603c617380b5003215040398689096224e4970407381e201cc07d827700320f444d789031b7615045258a6110a6106c970407380e6006207dc2770c0600ac16e801905ce) (ReplayFast.packedGroup 6 0xc7c0ac85fb1d2d20be2d885ad1af616cc6ac81f30ea20cac10e8d3307ca3aa23dac5ad0ea20cc4656969b18ce0adc586472b8ae207940f685af038a031439587b5105e20c441acc050aea2ff2418c57f0ae63052417c1ed0ae207940e281c30e5620bc3da8831106a15fc2b985af0706345241ac1ed0ae207940e281c30e5620bc3da8831106a15d41c18d06906b16bc1c88d86906357542d78f111e1e112c2208f091e1a3c7426d85472be91ed641781ed0ae207940e280c50b5a16bc41884b5106a3c3c22584411e121ed478644b58b5a16c42d78c09181e12d45ff48358e5620c41c8882a906320bc395857103ca07b40e195d5038a03142d68f111ed620d422584411e623d9c38e84f11b1920be395857103ca07b40e195d5038a03142d68823105e3c4441a883117fe0e446c648358b5a16bc60783911b4d20c62d685b30af235d49798b2a905f1cac41185ad0b6216bc2d9882f1ad658346b1482f8e56208c2d6882f161a123c699482f904620ac2d685af0b6615e457f482b8b5a16c42d78da11b4e12d46c648238b66208c2b985751abe124c58948238b5e16cc3df84932c2d1efe585857f16491cae2b8874b0e861caa3dac54709b6360a3b0c6cb06620b340e883be8d773a142a38e908d5f3a5cb038e248ce75074915461babaa578c61645fb85e63b9a2edc3091d21166eb138e2505e638ba2aac59b2a7d10868b3830921bd0c4e824830920bd0c4624984951b110afea0c83fe844703d427184bc82771ed409d851880570c4431e8313005604fc10c821504460a6c89c82f3238100ae09f802b13ea0adc482402b8aaa108408a836d057e2394474802b11fa081c29a9760805700ac1888219003e17ec256820d2a9614f40ac816108025d4215fc55508420c44189802b027e0afc15b89d6857f1b2427382bf02ee27aa2aac219042a0ce49fd442191ba04fc15b899486270c4410c8215065e18f49fd842106260cdc4ca4421861a0ccc18943cfa09e0bcc83643b18612433218ac7052e3d0c4e4d8833113e90ac636886f28447086410b91dd05e645120bbc4ad0225045e2be87be82271dec991402b8056044c08b89d7091e276a08bc2bf0227044c48486bd11e1044e01588ed022623f424588e882275a7c01540ef9c4220acac7402b827e208c0bb83150562044c01582b713d500ae08b82bf040a169409f80cb022a0db41d888cb13b626ec339802b079e279c4fd81750aee52243b0831301de4e8208bc13f056e2462089c223056103be4fb88710aaa3bc432388810d761abc2ed8421022e044c30d80ee862b05dc411813f05620adc48c89eb02e60ac4188813f056e04541b6863d13ea502c4ef42b182ee208c08a836d027e007c2fd88d111da23f410088e50ede0ffc4748f3d068e241403f88f4844704fc15982b082ef0c444118115027e05dc11182b712860e744fd86b30c7a27d2111c177022a23f447288d5072e0e7447089090df20c5446e82230d66241218ac11506da04fc19882cd062a2032411c311086a208a413c461199d208e10c8823095e457a411c029002e048a040c1eb03c602023fdc60102c901ae03596568fbf1ccc0e047db814a195412e47d98412070a3eac2f522b1035e06b802c8f7f05d49d497352e6d1ef624196e88aab05d410085548f7709f4b7747b984f6037c01a8a3716e11ed628b94eb0daa0b721f8c7bd07e11ec681a92a108264b221aec35d07451eb6aa0844724011e966b996e90d85189e3138bee801f003c5ee478d801e538a3c5c00f0ff51dfe0078c6e8eb7003c58a4709801e1c2239ec00f2365060e00781828e6f003c63a4733801e5272398c00f18651c7e0078d208e33003c64e470d801e519237dc00f10ad1976007865c8ddb003ca50467d801e19f235bc00f2cb91ad600794ca8d5b003caa7468b801e51f2343c00f26f919fe00793c28cdf003ca5a466d801e4ff2334c00f25a5197e00786ec8c63003c9c84607801e4e12301c00f25f9180600792fa8bff003c97f402d801e00b22fcc00f0c0d0c6640388030fe21fdc18c45f3801e0edcb32938f29fd17c634695928bcf1c5c33145e585420a4c35b45e184f609f484945dfa6a2198c38b92928bb7086410a8309226d066e0cd845285c707ac17140ab840202aa078c4e901e10b3e1cc948c824f049c16745bb81aa20e21a7c605069d001613880048b6f1dbc5a343f981ae0fe22a9c67b1aed154638296b08a9f18446b444038132100a2a4c0491c8d141e0248f2a8a0701247b844f980923b7a269c0491df511f60248e8888d30124708446780923dd220fc0491eb1106e0248f6887a301247b643c1801e0a6409f941686f3080492a4371866e11f21a7c6d72f390d1e294841e800b183c0024345875e540a11fc36f1639076e3b4973e833711642ca843a822b085c0cd813f022a076c11f8344862304fc18882b7057627ba188cc2b027d045610c8217022a500409f88e115920acc49f419b83360dbc0cd8219042e0454a00813f056e23820cdc19b0432085c08a940113760ddc1e88942857f0adc09f419b9592066c188826704ca0afa188c8d5027e0ac615b89428337066c0edc13f15920c444a1419b84c6085c0128017018e09d41a7821715be45520bbc13f05620acc4724115842e04540cd821502ee04540cd821703b60d16bc0914683b7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfc61e480790b3607b40468ee71d2e12f472a81bb020255ec0918f871c32004402782890ec23d3c395861a879307dc2d183c902aa39521e4c5db0b4607dc2d986af0a4e38941e4869909ae083c30996a7046a38fc714805b0c3a0fc471d853900865b8ca9443f18b665a9c71f81ed011a11242218e5f1c923914323840b08ba0fc2357c15503ed176e0fb81550b4639542d9852709fa5a9c71f45a38ea216cc2ed84bd2d4e168c27e83091cfd168e3a885db09b216c469785398b6216b46bd85b31aaa01e41b686bb03da122c7438cfc897b0c2474b431f85125bba093c4d501ef1054aaf407983ee01e47398309105e38d2045c0351b4501e63e983050dc239e41838e2503ee20e4045880f103601e411a8e62811707dc5cd884e80f30c1418388390fa61b8473c85b300f25a9c73f84070d2d01e61828dcb0fa60c143708e79006e13841838e250b3639ac0808db50d321d440fb86bb03da02342d685b10b4655ec6fd86af173610544078819102a206c422879710b6215cb028e630eaa015c29c831f145a32a425e83ef1af6022c03c86c901ee049c06682052b69215e34b885e8dc30c141838e2503ee1aec0f6808d089e055435784d70dc11f4e3a88e91060a3c423a8c4b32baa149a0fbc6bb03ee3bbc1828e6e83ef1aec2cd8ecf03da023473783091c6204040dd875103ee3bd23a8c6bb1e061d4475d81ed011a39bc1848e31037616bc2d8859b1d9e4e7477e84e110ae380c14987d306820e7a42bc6bb1cde166c76783091c6204040f6957b01191d4635d8e6f061238c42cd8ecf06a61d440f994ed065657b477c81ed011a06ec1cf828d1c063c0c3dc82371ba50e9e1a983a68b370bd4165859b0d760bcc73782f310722174aea8e9109ae05546e586e110ae39e242fc9811cfd1b866e58dfb03da02342d98449088626047458e851cfe0384370485d83da02340aa885d089e39e242ecdcb2baa3a4426b8857882a00dc5cd880f103221143cb95711b465812427c1551b9520e635d86ae905f05647898e7302aa3c746ea860f04fa00d410d87c7046a1e54755805500fa103c4c08f0a8eab3a4427e96048d7707b40468839109e57543aa810105fe3a44b0282fb1ce606ec41781570246372c017804f00ae39e435d807d09c2550a417c84f03da023417f82fb1ce606ec3aa8101065e07cc0f2882e8eab0ba43aa48399072213e17f83011c4920e6197875103e60874195957d05fe0ba40f6808d2baa3a447358e7905f60404a7684e11ce655ec1a083531bf6399c3e98ea2905f048c023816a90570ff46ef4823a622211445d480d88121ed601b95b084e309c471047618b6216cc1fe475585fe39aa3a5c27d07b51cae3958de708123cd23a1c2f31b9d1cae20784071bb51346268843a8d7758146e584091cf11a5e27e93748c375bbc79a45278b5e16c42cd939d0bb6393a291c5b10b5e3bb49ce8f80896b094c1cf431186223562196cedd1dc2117476c41f7809e048a0f6c1ed0ae21d2c3a1872483db07b419681f72bdd0cb62d685af016a0cb42b9857917310cb62d785ad016a2e542bf8b9283ef07b42d685af03ee2e2c5c641f78b5a16bc2c1857d1b0507b629381ed096a0c2474241ed896a0c242b881ed03ca0cb40e087430e961c9422085231d16208c0fb85ad0e55149e34b861b0d2e148c20e81f70d76149a395cb0d057a340234bc30909691a3e31e84b08a4f16bc58582bd19fd12d619685271c9e12d42b8874b0e8616bc3478e450a8e397c39295f48d1f0cb425a857103da07940e0874b0e8616b42208e5f0e4a392438b88231b19149e19695e30b3512d619684b48a470cb427a84b589ba13c472795f11c750dee2968d7a868f1a5c34c869b27be3b8a196c1f70e5606dc196857104d257b4ab78456865b15c430b84572bda09a20fbc37b03ee0d1c2bc832d0ae21d2c3a185ad03ca07b40e080c50e4a306a1bdc32d03ee1cac2d687512baa148c1ce84b517b2149c77e8331066e2ef41bd8c188a4f16b42d88c090a4e306437884e91ef1149e293868e8a4757540fb83470af20cb441585231dfa13a4347c1591ef1148e2d68d1b0ea20cc419b8cc11b620deeb4d863d15850d1e19681f70e5616b42d78c0f073a16bc2d686bd1b4d0cb60fb872b0b5e15fc2b98347065a34541ce8bd6868f16c42d78d9b073a301a196c1f70a4615cc395836d065a0e742d785b317e20d1c3478be4868f16bc2d98bf10ede081c3a8833117765a6c5d4834717c90cb60fb85230ae615fc395836d0b5e208cb7e832f0f7e0cb41988cba865b16bc3aa875129820adc63c41f78e5615c42d685b103ca16bc0fb8d8317fa35e4a79839d19b233fc6c382072aca32ac2d685af1b0616c46bc85b31aae1d449b1876f040e089c63283471a6107de395836d0ae216b42d881e503da1d441bd87b503ee30146c080c529e6070466f8d070dfe081c3b7876119660cb419b8d932d3617ee31e82b8865b341c2d88d810ede1bfc1038761196607cc3a8880d10061fdc9bd82cb06520cb4a0a85fb0a56364a0fbc5ad0e560dec3da836d03ee16c41cd839d17922fec5e986ff040e1dbc3b08bb915320b0c15b8c010aa62e9a3dacbff073a36321bdc5710b5a16c40f2857517fe35eca798cdb1a021ed41bd8cad107208d4417484b9dc613f476c48398b5a1acc6878d8a8bf7) (ReplayFast.packedGroup 6 0x17c3ec823b120609fc04c82592c323f0c3d196d9056a4604225869322f6128c20a8409230a24248be42b5882610348bd82b522f9240e13e827b21124024131809904b258643d196d9120649ec225869324d6128c20a8409250249cc484c5112979240e209840d24d649cc15ac04d00da0ad23ecc26307d2017c48487a32db22434b0c80990bea0964a7f817d1206112c22684ab22f65a148be8407230a055c3ec490384c60fa4486809904b253fc0be8277008a1e8c48596190bda18f4484805f120604548c08027121e020c0ab8209005a42bc0e1810d2296113c8c182bd056645ec2718c40921f5b64484805f230a1044ab5917a921b09fc484c26307d2017c481827d0f465b6448496190bea243c22584ab24d65a1493984072502055c486490f84fa49ec48792732ad61014935490f84c60264a7f827d022a018c345890d85fa4402485c04500c20ad2484c05f27a50ad6b0c80990bea0ad412c43e980be0f341f4805f84f2099c140805f22a9148e2918230877305740a581f8856b0454016823103020b4413b405f84c636ac04c961904b20ad414082791d3e240c48494ff008a05f413b820904c609640be83b9022a017c478802d0202452c0e182b30b3e5a3a484c2631b56026412c96190bea0a0413c8e9f1206045411d89091216031c300817d27b620ac345490b8022012c4b282309213098c6d58099050209e474f81df03c2149c17c90bc856b18f415a4903920609e41409178920f1ccc0fc4905820200b2481d16904fa48da480c02d0d1603040e048ff8ee223f6303872491f71c2446648f98056031c47bc601269523d655f8af7066a2b62479c5fd05b523c61688257005923be1998c9691cb2a4c54783351545124e24988e48ad7060c2b548ed85521e8a2b3c7090acd009e01586030656009c475c73f0e9e1a52474c131021d1ea6b1287a8804f04d4013832b0c4218fa473c29306b20a5a249c8e709262f82473d759091e2fca472d63f153d238e3a6856c8927124c5f347d18c1e1f42001d3110f9244fc001821a91a7098c13488d3278d12ee13d88e280174c44422913f001612ea471c0e507db00ec1f688dc91c317fc28c48df8d1a179a46ec03b01f1236e144864714c9068632381a091b3028c04f85b291af4d8c39f86d70bf219d633a869491ab46ac179922691a75504af548d1861243e2467c5ad05b915962b288cd8ca210ea2b1c56305c5232e38e8662919350fc56c41fb893207ea463c7090ad9231632383c70c161a649aa935085cf0ecc17383469187117466348bb830a00b245bc3470e4a0ecc1d148b586123b22459d04f22ee064485648b1830a22be0c0802c913b104c3dd4893806255fa444c4970b6d22160f0946c876b0ed409a81f890ff59cc1b2487b867652fa43bc0d30961219619f8541041a04d4add8d0e90c30edc09b82090cde47ac0b180850e651f566cb87d5215d217e39e970890bb4fa4229485b84a20614a4282aa90af0d4c9b9484f8eea163c2eb484b8a2a15642ad834700d65a0241cc7750b32175a296c5ab075e14b409795fb28b520ce106813718e120be1e082ae905701a403281f8903f0434353950884471a6411147eb8c22507a3e9c5db0f0f068c0fc47618da25d321f5c3eb09ba13c48834759814207e23aac33f02d11d4615097aa80f31a4c1a3406b80f201aa313c0790c4d1d0e03c8fe48be701e42f9472b80f23b4238cc0791e3d157e03c855e8dd301e47aa46e180f2449a007c079001d1afe03c8c768ccf01e433346bb80f2570a357c07912bd1a8603c87868a0b01e4282469780f23baa343c0792c8119be03c87188cbf01e4a51462d80f23d2a30dc07921a1176e03c966a8b6701e499845b180f259a22d7c07926cd16b603c86a08b4701e4a8e459b80f21a1a083c079020d14e603c866e80bf01e402f452780f24d0a291c0790c5913f603c86e8897b01e432f44a380f24de21f9c07926650fc603c9316879301e498a40fd80f203f21a3c0790eb107e603c81f8865b1c7c3794327881a117402b926f094507de03c806b07fd07ce346874a83db0e3474341e5a6c24d42093c5291afd02360ba8ef080f301e40fb85ad0b621bc42a1407980f207b404681f303ca0f240b281bb07e207dc0938327065a0404091801107e612f42758346897b16c42d9841510550fce3b08f22868f1d8411a8ddf2a8a3aba196c3f107921d442cd8e6b1dc61d0c76b8ea709ae1054aa2432780f207b404681bb0b36013c091810113023b62093c07903da02340f981e5079205940dd83f10ea2166c2d885b307c60c9c0938443009e112409181011dc6212c19684d71aa90c9e03c81ed011a06ec088875106da166c35d85ad0b6216bc748830b09ae13f43f58d791af60c9c5c441278e5601e40f6808d03e607940b281bb0222049c1f185af0b5a07b404685a10e2a01e41b6859b0b6216cc77187431dae212c1a384d70c26015c4618b9b1af235546bd8b89102a124c0ba88931de21d9c35f41278e5616bc2d6807903da02340f981e502ca06ec2d0871503ee0404abd8235024e0fcc1448dc32ba637f4aa28e0a87e737c47a188332a8a3ad2093c59b07e6148c6f881271e850fce75b872b07e612f46e18e15024e382a1f9cdcd1d623ab402b8b9b09fa4cfc40785e307e512f6395831f1bb63cc4045881f0d2d)) (q (ReplayFast.packedGroup 6 0xdac48cc70f0bf1124657d84911619245e384974a922b1dc418a4913abd6164c22c490ba082138482249098e460d1a481c35903520e923ecceb308a51f3e0de8e588f7b13d427b92408f5b13c4877473789ee13d494f46dba1de139492c46d78db61b5c2fc4719853204fc1db825106b218040fc47138962558437e45f38e12060c2b645e18bfa0b82280c651068d13f62f0972a89e711349f944e3aed240e414190bc879b13dc27a92a2877b082438c438b81ca03a42e9437d86b20e7a17cc6a50e250a063ec82811ffa10147fd4281881a104c92f427f991a0ccc67742799fd248b4204922e84cf3e4c83b840920f107ee04e80da81cf2dec1be8cd08117051c0a981f880f7420c07280df200101863b8872680bf0454131805f011609fc1c5809900c209e4073828100f6099c7e1407b84c6017c045827f00c209e403d80e70502112c8bd94df082a10241e6917d1a82188c1fd84b10f9a14ec0fd40e780be09e4131827f00c20e2c04c808b022a039c7e8826785f2099c98e40e784c6017c045827f07160264030844b04f201ec8cb94df082a10241e691a11a82188c9e684b10f9a5c1c008976b0b9e168c063407b80be09e4a6f826304fe01841c5844b0132022c14c8c61263e0be46a0807b050244ec8bd8fc322fa18347d895a90f9d01ee131806100be09e4a6f8c61263e09fc1c5809905f208ec1978d410c7a112c244808b0532450c8cb8fd1006e01548d0881d1f621f3c3ca807b057a039c6778501095e33aa17cc1e9122a53fa13cc26304fe01841c5844b0132022c02f83b7022a0a7c150859b0f5a0be413c918922f601042f98fc3082a10241e6917d077a3674b74918322fe116c27188a5101e4c44af996a085f3022c13c8263022a017c13f838b01320a7c15085f31f864d1c0309189089645ec30683b70b361eb402084ab07b25ba440c917d0f2e587a13cc2810116098c02f827f07160a7c1db859b0f5a08d417c917880c309fc1c5809900be098c4848279008a0184a6f94ff086a558433d931f0d2a34ac39b81e903c207bcb53873f09fa06e411c830312fe04349714395803a1cda030c27f04f201141c5809900be0454131829f0542018213cc90904fe0e2c04c808b00be098c3de94df121619eca8b869504f235043b986390c6613cc1ca8fc3120603a4575490b8116098c630823b12260a047e18413081a105c8bd917d079a185c485491381163f44209840d082e50948d0890b079924260459181050246ba3dec38b0116017c15087bd0d2a34ac3b9827909e63f0c8c080e915ee2b641138235157e0cd48b444f385023f448d780e909e509e613f808b00be24241408fc32302104c206917b04f245f2484cfd1235e104c2069197234209e622282788f7b09fc045805f268e24241408fc32302104c206917b0f7a45f2484cfd1235e104c8cb94251da9122e5ce848b15b515360f481e103850f3604591b9050246121cac655087615342b08655278e1534ba183668717022c48483cc87130e541c5838917210e56683839516e51eb604590bd050242ba2cdc0990b365332000d39700011e3e18090b48a9b026432a93c70f5a10ea13fc08b04fd13ce57c838b15b10ad63c78fb084f3120c6a04129a2fe240c75c408b84fa09e413291e904f6422402f8263011604a4279926b0c2e112cab5927b056a4022279d1cd29be13cc804840908261054939927b2502188c1ff8d412e0e1f34008976b09624c642e785a289e70a64b5392731f62101420387cf24f64a0440b844d02ae37cc94184f3220104a604c83b7022a0a7c15085f3201204a4935861708960ad493d41298c4a0264204841524e64a04b8385271231022e13e827904ca47a413d908900be0a64131891329be47342a6844b24d604a48048c611a8249cc7d887cf0f2a022a2a6d4df24f61534935956b088a402493b80e918c22bac6a089168a9b4734a6f82990c2a04a480480550a9904a6b53812924e5244e1db829f0132244c2cd8919a2020bf411a9236922f11749394915889a13f23dec4450f7917ce022806180c253fc10485f28b37026429381ad00d2166a489d4cd1ef9244667282bd15d9243e10491ea921b0c2487043e9876e0a8431283e885af0b5c2fc47d9a4da4004204926289fb01140f083c1023e070a1f4c63f04d71c7c25e4267808a53fc30086e083f70034156405f84d60a043ec805f04fe098c13391552c32419411c8fd1013209643ed84fd2db20fa48cb804d089e112c98c930f0cea46eca40817d01d21dccabe81c303c21c6c0fd43e98bea10242098415234246bc1f491b884d71f6402f827f04c6462413591472c32419411c8fc3013209643ed84fd2db224348bd804d089e112c98c8675230e52048c0817d0ee603a4abe81c303c21c5c0fdd31303f62caa486c5f50812104c20a917d230246141f4c69307d2128a27ec7d900be098c13f890d04ce0a048aa8e9f09f924363ec827f00be098c738918904d6451c27ed0652c3217d42f6865309fa18fa485c62315a12426133828122a9240e8bf845d22f9144e28983fc82b7056c0a481f88fb309ec13e826504f2017c13191e91e3242248329619013217d42f6865304b213f431f823920125b642f685f5056a49ec225869324d6128c20a8409250249cc1f4c51109560fea15ac4131daa49aa02fc26307d2) (q (ReplayFast.packedGroup 6 0x143412982db11d101e648f93e8809b009c32d802704c618f431c863300be013403c814d046a09a498f94df2dbe03443e6904b06720564290805f06da073448882590912249c15e86b919dd0966131800d00be1a543b989210752165488541cd8a86056413483b704c60034015805f12e609643498449068e25240e6425984c6003434a873f12fe0724ba8414d80f201340138259110a154c0a64259804e0edc015805f04c6051c0a98269047608a414f866f06fa022a0a6c63d0c72009c0268079110a4f9c9ee8263001a4c6c0a68693076e00ac02f8543121e0e941a381cd896a1cf20a6d2f10dfa03a48a54079809a009c131863d001a18e4319802b00be01e413490a7029a08d498f94df01a203543e6904b0d160ea41cf877304a624a49b7873d0e4a260c2248972829b013431c802700f2429c98d863d25e208ec113814d033f1054ab784fc829b23d448882bd19de14c4675404d804e0edc131863d001a18e4319802b00be599477b8079029a08d49bb8403009a1a4c1a3844d0a861cf412993650741013602f937729be4c7c3e68263001a00ac34a873f0ee60ea41d081bd04a617e4a6f8263001a00ac2a1897f16d6130c3c695eb009a11420a6c02704c6017c31e800d2cca3bdc03c8639110a4f7402f8263001a599477b859d039a0edc131800d00be100c34983470056150c39e8253120501e60b48235263e07840f78302804f098c31e800d199e009c03c8239046e18f4ab5826312ae429c13492f102ba055c0a5805f04f61abc1a993fb04c901e60cf8435033e0824131802726365b6431e800d0c7218cc4a28957214e1fb4197814d02b201e4134976f00be098c982801304b209741cd8b590f7e5724159953280f3017c1318269129a1f7413d86af00f205f449c427b85e209ec1418e9e833f098c31e800d199e18f4bb796d904c6003402f89450fda0cbc1d4839f0ee616bc34a86c10912139c0cf964914f11fb6013863d12ae429c131931b2db2003431c86330476150c13182692b32017c4a68079260a00440098231125e096203cc4fd0fba104c28880790df90996bb7914b057a0accbc241cd84c624fa013c63d0c72073411b82392ede1fb404188a12ad6098c02f814b2ede1fb40db81bd03665b64022971100e202a417889510772197c0139481019225147ed84510fb6452c13248a180be06dc0228239005602ec47b47edadb2098c02f80452e2202a4a7f9319012a1fb49d18535128a21fe3bd820d2cb11fb60ab83b92ad60bc2291c6570bf1073648084af0a462404225863d2ede5b640548263001a017c4a28535274607346e882f1043a34320e6c5350d26122431c863300560db443f81b3036e06a44bc8885065e0ce4b7e81cd0e8e1cc44b541cd8ece14d41a386c109ce5c843728abd039a22843f6966705960b341b58acc90ff1a4c31c86330056113422083a50cae17e42d6936510fe240a1d2c6390c661d1c39889290749148e48084af12021a4c131863d001a560c02f8403068e1b04abc835306b2026477b84892ede5b641b689450a6a148c0d9839b116a25e4442832f09ce5bf4b6a45238c7a5b64480869304c60034ac1805f08060d1cabc835908964c649928011260e4f3413e86bb0476148c49dc6dd0a85240e22693650749240631e976f2db2098c00686390056017ca8b86950e7e1d143bd8773128a14d448093a312ee0ea40de81b7035202ec06089790c02221419c83a110fe07244bf893b12f5240631e86330c72098c00686950ef61dccbb796d9128a14d43a2805f013255e43ed89031dee0d4c4bb83a9037a22d44bc890108fe4c1c4bdd30508a124060f7805f037a098c77b802b1272019c285810f120125e61da86bb12df25bc11d497784120ea22cec1b30b3925d6025816892330dac385891892e71f7498d4971913240cc2048a0092df189430d496d96fa0ccc5ad496b92520e823f7cf9f0fde425245ec403013222f43334969876e4f3c34284030ccd259e150823a84fb5bc413e901e92c71d3c3a086f28e1f1c2c387875a92c339d499c495f8c46419a494c3b3068e128c494495d8ea607c428e49538cae1cf249fc00d00be24fc34a47b18f62254c80b84112059254e20a8417252d24d63a389528fbb13f4204893509fa10243ee827d212d256e9218ff9081249324acd193080a467247ccef711f12546022814b02ba12ac4a84957adb25dbc29a894492ab1434087494d8ca625324a9c6570dad1c46388969084cb254c8f2826522f1254e13e967892a35c44395494fa67252f24a6c35b04b5252e31693d09293057c0ac81c0928f10c498947bf80be0db415e87be928b54ac15e9476928733c44a0c6b319dd24fe3b983a8927b3704996493b80d607e423d872a927301ac20049378046036a49ac27b2e4d24263908908926756640f095d90bea186a1cac01b072924c68ab82f5215924be1a993388277072409d492d89ee13d48ca492b89ee0faa494c70b0bf10e5600883948db334f436c85f891df23bc68c492795b223d4b7e8af29243017c1b6891112420af467886b119dd248647a8920916b3b2445a972e924b17f412f492394fe2b7458691bf162514b653f8add15da2c445608b0b15f62c240ff81750a59248657987bf15b1247e6118542923b2c4c3598b108f7f4dfc2bac7bf0ae615d4589491ba8aa) (ReplayFast.packedGroup 6 0x12de25b8d1e9243257c2fc873d124126de1848fa8936b18b426449b385d2456a4d8c2ff05d23efa4d7d20505e645aa4c9c24f0bf124ae4c9892b1fd526b60618050935719ec3c649a9986e172a4d3c42d0b41269691f96ef22e9265691696ef22d1263e4ca9208927f263c49f4527842e012c04c95830c02149a4d1c1e1274d26863118938933f09541574107820e07e24cec6492289266e3688400915f55bc22943a5868e189c36f428b80264c12143c287115e0e948bc4287915e0a1c145419980ae06624ccc3052461265e8bc830905e643c497a920e932b0bcc8b84993882a101c7f6498f85fe0bec8c2490d921a45a249fd175060a48ca457d07522d20a2491b436586ca0d9c12888ae84e702d42bf82728033006449f4393931e33c41c98b6e92fb55044be499189d613622aec45908a61574466498f870e0e145c3414d83360532468c8d1230126365838a7693175ebc8c9498985e641ba4c3c2f3244109d6839905e84db09d4136498585e648624c0c2f3243d24d618282ef22b5246e26b908c9227464c26b91908fab3ddc3ea4389871230145e9838d167506d64898452835706d40d581f88367060c2b741818302246a0d4c1b3035207e248fc74f126923d601681d5820a247a073c1d501ce2b4a242c451090a3b921f5c8f509ea0faa2a9cf630525041e2b1810682130424082855305b525f6b3083a28a031934280497b9ac210ea4bcc247074511fe240847f2a2a07840f787fe92bb1fd416f478f80861e3a1afc95d0db10b861af95c105c125de9e793c723a521762fa85ed10b923c6127818a912f4ce46d493088b3b00f42ce478f807600fc82047498e9e1d24354867c80f301e422c4789912e1e24ac7459bab32166a173c77705cd17c610b88f084df00342f8402183c20082121c26f048519be104866e85470a8c3c7473789de1cda499c29f126509c630782708f1b556c3c6478b8bda1e2a4bac00d2bcd1ab601586ac8cd300ac33442c9801a0b22163c00d058d1f3e35287ce90b7034442d4973827251324b5c00d28dd16ee09985ba92d316a4a6b47fd851229921c0c3810ff925661048ce08ddb0864376416f801a05ba16bc18105ad136626c84ef1c39136694f84f52211135626a90e309b248f24abd585049e5d0a4a9c9532541148e015852292a7464c8e89295054a47ba26ac4d509da43aa42ec5fd10b9254613e9552929b1dec70644e389c646aa171c6910d260b8a4a2c2930fea098249fcd0707262dca386d0cb0e1909fe13f8331194524be497893f197e0cc468c493f927e0cc45b28cb1194e501c645493f99f225b466994071a0924be19b8333190e25b464b8c8f280e3242495c40f2471249e920924b08123fda490c62d0a350dae126836a86d30e6413042d7822a0b5c1b4491f821207e2488c0f9292e4d421bdc37b1b150a0e1418cea92070b6461182da92035eac00d8ae091f341ac677853119c90b5e12782d706cd165e3ab8596847f08fc728466d8bfa194c1c783468bff17fc28d45238cda148a47ac92b281a0faa474c5b51306049e2978535024d238e2ff850b00dd041e08386e8917b2f3c19a8bb491434fdc1e5416b80fe04dc29f96a702d520fe39883468fdb5ba431186c307f51f769299249247e45d420296ee8f7f103491c4621979e1efc31046d98db20d1a3c7c78f2d662f7a3e7c35705b51efe1c28b388cbb19743df8be70a6630623dfc52f0a622faa3c7c387070a2d12397c4f709ca499238fc74712a50dfe1bf83a88e2710348c546b7aa821334388465d97c6300c29a8bfe8c432f3cb7e8be68c3f15e46074569830615a2301c1eb11c5029e0f380a70c0516be16e96748b3b010481c45978cba00b408386b68ae71c7c1734553876607e2142c04b0bb509ce2b98b9484db165c1368273050a4552289c9750df513f641f93a489cf180401680fd02cd102e4ac840b0822462a271d703231d12d67c98fc105123fe21d2c28521010a1e143828920e90e56035851303f10e3e31086de8567104cbc542a387060e3c1c88b7e8507353464f861f170509f617f878e84f71054207964684cb22d481984151401096636b9456839b29f42098a7d081a440c2729288833f055c686405f83de08d4156404d81425b72007d3390a850036131800d001e013463081cd00be14fc2a0871301b2537c68582372a2a1cbc21e897280bf07340068263009a318431d800f214e017ca6f82370eaa067c98d405f839a003402f82630e26083441c843507510736026833f001e0edc006805f04c607344b48541096255848fd8403117a199c11d96df05460ee20e6c26300be003c026833f001a318412c823704521d5477b80992cca07349e7965b04f9096611d96cb008a23e20e6c04d0c763b520a6c7d908b101e62c6944e809b00341318027952e1ae4453400f84c61e8c006c0270cb6009c026863d0c6618e411b8239001e4bc400681570602138a006c027009a18f43198639046e08e400792f129be4c7c3e690a7001a07bc0f08239046e0c94042830302020f02006c0d103de0784131800d072a00ac181877f0582452c15e8c44801f017c1319377263e034482594df0f9a07bc00683952ad60edc0158e590f9e3bdc022800f078201e42288693068e098c02f800d072a00ac72c800f2dbe24ec131800d076e00ac2a186970e7a)))) (q (q (ReplayFast.packedGroup 6 0x71a58dcbe9152a12745f34b199a4612545764b15973e5ce45d9405d80ba036a1d7c3af07563232588cb8514f60b0c5b74ae18202233a56dc59f0e59293639f8ebe948329048bd4a23949a288a506c44d0e5903be2a380ee8dbf0c5446687248d3f1454315869f0dbd281e2cf81c4879306941e4491395b6281c48944d589aa28323fcc60f0ff22dc248dce0712352b6e27589128c4f189c2004a0995c20e1450444d789ae404213dd6f104f62b6a030c70700c12c2e1fe83fb00222f52508ca111a651efe3898b0b05fe1efc1798405240d2c2e5ab898e96132c8c99c4b038ab6114257fc611273d2bf610a806d00592bee60c8bd906e22cfa45dc147042e03f404588bb0d5d259610e8dd112ca4f9c30d49bb8e4a26ec3964ae98d86343c2a143798b020de2573c73d0a3d2b86aee8b6e85df0c141774adfaae603ea56ec331066e330a3dfc7bf1fd52b6e7f182f32de12b4e8a7829b2281134608580a30ac213422f0c3530bc250b2568c33319292b367f382f31fa12b268d482f324492b0691482f3236d23ce3fa88f3128906060fc81d50301299e1d487f50745273659e8a66925324a44e6413ba9d604ea55ec00d175d2a960b78d770f45281611394de926b24d45024a9b82de1e8c1db8346925b24b48584a83a0ae28fe184904293cb00ac01689e5018d233e51f88ce94ff0034b7b4a7d954a1ac45514a7797a65bf45ff43c587860f149424a6f8d7236c228bd07105e6416a1afc73d0a2e0d7a536c5a50b5216ac6b1438b8716457a16bc02305ae0982535c5791505297e06f9042943f297c50f4a69a00e037c84341fb853e07ea4f8cd5d162212546c749e58e66043a31bc2e5245915ce31b85728e271c4cb76499faa260c1a4c8c52113210b861db89e4830302841704029805206021bbc377179925a6068899e926707a4499478b80561e2a2b2c0a30ac9241610c890491af00ac46b48e38022238a1f4c21507d11c7e3a7871e8cdb193c33645738eee15ca3e9c04b0fa5138e1d789688817102c2714273ab2a09cc4f84a679836303c2be8b3e892301b411d43119e8e0c442484a6597be5a5460f4a63860e4bd497141959d4a47dc54f849517e5064e5308195032640f2272d04709ca428a188c49d06210e4639981c486ef0e0c1bb839119a929868709235032241d252fc0e901ca3e8252ecb3716820b0c53848ed82de23b252dca9f182e0b0c5ec49e98a1a27a252cc33912c908bea80822f0e9e1c32486c2bb15990c1e18382ff05f60c048574307921a0c1418390ac9333266417d82ff230126664cc917094af0814b5a4a559fd629462708ff28d031a04182830721710f7e7ce83df204d1a0687e83092309120698984810d021002524c6a7021a2922527ca0120c222d2526c4f509ba4492525c2c32f81292606b867d2625291e9c981c0891b2c3c2468afa94474b142729128944308a451146b584521ad22bac5751441291636a93bc94871ad411846a382062382287c5cd0ef9041e287850d020d145e351851694830c248794985930a463a51fc3b305b128f61248a24928f00b406b89468d431a840df4a399fc648742049222946f00d403b4a358bd618ba519c779273528c65af8ae88bd74f3c2f54a2f9a16035406c83fc8cd319a4a2a8a24942b08a433745eb942a5ba42f58bc2945b0bcc7f04a2b8e7a53a2514c1e10bad11fead2847e944f13848174a2587820a9a511c2a10d6928865108b0c840308042e14a21965615e458f488391062ca250fd09d01be40aa49bd35d0bb624dc091490b94fa037c4854a1d842e08ac150826a80eb40c406f8074817302e405f802c943752f4996862e943314341f54a178a16133250ad3cf2dd219a462c82a6942707a40f081be94235bf46724a0f87820aaa505c415081e485a11fcd6d16da08fa06bc0d301ad28261b78b6891d323a429985251b3d281e27091b0836306c40d381f8940b45ec1799210940753b497a86a52a3527fe382919a93fb2e3c24d8a7e93ef27dc2788e2693f74144070918093f318b49eb40f188c603c24fbcdb3232927d65968d0706de337a231c4e909e2118a078c0f1256527c65cc85791725049e093898285df0bbc7df49ef807a415a1bdc37b05de472a1bdd21505e64612084c10905b9049e093837a93db461c857819120a123464688305060e42d24f5c68b27b526f64de866093d31c242b749d182a627424f3c9e9066e0cc4658490b93ce242a4f4cc91066634124f3c4f71635279608f8121034e0f0404549e381be331a4f0c02b13bd1a5e09b869693bf181c39349ddaf9a2bda4edc06b03f207dc069802c91df23bc1988337197d01ee03d80e501d23e5239dc00d0e750cd65d18335173d1b5e36b932093b32ee4601833517a5275eb8686628eb302743ac49d5a5ae274e00a96a88e27274c3898fc493a710142098fc6934f11644d384528183030405d860093a3051c4e7c65f29992736080868693972dcc67f857d1a0d272653f8b0b0afa2c4a4e3c2032ec127162098a0093371cc49b2455f8a1a157a3dec92b1fea1ef491f46cf8d9e266a1ddc3bb0385270e323874a938313dc7db49bfa026037c84741f3909207ca3dec40924911eb63de87ad21c5192632495869193232467549bda6820f62053c1ef014d26ee383839e937300dc0218fc092bf195405288fb0db1) (q (ReplayFast.packedGroup 6 0x15c30e95d6944f116422b84ab2bd513b612084ed1a95227e209889e943b43fc50dc44d21f1278622490fe8af72724545857b1649274636f8456939f0cc4166830a92d318e44f049118c16244200fc01b003d1f4e13b87d2804b00944b441a18c1e06824afc27713a1240613b89ce8ceb18349a846058c0a19d21f9c27707e50b563ba82d48f0f1d3c5b64179826205e22cec3d30b390dae1508900830b06141b541fb80ca07ea1e2c3c707891a8602580c7035a09dc3c341c5840e295a0a6c6a1038901e603c814c890b07a42424217842e257a4dec3b71439157e2af894a91c718344de401f803e238a501c4eb144d086610c8a488ceb17dc33a49a98c4626a21b2c11506c91c1682796ef20ed148e2fc84330a450b5638282d4922f280c48b93c10d723392501c9172782280c35c8aec94070adc35c8c50922f18f462a439186622afa12dc11504120e4202fc25b04be017c3ac459780ba165a47ac04f26052366819915f1402226407496b689cb139426e84f5208922ee26e8fb48c572b2c26e84f5216d064e2888a2e831f064c530907f031e43ba28cc51b0a3218ac1ff47df84121f7a24ecceb093a33b21b4c29706d20a4a418c2891d1906860478b710342191c1448b350afa1fe23bbc057081e2d7a38cc29914351b5621f91d28d1f0ce416d46758daa245a30fd3dd0c6608c22d7c5af24b2138492045af89e2137491e45a383721cb22b9cb7b149629e2213c4410cad0ef615c86b919690d9e51886bd05710bb6081957a855f13847464277815255f4006824105da13ac6a58dd1043a067a12bc4112749066e1d983b718722aa461841499062187c60d40bf8412066c1b3830306ce066c3aa819b06ce02fc09881ef041244cc0a4823702e2258c1de839b04ae0abc2d786cd04ed095e042819b06ce05241de80bf12c607bc104802b0c021c6412b85730f450ef60a4802b0182109a05fc20900560e5c79693f1017e18021b3c33f076605f41de85b306ce08240cd811f02420eec04a88d919250ef61de8209076605f40cd8367257e4bb428281b70c7a25bc9e784b12afa11621dec209076605f40cd811f02420eec1b38099013a09441da83bd12dd0eee01585390df50d9e090811f033605f41d98209005606ec1dd850502e20d9c0e482dd148a258c347867501ae168c4d0813311ea121a347c1b90376048408f817d0766082401583c104a21a8437d4675837614140dc817d0766082433886a112dd19c64d1809d00b914160be8a0306c50eee0cd8d0f046e4bb2173ca2f2a2909de015816f05cd066e104802b033609dc2d180c11e5a1b9c1dd850505cf0b9c3d14505805609dc10485a303360304796816e877714fc0cd83b302fa09dc01582090b46030479686710dce55742ca85050776094c1ad83530d521d6a1ddc16f055509de0cd82770cea0eec06c87a28ceb0eec015867917050eee0cd8277077600ac347877702de19d42b9468f83360eec2a09561067e254213bc39729e1066e1dd817d076608240158147023e048404580d704ee16540dc868f0eb222ec127957d03351a3e29f83bb024205f41d9808b023e0f0401580d70d1e1c3ca8d48bbabd622ec2f688ae84ef14fc1dd812102fa0ecc045811f078200ac06b868f028e08249e494f30e5609dc0328d0f14064bd42fe88ba8d1f0e5c0db81bb08aa027c3ed86b7087611642f6956e877705f41d9802b0d1e2ce434784ab041205f41dd8b21072e1e8a590c68f16fe14fc5904b838dce0b9a347c5410d1d2dfe0be83b3041200ac220843f129207040ab811f0242022c1e080d7013e036c032823a9673047c0908b388333557c7e0819922d92df61798fdc91eb0864ad380a511e90e9e1d3830692d317e433f896896db1cfc19088ce96d3529c4564b6583c207bc0b3473b801a1cec55e85351755247e0b7878c865733ec65a40a7814e247c19547eb89ee1faa5afc00d11812d6600680e916b10796307800d03ca25aa5adc4131bd5274e08f89d296b310344604b538f3e4d6a19ac3351579028e05183b8939f06dc0a88145139d240e9b993091205277e08a87710c6a18ec4ef4179823e05e2056c73f01592d0e1828a40968301545914a47948e071a59fc5f50bda23f2026d63500991c0638187010eb5013602681c0967712a4af5486990d20f7259cc0d701152cde3f69308966b00ecac48b28800b0014138491bab02525c7104225923608922b6d13b05e6470a28ec51d0a321cfc3a3856d0dd12cce023816694e34f4407847298e8a1d343944a5d886a12c2492d4df1a8116de31e87a283b72cec0ed8b3f14ba2d042db915316851b9611b94de86370c6c10e94de8b6f1ae459d41db8b6a24940ed852f1671076e52e8b41166e16dc43a88a30ede29c415b8b330c7a2d0c59b81db166a5a6c36083370dc929763448a5c968f203c1ee4925924a2cfa5a2c4a9185d249659c849914e11e3e16c82db004624922cec78f0b392cf62cf839e849b0a4c6e2824d07450bb61208e8d05d92cc691f8e8d22e92cb68bb8e8d24812c5e6798cfd19222c5c6724b2b8c4636624c1c34706421d0a474c63d024e148443f4127824e23a44c14b298076086a2cdc29f0b352c8e01a8ca484bb085c300825c9177051c090811f0412085c12e801b013a19bc45d425d84be09741e086e0964328bc8e94b1d8b3e) (ReplayFast.packedGroup 6 0x20441541f7810207da035c08100d51aee04087428d6b020439546af81021ba234dc0810d7d199e04086668d0f020435d467581021aba334c0811a79197e04086868cb3020432f462d810218b230dc0810c3518c604094d48bb702042ed45b3810247aa2d6c0810b65163604085ac8a73020429c44bd810212f22c1c0810c610fc604083f081fb020407e434781020d1a0fcc08103f1122e3bd84af0b1a5112139c27309162322139d7d1119106ce2d08447036502d61399525016a361c2c18d828c0707bcbe745b781021d6413045b18026583a26dc63d09b51676023961a8afb1c0465b44ed875202fc1d044db99721e8a26ac42d23a5117e040814f0a7110a6009802306c50dd60098374878713545984249844e52fc124870c876f0cd41d143b3810208244834375804628f21b9c08102d2021427343638d6a1e320f6c58303d90d0e00689a4866b02043b9883e861f18cc3b9896885af02042d84277ab4a110414a411d8f52047208ac11521e609dc22590f9220242bc307800d0d1a0b5c7d5803504361f14445844526a243da16bc1152ad643ca13bc11521e640fc13b956b1f5509de857910116e21f1c3cf910104ee43e4857828926b6002401d80e10f2a01da13bc11521e6278408a90f3220242bc0d0843d21ed045613b8fab046e09dc7d58239217e09dc7d590af12d61f043e58343022a43d4857896b0f82016c30e87cb2bae4324187829705ad0c3e87090af12d61f043e5812d061e433c186800d066a072426d4335922e101450d42d786c6440208ac2771f5642fc87090af12d61f043e583432202021c31196a70d86116c16b829b21920cd408a836392ea1f6c0f290f685af438416b83358c7218ec19542d784ee3eacb53845b0c46438400681150b6e0cd208ad0af12d61f1444587c7102e1f049888043001a09dc7d5910105220a5c6e28de5022a190432a90f703ca1f5c45284230d1a15e450e4115822a17e4130870b05ad0d0e85f829929be3ec4b5390f484ef09dc85742bb8a7612c213bd101001a227487c946f0bba1f0487e931105760bc413b90fe85e3003414742bba202227487c800d28de1f1444586890cea43dc21f90ff051f13c47464277a202171421f844d096243dcae3903e8483102493c423f9636196455041f58106058a0f8c2470cd102de05b8d5b0936348a05bc495016d01264138048837f19e44d49116809310d402489fd170101260df84892a7a01246c8849b1a7101260df81fd03e21224617804903ea363c681875d071a0efcb998a05047d07d60df849b189d01260df81f10092090424d81f5163109060df8d852c7208fe6ad80b7891e34d2024c8051136202440087b310061224617804902ea1bdc2be943b016e34dc20e848313e21d7411f8a3b1a06356c1d5838d08be53e444086c5118908fe24d8b1883e306fc0f88c51057634d20f8c4892a7a126c2448c2f03d7363c0f1c6b31b2106fe244953d091230bc48e41138cb6044c62d419b848e0d8c0f48b6882cb020c04288b081c708a45124081876e05943d180e3067e020430b83b3260a3b54614944a82cb0204ab581f10eae1d140f18695089255f421e81650c0612bc0718081001a1d343ab874503d61d4c34a93650896252445b823f052e2732071d56d01030204071819b052e02a413b82f08337066c75e83b7001a09043ab87450f4625d4732869512d63b2c3e281e511163b0c331843f0e3a3b120cdc3b71ba20874006824107661d5c3a295a52b061e8c4ba85b70d2a12bc39d8d4b033e167456540e38336038c11e80811ba20ecc0f181eb076e0bc400680a9037e0a3c0ed829b17422e8c1b98f188337038c11e808104ee003414782771ba20ecc0f181eb076e0a6c5d08ba31e320dcc1ba81db140e2ec2071c081047a066c13b800d052a09046e883b3076e0a6c5d080e31c9638141a18dfe81c70ecc1db8dd105362e845d1860d007a073c0718e7106ea246a0cdc23d010209040f181eb05220bc400680a9037e076c071cdd107660edc14d8d6717462e8498683730f8225ac73840818786020417880a907660edc149823d2b4a2c845928aff05e202a422b845304821ca4ae78aa90d3609044b587c511161f1c3cf87c1262215c4006808f0c8e2cd446e84290fae063407182bb0a8a1c540cd85a1070217142764b25876e0ae2590c689076e0ecc04082f101520a4cad28241007a0034565c7291d1a3d3474f4729ab9e2aa40f2869b89ee3902040c2f10152020422b83b307420ecc59e43e7810602140164081876e1e8c3ab87450d2a0ecc21f8081073d073e30a803d04361f1444587c1261a2b2c0e743c384ee1d341d98745076e0f0c2b887251a220e821e1c2772b7a0f0c6ff82f31bed0f0e120803d001a56f413b83c31ba208441d983b715fe1ca40dd839f07460a4c38a95a5164239a474f8e810d36191c3eb8f97011e4d4c99f888f08b60f9c3cf8e7b11265a9c6e34b21876606ec1d18715001a56f44b58e8d0f8e1f143cf888b164223743eb80df1bda055c2758d4a96430bcc76d47298e9a0ecc3ab87450ea60edc45b87251d3206341d08b35052656947af423f87661ca411f8f1495974d3c15d965495530c2472d44dba1fe43ec26d8e8c94af295c81b4a618e7a17fa52bc0df215102ce3c9879d0165292606f80e9213d16fe29585be948b))) (q (ReplayFast.packedGroup 6 0xbcc78b8ee926e6215c1a082451d8d0fd61fa8425087a137408884d089bb0fd4212843d2afa390a268ce830612390a212c3f51e4e02bc1eb85ab084a3cec38b8dbf10d622347a88ec109a22cec16a842d1abd13466de842d0b5616946ac442589a20fd605783d70b56548441687c907ea2dc473b43f5889216aca90882910d636fc3c2933b1ef63a6c2d59521105a1e8401d82890612563472b8187831a23d2057c3d70b560fd40578187116e3cec21e8e9b07b23d820c3c0af07ae061c224842509a310fc79344258b5639dc1ecc60b051220f20c3c5ab09d6061c21f8f5d2a4220b43e4946f1d29061e1448e94815f0f5c30584d10d7a0f6405785ab087e109479340af8d7a0f642e283d70c1616ac01e92dd09ee13742ab80af087e061c2c440af8b8a3d24726864b0b3e16ac2d385a5087e164c7ad8b1f172602bc7cb464b8b8a16946a7840902ae378a2abc5ab087e142c41d44dd8b4e16a42d28da10b2636520c3c6bd07b210fc2e2818709ba17142d485a50aad13762ac847308ee13722abc5570a7e1dc46d045578b4a155c2c98a6e8aaf169c2d28db889bb121c04586790ab657449f0853f1819061e2d585a70b4a061c6ba43d989a20fd41eb860b1e76209c01e92dd1ef620fc01e85ab07b210247a9806b100a3d821ecc03d0c960f647b0880f00d6206c1f78f5289a31af41eb860b07ea16ac224843d1d3613447b043f587ae182c2d5871709e2137427a855707ea3cbc21e883b9d1e13447ad455789d213c438b860b0b563ccc21e8e9509a23d721fac3d70e2e15c430580a90b560fd441d884b1c4610f42ab484b8b5610f4ab785ef2aee39f42688f4490773c84035845687eb1c5c305883b1c7239dc38b803b0512055c6ec8b712c4216ac2d4805707ea178c143483b887a16acabe85899c46155e72184d185123e5a212c00d1f2d0f5e1eb8f41084a11247c484f52afa3972212c3d71e8210f47b28617011e0f5c7a085ab0b4e1094414886b2ade397444d84491f110f5e308803d09a23e1427588111eca0f5c2ab8f5687af13ac2d485a5080e21641eb45578b56294c2368def082a348a268c6110aae3d5c2c48f7f0a1601ac7b28811109613c472e93d71f1257442fb855b02a61bda035c50b08da0ff453684d10b9e01aa2c4c61109c2204499d8f650f0a10fc40a854f1f11155e01e86110aae3dfc2708e2d2675155e45d84091bde18442c48f890b8a155c27b883a8aaf169c2d288111b06155c7b245898b4e16942a784f1102a21ac45f8588917700f430885a70b4a192c6b78f651efe22ec7c4854f09e2203c40a881b10d60fbc2c48def117f064441d48bb8b4e16942e285571a851566316874d27c214342ac8346916f13ac783489b8b4e16948e2484b89ee2042412c5a70b4a153c2788b48902320444129670907f055c6f444f99b5213e2415c53b0ef20ac2413c4f109ee395a402c00d13c50fbe2d585a900ae10241f747a9801a086a051c09f01451dde4b889168d8b14f49de94e9041a1de495f86c5185d11763298666830301a41168180800f183c34680e901ca3e6c7cc864708ba1984443889126221f24003821a8ecf015c5ac475d86861c1438180df0eba45ac8b691f922f11d76b7792432472183c3bb47039fd65bbc7e045b3880211ec2d9466592ca08ea315c5b70525175e015808501060eca284c60103f112b6106883886e304dc10483b316664e1a19acc41066a18ac63443358c7a044a09fcdd70d29044e558811318b631442478c6b095a319c3b382050a6a170c43e880b0572310453f8dd7027e1424636413f98a2319c29a813f186a0cd45a886c106e112b641382b882270ae4255811318ce31445588c6b0932310479e8c410cf245342eb41138cca31a4256845b02251996620862b85862ac22b5c02d098a15aa0eac1d50059175e1c38c6c89cb1c1c1a3448d86a61d72143c60f286e086a0c7c287031e076a189c16f05561e8a15ac3130c2e00ac2cc87752a7a0834254844b087a175cab7930507c21c94b1988fd0a7a004c00a87071616197c2cc872d086a1dd43928707073e0c5410685d70a7a466c3d492d500562cfc31284e50c56226402b82630e2a037c1b4866500ee0a6415a43138c2e00ac21a85990eea1c54a9e820d024a12a4225843d0bae55bc98283e10e5a0c54392963311fa14f496a8013002a1c0c38386191616062c1cf865f04c629644f3880111322804312868700ae0da406482990a5a037c1898c0b0c1e218c246480192620ec617983b08ccb123418490c6891b183c10d87c70f8a1e7c44586650c8e418c86191d501be22fa05bc0b709191ea69d788bb1f7102060ed81ff03fa2a4a02fc08100bd056e040815a877702041dd40a38102028a3acc0810eb11476040851c8ebb02044c146278102189a1e4c08107910a1604082848eaf02044b74753810224a20c0c0810301041e0408106829b02040a6474d810227e20d8c08103611d1604089368abf02042af469781021a5a3a1c08112411cae04089b48e5302044ed42178102085a1d2c08107491c76040894a8e1b02044d041d5810207520d5c081035506a604081a88a030204280466d810219b236cc0810db10e56040839489cf0204273470b8102242237bc0811271022e040808a877302041dc46e98102243a362c081109509ae040826a8d7f) (q (ReplayFast.packedGroup 6 0x4a7a26cc37106be130431e82372afa375c349874d11d212acb7496f1095e003431c8633005611042b384d909d213e405d84dc89f3012c01589d3005913a63198639005611042b384af018a13764cd80b501e23a3494f44d9803601a403296150d410d7e1b884ab2dd218f411b8dd7046a18cc015835f089a1104269801d00d24ecc28e44d3809653ac11896650d4600b21b8c63d046e55f46eb802b11d603eca5e96e900da0d7c95e804b0bfe040c016435f8c7a55f46eb800d06be52dcabe863d046a08dc1af80fb08a604fcb74806d0ee610b423d845900560dc42d0435f846e18e4319802b0d121a4c34884ab2dd2407cb78860f1d6e086c3e2888b0cc219041af85f889831a4c99296e9087e113425786912afa18f411a82370d1223a42a1874d214e13448538917044e1302268d01f2de212843239291055e4b02260c27f0eb912863f7901f0ffa5bc223ec4ab08b111a604b89e488cf184456b41d39496074a138d34104e1111601182d104c110ae1908323047510960ed8bb917c62a645fe8bd317fe0cc42bb84991d0d0e9628883a4883f45d492d925d20fa0684927441b8e7a10bc28c425b86424d8a0e1d3e527c615342eb406b80d61eda0d7c06b117106560358880809b30d42cf804d0f4600ac4cd404d832a167c0d78c35009a19ec20d83c9023e04844d58a0f04524f1c0e1825a883730d420d804d8b3e065401584352c6601349e782a9055608a40f7866f073712c4128d56112a10136015859f035e15f43968209278e070c614804c838706dcabe8456835f08242cf802b02fa526c1cd8251035e070c96f868a879308240e0955d03d2175c9f341af8e0e58720cac3c9083e0e740ca81af0b3e08240e082352dbd0f261e4841f073a1e8a11fc23f1636126424d8c1687930f2420f802b2c521c2c4cd441f832a06bc58e4195835e10d420d8adb073a0e6c0de841f084a4dcc00687a301b2065445383eb0896288a212c41f15b60e7420d81af086a00343d180d9032a12c48af441f95b600ac06081a888371dcc015899b0e6257da1e4c59f27e506beabe8adb035e047c09083c90056035c2cf841b086a115c22c809f0dbe1dcc258441b836e168a1fad17705e648321f7c99109b21cdc278913087a314641fe400b828a05443e940038d260f4432383ef00064654344874b169a4052001c3d107de191c31186930d12003499296850b965ba427d850b0476000c8c8854707ea002c4438aff0cc10fd60ac93fe80070034323860f0e96198480888871122151c00143ef8d26185c99285c887b3003444943d187b2188c34886930d124c949e696850b96350400d8511068e0fbc2259293201a00348c6860f07b60f4442487c51da6222c465926087df1a4c99293cd00220f64a11845687b31a441ebc6931656294c2368d9d00ce172c11d8511068e159434343d5929e28d21e8c0350435025e04a809707710a26374812101ad091636886c4830f10d49ae40af8b2205fc10581c080d702bc0c3806b048a0a242248e1a851302bc12282891bea387c035818709ea128421e8e0e851355f4035424580d6112c0c3406b848a01ac1448f3b09d213d47998e391cee0bfc0ac8ef2851301ac12284f1104e22dc74d82ff02b23bfa035c24507ea0f5401b83d900d610940c3844105fe0f447c482891ec10f4630883dd102a21ac40793110b4e16941eb85871eca3c0438d842b1e363b34146890080d709141fa83d5006e106c22283d107de211499d806b083d11161fa83d5006e18445a344259d360f5c750441b9cae0f5c72e43f5848a061c0578e091e82106c79d43d5848a061c05783d51c123d0479d83f5083712842208f2687eb0f546ec82451e7613a427a93291e650f5612283d509e2209c41f88b687ab106c122818707aa3e2474d804305120fd21eac3d500820f5c20fc3091d410f561ea84c100860f5c72e8def02ae3e121eac3d51cba37bc750815505fe3c021eac611030e36fc1eb886710d6010c9888815253a0f542038dc91d06294c73e441b848a02bc70d84f107b2010c6fc43f588823d821ebc61107ad0fbe20483ef26b21faa035c61107ba20544358187051236fc7bd8f611ea601ac7c143d98c2202bc70f8e1b07af21a46df43d189ee16a42d28b9b082a2162144d5f9253909160c380af089a10fc70f8e091c1e4a74988880f265e37d41228df31bf1091605784eb1c2e37e4057815905fe38020c3c245030e141c27584f707a215240ac84d305fe11f20c3c0af08d2113c0c34245830e02bc2348245089e141a122c18708ce182c057846908fa010c1ee880f26224a74223841e830f119c2818187048a141c6df886b102a37cc23e4245815e11a4281818708ce1114250841e830f13c427a85072afa1522057c0af08ce061c281847d048a0c242a442458e2e2094abe8506830f02bc2338245083611f40c3850707ae0a2420f43d78c1616ac1ec8810830f110c0c3841e85130bcc27c41878b56548441687a1048a106c01d8289061256340c38548848b091428383d7083e211c221850287af16aca9088290f0a4cec1ec847c848b00f496e40af87ae182c05783f5007a4b741ee8811102a21ac6df82451eb610fc7bd4245815e0fd41eb8245087e00f430583dd10321f244088e83051251ba122c03d0c160f7440a886b1b7e203c9868e9b060a) (ReplayFast.packedGroup 6 0x18e404b956b03621a543bd8108836300ac33c867b0b2d042606d80a3046e08e431c863d0c6604220b2c27f22961264477410fa6fe09fc24c914a8213453404280830056025c01688eb26c6545c06281090a86168426281b282130214041802d02ae098c2288543021e04243d68b2c821f055c2a1810b07d6279a085c10d098e042c2fc93e91b4a2b92084c56b0169036e05188eb046e4d8c05182390a4218f40ab80db060e0db4006813f020e1dec5518a9311ca2a3c54f97610b724dfa083c1070212271c5e7848f09322f440bb8bd882132fac247849917ee05dc60c4107976a123c24c8bb702ee2ef206dc1570146029e11c8950814708dc11c86390c6600ac3498691020e021404181570296028c04b8441089a12ac01680c7133617ccb5385d703861ccc06d82a92bca11a40fd872a814705740ab8083010a041c11b82390c7200ac08486d727f6043c9bb80a701460df40ea410fa7f617c408783a1060d043e026839f061d042600681070c7a2f040b24107820e043c1494107810a05740d88109046e08e436181572ad61a4434986390c7a18cc0158097042e18b408385f90f1609e2084c23704721b0c34886930c721aec0f88108842f11341f589e71001043e31986390d261a440a581b1010a020c015815d0eb200b411b82390d86055cab5863d052e043c2fc878b0ca604241a3850d1002279c17f898c821f1a44349802b0c5a1634334810f02f21cc41ae41b1895e18f42a14109805618cc31c86930b1a17e446786bb0212008c251824f06fa1c7a0b2c2392ad612bc24482370a4218f40068639010a085c55e8bab02ca0b84051837d077206c425585650d820b8a1bec47100b90b86006802b08ae029c2b88b15114213fa0b2c14b02ba00ac3ac867502ca0ee413cc4ab00b9085e319863d0c72375c11b8693095e055c0a5808500560aa449294df263e1e340f4854303f71a5c2fc865304a60d1c48189548363003401580850106052c1d98917157a2eac040972081fb3eb42038fae81a75ba4349863d1bae00a431c8235046e00ac3448169110a4f9c06985c5087e03f43a385430db21ba436e850d0e3e19042b785a1061e0db40d8824b122e0b844f3890b229506c6006842517822a2207ec029046e18f431c823502d217149f388850d26375c319802b068e1c2439885430dd21682069c029046e18f431c823502d25ba43498dd70c6600ac22b80d30a0217e4257862d12fd034e22b888502d2375c06986650b9e03f414982170a8503f60b48a7f1432150a069d3dd042e12bc2a140298c7a375c04d957d00ea034cb748029028e148431e8639046a08dc319802b001a09e424486930b8a15642a1843f12fe2cdc34b871f03f6022c0d880fc86bf46848cb84091fa10b86133895b0ffa5b9a07ed35d04621ab45e0837d061e03f213cd6e902a6051c47595170d2a1dcc3bd854312fe1f640d381b103760b840fd951b0f4a186a03ac09b2afa00a411b863d0c7208d40698459095e1a4434984890c6600ac4cd807482830a5c1498363049a3b4c4be95ea81fb0a8c31083a904f101d600684572dd2051c290802b0a861a5c10b85f9052610cc58493e100ea16bc53b8a7f142a0e2203ac00d01fa23940a4807481fb003453f822713b1034e014809b2afa18f411a8633028211f40a380d303d206c407e40d382ee054c01580d2828305040f492f6828300ac31986390e1205dc33c80290136054c31e808b0d7e036411885430dba0d1c349842d115d034e04586bf01a6036434582310a8603f458485b308ad03f60bb93250ee61682014c09b076e03140a381530cb2012c31e8639046a08dc319835f0a8605046eb80fd03d201943ab8a43120a0a7c9818291146a00a428f83a309e623aa07ec63d0096026c1db80c502a60d7c2a18dd7028e1964abe808b01fa2bf426988eb229a25fc24285611605121626785a10bfa1212269c0fd0cb218e4319802b0d26113422081070a3e2b9c2b388f10e3d0ede0a381530cb200ac4af86a100ca1a2a1afc09b02a6012c21a81770cb61d1210cc77b095e04fa0c0c06503010506025822d02824ce432c890481370d7c11a823713460edc0068219046e18f411a957d06be026c54a84d30eba436c62f44d397d6106c45e4219846e55f41af809b0c7a18e411a821904fe0d7c20dc227122d086614b8263134600ac3ae8dd7122e52f4036824b048e218410c43b7a7ba245a10cc73d076d06b610683b4813713640258639046a18cc01584d303be07840d6841b0132026c30f871f29d64cb499c87ed043219e434987528837012c015802d020614642ff841b095634ea0d6c1ad009618e411a86330056006c116806d2bd25c2447088eb08821c7c146895725c5134e11a8237270d06b611a863309b203140d181ad009600ac26984dd12c2050439444dd946a166c31744d3835a068c35f802b29d6134c33d861a89b30d7cabe82370d1223a4a5e800d09830dc426c96ef20264a84945874b0c1e015c3238b5909824a4226ccfcd232646e48ce803711c6015c323978b234a03a4260c44120510dc6853837120b63f348c991b9233a037c8fc4371adde404c95089bf2516183c02b8b5e86bf55f411b863d0d1200346eb83710d2612acb74901f2de2183c1af88e90e9a130426c8eb70fde086c3e387c5102e222c07893bb0bce))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4056844d016a007c056843f089a1a44349863d0a8604dc00380790c7218cc015823502b20144083870901460d1c0f481830a2201ba083c5a1000e01e431e815900a2057c11a8aff0a8618e40158107021e1d1c288871f02121e1c246951e821305e44b889ab122d041e2858349113225c450087b5206502b6056801f0c7a150c09b800700f218cc475810702b2057c57f81090b42043c285834912e22362087c63d0a8604dc319851f0c064f3437081ab003a0b643ea410991d615c42ca81090a3e180c1ca863103120b641d187d48213148428581c912e2457c1c98283021e09ca083c8eb0c7a150c09b8079047600a4b7493db12fe168426284c305ba2002056c01f0c7a150c09b800700f20cbc11d80292dd24f6c9f385a1014623ac4bf84c509860b743df827e814700ac31986390e121a4c348843f13d20d1a00fc63d000e01e400f832f0476028c22680d281471dcc09f401f8ee618f400f8489027d007e00f800700561cc43b9863d0a8601e431c81190d22113421f8347015a1c7c05180b581a608ea051c543068e1444286852102b21234006897120662844b778b06803f0db418740078c72001c255801f089e0a2c051401f8c723b5400384ab0361001e05a957d00f21a240838007003e112c21e92d502123f3c7d088db20450426084904722421ee485d4109801a1a2430581090612469a084c64726a20f6c44780db2cfa417200fc6391daa23ac0038107016a01e431c863d0c66115450f800d023a3f3c8158fa10c1e375c10c813f2572124c3b9818d02124f341fd87cd2dd2004400e801f0281047603c80b5000e041cabe86390c7a18cc2e492d5143e23ac10c8109213a46b49568b7100ae4dc2084c00d08aa124c14993e92bd604244bf4007820e55f403c86390d12113c2248443260a00449e6811d000e03a406f971513864262003c00d0296191c0038f9d0ffa3f2a003c0e5000e3e3a0a5cf9b01ca408208ec07925aa1a2408e800d02ba191c0a58fc70ffa3e620aec079001a23ac31c863d0c6600ac3448f9b1f92183c3fe8219027e4ae4320854312fe1dcc0c685f92e8618142d0414b8fa23e3c4618fca823b01e496a8689001a047402b80770f261e443ce87e30f860b1c14c8917081a052c32380f90e96415a0a5d09916e2468a08ec689023a443c1849198823b0034323874b12224152083c0b500f218e442a930500224f340838a570892292481680e51f45041e42a957d00f24b5405a8689020e3eec89a91190892110c89583272245041e42a957d00f24b5405a8689023a041c81b8fa31fa211242218613205a12ec812411da576425c8d084490886184c95784bb254d041e02b80770f261f8c16383090532245c8dd840d089246ba05ac6391daa00ac2b886390c7a18cc05a845502ca041c9828013002a25ec219848b0bf204262618542820f04240c880b514921c5c2b8845502ca0574015899b00f21a2418481070602317c11a88d30cc6221c42284bf0a8a57ac9bb829317da2fe45d8848f15a5041e0c8815d02120c2408340b5821206440ae84af005618cc31c85710d261a440a5843d0ace00cc27a8309005615c44cd863d0a8602d408384fb031a1a6407a811c8297152c0a5415d832204242b8957d0c7218cc015815d10aa4c140d980150d261a440a541b381d2297a0aec5710c7218f442a93050022004c0ae81d511d6028c0d941d58c724c1400a801110aa00ac2b8899b03220424abe863d0c661a2421e84af0956159c2a193cd016a04dc573897f079219043c3842101be1d2c81c41b38d2a4f343bd897e832318e476a957d00f206442f48fba83231a2403c81b32afa00342f38191112235247d241918d1201e40d98191001a55f496a84f50e2e182c2f3891b111e1e7c436958d0b160c247e485451f7a10f40b295ea8387208c3cc958c836755f47c6800d0c16179c44887c92e463e3a0d8c45502cb10c40514109821218e431e8855260a004400981650e7e1a4c3bd80a3279a25fa0b2c571021218e4982801102ba18cc0158695087a12bc2b3899b0ae9057631e874f0e821a4433c965b288a25fa084c5712afa18e431e8633005621549828015133604240ae8dd7029505762b886390c7a18cc01586930ef611542a180b50866130c2fc414b8abe1c7435788c70a1a158a084c57128fe442c2ba410781be416206dc0df20b9028e0bb957d00f218f405185430a16445ca8a842d06925d4448b40a3a6461dcca8b957d00f2148431e863301464f3c14982692d3a036c1978339020e0db4151951b06ed041e0bb93230ee65a74083968b14ed036e11d896504120ea4151807a81474c8c3b981772afa01e431e86330146537c5029515286a120c11a806d2e0e110c4a8802b02ca4efc4f58521016a1b6c49140a3aafa01e431c863d0c664c8c3b981770cf2545c4758521012e4c1422a8d3b07ee00542b881e10b42221452c8a13065e0db405185e1071600345d5937f1525028e2b893230ee605dc479838b11064dfcb6a40978fb64fa432a809680f355ac03c4097928a1aa203cc0a30c720214041815d0296036c04b82930eb206c434a877b229a08dc03c94df05261164229885d085a5e6c2d04079814618e4042808302ba052c06d809705261d640d886950ef64534475863d2d4e217403c897e812f057404180850146) (ReplayFast.packedGroup 6 0x12ac38e862d0d5e04dc3a187090a461904219834708ae14542c9855b00a200943c5825308be5abc1d18377210a29f2028c917094208e433885ac8053116434a87730fb1001e0148693095e1224001800b001a007c003808103b6044431e802b00a21cc418a87250e4e0d1c2b8836d0d822bec2de887327120a7460986b917f901461d482a324ce4614157927c8053001c01080030016003404d801f0c7218cc31e894d08b2235c47584530d2a4ef43b990c50b4210b424983fb01f62f046b840078042007c31c8633052600a4a8b8453229a029400340298956008414b836d199e000c005809b0222007c31c86330c7a4d741ff8029047202140a1814f0e8a07c42ce8325175a24bc13f402980060b04255869305260a5c005800d013618e4319863d00561a2411d8371067205140a884d10cda1d6421d88fb087e0c544be40218006002c006809b003e18e4319868913aa4b5c08180ff020200a411d8151004207dc26096f101f6113427440298056007c001809b017a4b5c08080ff0206007402586010c7218cc11c814f005219e433d86b4805300ac05e8601064a008435a82a903e20a344cf4021805612ac99288eb149a4ef42fc842f037d007e001863d003e0134010809b023e048400689ab005203140284029801a00a4028cabd01225a72014c29705260e5c0dd8f3e8043007c104800b0c66000c31e802b060604c40998135026e1004010823901820f24853859509960f0c89689e6804303041b896f1061200a200fc00b0c72000c31e957d1daa0f84982895925b205a4a2480130b3e1124b278fa7214e5a7447988b4801718e40058633003e008425582be8043002c010800310fe18f4093957d026e4b640b4823511d6146c0e48a0122be105c02840218c720f8200fc00b0c720f8400f957d0015007e001800b10fe007c22488eb29d201d200fc003003e077c9dc8639001623a4a74874f11d64c1421e80150a39007e001887f2a8e01d2005c00310fe002c041823700ea18e431980030c7a00ac00f83ff1456003432e878b1b59007e31e8dd7010a020c11b82390c7218cc001802b264a12ac00f89470e7e1dcc01193bd0efe008447b810b1a75002e31e8dd7001a01d409b86390c66000c015865d00f2026c11d833902a2024c992874315c21e2c48b827b07fe07dc3e6935d034e05fc0d2800b144e0a52049c00d0e7e1a4c9de94e90392249448b970f01263a3451684171309024e299852f190901e631e8dd700ea18cc00192d902d208d402880790e7e4ef40e4826480f34c94132813b0e6a233a03ac63d024d018e023885f14c2018c3bf4051a8924c7c48b40339fc6282c51c4029a22a03f420a840f2205007e0bb94df0e75001e14b829311d625e40144003801a024c31e8079000e000c02880751bae2bfc00f8fd1234213c401b83dd101e206442287e7012e46bc2098032812f000c278863309560f5c1fd91a909f6142c8da86990a8e12e2019c689235e03a41638299122d007e344800300ea007c01b84671026222c2f3401f8d1201e4001805100ea007c01940938d1201e4003800300a201d457f801f01262034019c5e7111e205c99780331f49024e03c8007000601441f18aff1fa20d7c3da40758006001c03c8051003e3f3c57f8075101a467a03ac003000e01e4028801f1f9e00dc31e8dd7237618cc344807509560f5c1fd91a70a1627dcac94075800601e400f8fcf006e46ec34491ad082603a427e891708b63502028c0031d1a0144001946f0f8a222c344806f8d7a198a028c01f00a201bc019913480df0a3c00140518006007c00383cd1d19000e0038003232e0144184910c80a3007c0194003803e000c019c075033d000e0038aff0056007c4cd863d0432375c00680790c7218cc344805101261a4c00180970bf24fa42ef888f11221e543e4806f232a3f14858892d231600cc38b805700ee00346028d0704960adc08940978d2e150a049c051000e2bfc006801f00f21a242288459012601bc3e2888b012e0a349e383532065025e00686630e2e37849344093800e007c015899b00f246547e2892d231e1c5c0748b1280a3001c57f800d003e01e43448051012622443e487e700de3f148a4918f01d2025c163829b2279025e003801f00f2003457f8689012622443e4806f216208d4180916a8127566c331871723e10146028800715fe007c00680790d12000c22083c50bbe221c448888b261a1f2403791951f8a42c48a4918b231a00cc38b821300ae03bc04993b723221e0c1a080f326e6456a028c02b003e266c31e82191bae001c03c845908fa0a4c349800301a608ec9bb854302be1a5c0288a470eed01be10d9723006a3eb2028c2a307522902014c0970525007e31e801f0ef6171409f401f8c7a150c00380790c7218cc015801f0cf212ac99283f92a2e1dcc014815902be01bc2d08099088e10bc21880510bf2251c2c1847b16d50266003801f264a1dcc31e85430956545c03785a1005208d4a6f815908a606f4062800d122e2eacb4e849911a101be2558679085a0fdc28591168053007c99287730c7a150c09b8079047600a49ed888525ee168200fc63d0a86001c03c86390c6600ac00f8339166e1b7499c87ed16122ba444b84c50986156c09e97430e1216542a880290a46028c42e8099005a26b41d3401f800e)) (q (ReplayFast.packedGroup 6 0x5c419686cd0e3a29c4320822508c610fc3fe87f92caa195c1c08253178a0b0c54841c38416011c11d8625000605bc027804b002e004c3d188a7042618ec0e18667279e23ec22b85c50ab9084e001820e8417000c45387a3009e012c00b80130416083e35c8a968417000c0b781c30cce4f3c258855c83f71de431d832c83ef0bfc4c7403b83ee010c01d908a83ef27bc8c740519116014201ec03d1d6e3f14018905283cb26ec1d4403980720fd20e0c1c1067e2a5a0e0c6b3038206f20dfc00d037e2a3a0e0c339001a07040ef832f009a076c0408c61047e14d42e1887510fa228c4058ba507962eca0efc00d14b50756499837e838702d4a7d866683831da43b28bda837f2ecc1618bbe837b003453241b3ad165aba0d8c4b10862121a0ccc50b2ba2156caba8067011506463119706825b188c077409995ee35441618cee808307140398b7880730cbc17f84de804300e47fa8237008245d403a8021000648fc4b587c10f9602643d14075808200e47fa823704c645d40cc923f00723fd4a3787c511161f049888b3124ba01d49248a532d4e493c22d86470fae5484211907d0af2064203ad1c704c645d40cc923f1662010c92e860f041e18740968075249d04b61319175033248fca3787c10f96471c096830d1f62377404c8441014a23cc3cd4199804201020c8c44d24b505e60c69302808300e47fa80412ad648fa020c04124b902668e380391fea0a64a6f8fb12d4e4922031cc2f2ac1010601c8ff5046e494c346800d07a600e47fa802b0f02471c8ba87dd054a079404396a723c6493c21784790862018c04c4039a2ea010491f925d113a494c01c8071001a51bc3e2888b0f824c441a18b3108821134204924f24b608ec92486470fae5ba42bc845b0845010642a8039801a45d483e803124ba183c01c8b7100421f14929888b0f56493c028844324b500e692e923f22ea183c006907d00e2037c3dc889d0482493c929924909222caa010c44b089210f420f400180420004020816322e2112c21e844902f200e2020c01d046e000c0b18169000245c48b58fc1011201044008307021a1f3c8b981912dce4f3451a847306a6199c60682da83231fac4078819108a1e5c111936909f655cc8b6416386120222000c021046e0054a11800d011200040b18fc11d1a3faa0b1c413061245aa000c00d0112058c074819122d600043f5419182c6184c32241639f82557c7f540218112008430b81908043189407782150332189400e82310cfe08dc05c816303c20aac01081688333022400a85ef260a06465408179821a20020b2c62501dd054625b8e8c8263135425840b980d208d40f781df0c4a085411b813702620544ab981651002051c5d680b901de185c0a580bd0a2502e631d956f029602e4142416580d204dcab98151046a079c0ef8237026a1d5c0f7880125c605bc0a382ab175a588cabe814a82a304d409882dd0d4a17bc11b8003046a18940b2863f02f205443aa4179826a04c416e85ef039255bc0a38177896e229a0b2c13502620b640f381df0eae000c0f7824728a64f3c09a813105ba17bc31f8963028e05762a0839a82a305bc333414ba5e224ac3ae414987ea13c40cc41458282037c1e7414196fa3f0209fc5af05fe27da09ec4991a690106020803f2dc104ee2fa85ed01dd047600187a30de2000cabe844908960c1c1d4802b038e0e840be80b503821a1410584b082334eb416b41138cce043e16b80ee821711d41e841098dde1df2083c34706ae197a07eca2f2b5903d64e4857b0b0a29aa079c149106a2ffa077c0030c7d0386a8a847e816b1c3c33340a3a97a08ea01cd173011203d49789177209e22cc8b7803903850226051808921d202d422490e2816b43c4051808921d202d4226903c816b000c00680b52159034e36a96aa816b51bc74687c1262202d427590ec816b028c04490e92d56116c21f952121cd028e051903d21de43c4856800d011243a40d090e7087a0a3c87140a3814643bc85682f121c5028e044844b21d1022605190e30c2e022476a903c815b55ac0b44093ac6623f49f984bd0ee618fa044c0891f52028cab590e2811342b4044860f21e1022600680e100621ea43b384bb0f8e1f143cf88410fc6222c878868d01264d6cae586610cc60b2420b80890c8607fc1c691bf11563a7425240a3815a3ea4878800d07a6028c3dd90ac815b43c444e90ac8147438c208840521da439473090ad15123a3204dc353100102661d8830706a6215c49e86bb05b21cfc082851a807b00f401b80431f1d025e04b82ff136d025e7e083011f49024e070860f165223043e3800916a5024629a953080f31dd4a3440758c8e0f1c10d82872e521f02037c00d01be072a028c00d11bd00a636a84b0804311743ad401f8bca016200cc6290525002e385857c800f037c51b40038c7a001c01580030e621dcc9b28449027d000e001800b003e001cabe86391daa1a0453388b4800f002c0018007003244241849192803318f40068007003e002c001868900423a348dc90b90c1a01041ee86491026454444586630e2a00648c296af07460a343fa972e8043001c00580030042009627b90b88043003400380030d1251bc3e2888b00de384a003c00310fe118400381030042000c005800d0136007c31c86330c7a00ac34480290d26) (q (ReplayFast.packedGroup 6 0x20dc2324071961e074c3ba820d0bb212245878283056e0cd403c92bf1b1e14f46be86c7086a2e3c1018285077e201c40487f10f661e9c39680cb073203b466e807102e648ac0cb8caf02222962142c3371b1d032e58781d7019a032c6ad8caf13ce0c6a141c76f0ed2362495f8d8e827b04f458740cb8196033419a8a051ab509ee02993da8347142c0d1427989d63c12096c617025909de197809705fe0c048598409216109ce3b8833f0ec109b61cc88ac835b04dc0d6425d841a14f4aa34241859e245a0fbd35d0bb6048c081810a814756449d986f680675bc43de82e50065021e04380a283cf537c15482a709621d0451441dd852623b20e9c2bd01cd073ea07938b282507062b981d31d2506de9728c39056e2b520d9c01702fd06be2fe82d304c106b6029849e834f1be499093fb0d820b2c9ec81ae834b003407341a387f60ff42fb92f882ff04040bec0530245039e07383390f46039c113816f055a07bc192817d182e53043a394bf299e05fc60e86b3183e10d4af0872682ff05f460b886501cf05fc19f81a301ce1c1c0be8c1717b630743b4843503b607fc0bf832f03822e940d288091802163c3d995071821039e60e817d182e10d40ed8bdb03fe05fc1978bbf01ce2f2cbd9880710060b343f887f7043e0d2c10e823d11d906960d18cb72d85068e0bf8c1f067e5a920bfcbbf17b60cc40be8c171802068c2cc817d182e30040d180790a4205fa0d1c6bd183d05fe0be8c1700421504b61417d82fe2f6c0be84db06622efa0bfcbdb183a0cdc0bec17f180216042bf817d03b505fe2da823f1d0e07041c3817d809a307a0bdc98f03ee5b5a0a6c80105fe0902090d3b3134606b208fc53f02cd03ce02983c881af013421a97828183280c0ee40bb856e0cd2059c46d08ad01ee47c8f9080a7014c062807b052e014a03dc1b7037601ea029c0530006047c0908435041200ac059957b037602ec258828901ae1c341f8814d076a00a43ab40bb8412048402680b3023e55ec0dd8003086a030411f80532846114c07980bb02f605f41bb40bb823e048405d417d800610d405980c1047e06ec2828339133105ee8419263230249ec0e791e681e7194432684370276199c19f83ba818306ec08f957b0242508c08f812104da114c42e80bb814a0972059c04d00a60484001811f086a0824015807b036e030405d81f90a720f0406b84b12ac202cc09d81b32bb259ea059c33f09b61d5a03dc0530242508c001811f086a0824015845908ae12c406b84310a11014e026817d034a068c029829706ed014e01581210e66014c0f481e70bae05fc0d281a3034e10d40c680b300f60034079407b886a07a40f385d7034606940bf818d0242508c0d3802b0e66014c059857500f605f40bd811f08ae0a54237827714421e32059d087200e00c40068a69016601da134c02d04521e320e0c3850706076a02fc16f04d21bc46068235027605843d194df03820ab42e285cf0b9a035402f93cd04e60d8454d842b2a9a0e3a139c1590fa909a611a88ec845f0bfc3cd41f5802208ba099c13303e9038e00880e284b300d43d4424f8a4209ea04dc09b060d041e4678323020d090617483012155084e1e782ff0425088e1d0804d073d083e5628497158d082e1c88ad883bb135c809407595ba32641998d1c809f253c0ee404b8096004c3fa8945140a53b2017c4591656115a00bc0170672013a00bc04700060484027823b044e00bc0258013002e04ec1204017805e012c1498297008e08ec312804f002e01d4327824f01020e8a03ac0470c76013c017804b0476089c0098017128a0962027c02f008e012c0088121009e0cfc31e80750385013e090802f008e012c008804f04761894001823100eb01d42a9404f82b2013c090802f0096000c25685530779013e107802f009e012c0018235052e0a4c11194df048e048410583a284a736241618d008447088c09d802f0006012c111801304830da44f94223867e083a06dc0db1f9d085e17f8216841f011c11d80110c4a08c4017804b0526091c0908297041e0e8a10cc2ff135d085e4d880df04270ba4826420f800601d20a5c14b0041082e25881b4838708ec312823080eb0044023823b0c4a08c4017804b00ea18ec1498131849626f203ac0110c4a08c4017804f0096004c14985e5053e01d40da84b10b321dd44e84075805e012c14b80cf008e22a43048c0d25ea04ec0278013002204c40e1873f0e46115c216942727c225fc03a41c3809a011c027804b002a004c18a86af0316022c0e18021135e05040a284151099070e4f3914b04fe23bc11280df0a5e280c809407585825454093802900ea03c44f34131a8ea55cc66540818da618ec25e402f8006229c107833f008e08ec00187a3044e00bc0ef88a703860034630852f00422f040e180470006229c0178c610f46013c04080fb005204c4078807f2ba10206023863b0386000c453802f03be3184297800d047e08ec312816f009e012c00b96e9297a2bfc36884bd010211b422b820b075224fa105c1bb127d020600697012c9e426c29b89a6805f070c0238003009e0044453802f18c2084c4158ade805f12a40b781c30006229c3d1800d18c2084c017804f008e00449e696f1203e183c10d87c1261a012c00b8015022218ec2aa808103b61de414c86f31056) (ReplayFast.packedGroup 6 0x3ec48e78237201e015c0034127820636ea08bc60f252d03b6076823501c903b60b7800d239e463c05d829929be0ab40f081ef01aa020411c816d201e015401a88630c3a4f349434081a31e48ec17e9105002e0204172921881cb48ec06dc2ff231d02ee00187a2814713ac27790b0812b06dc618890d036e3342049c415004102461238710810304044828759144901ee174916280eb071c0c740598962113495f403799da125456c40338006039a002c625000a03ba016c85d0525001611a80950126185c2f782150e2a098c03a823700660a64113822905b6016414685eb018602f401680370002040c025895b2dce113400285af1d1a477a01bc703135e265cb778037133a4cfa02cc03305260a8404985ef012a089c16d82290c7608dc00180750c2e098c02c807b029600bc38187050e16037c34f84b715d901ee03d870b022e064ca8a81b480f700bc381870501be05244d7405980660a4c15082370c2e00f404985ef012a089c16d82290c76000c03a860904c6012c02c8117005e099cb73892704361f1c40b854f04310166244836d0f7a0084b74802f095215c4385869f00f612dc0a28e87161900ce31d80950126185c2f6862501020a4c04895a5122e016422b80a30065020605d80930bde245c025814d01020b6a05dc0750172024c2f78625186a580405d93f306524d7411840bb812617bcb0086250bda185c03a823701761134025891681770da41498091013a028499c808b297a052a03ac075009618ec20d827e80eb024c30b85ef0bda02ec1498075046e18ec11383692b4a008c4ae9339297a115c2cc81270a8603b41b840758c4a17b405d80910526024c1b58237012a185c2f78c35000618ec03a80e48123565c1b4407585260db408b807505aa024203ad14b00ea122447784b108ae1dac161842d12da04c42bb808d0612036a098cad11a25045e39187210e1617141d2802881cb18ec8a5827f01760a4c049836b046e185c10a803302d208a42148017005a040c4f380c101be089205dc0bb0103089c00186170bde17b4226808127e6515a05dc003012a0a3411b8617042a1134b19863b018602f419582ab04d22214081813f13cd02563968297089a024c11a85ed052e0a44ad682270c76185c61a82630096282413f899481270e6404997670481024e1cc872d1a4e012a040c11705be4dccb00802306d2113405d4033846a020411b82150c4a012c0498003026218ec072822d006602540764131846e0854312804b0126000c3b880e501da52f499c893d022f0e6450687f481db1ef417f96f081cb18bc19587bc812b52f4b4084e5127900ce11b842b0dba52f401940818c4a03bc4ef8399046a30d404082312b5e4d740a640818006085431280ef11fe012c22682930126164c4ef8399046a08dc04096eb12c600643a897b71ae611dc01184cb011609dc54485fa8127185c22480928097189410a804b0c2e03bc47f823713be113c1cc8293026255bc04a808101970a2c3a840958c5e56bcba8404b800608d411b80950096089cb7484830d0a17ac12583e90bde18ec2f580cf04c61c5453182db051a05340bd803d08b2084c715870b01ca064c8a587b1096e26bc34689d680970254a5e82350c5e012c1cc893d0a7e0e6499c93730dba000c606960100b21c2c05dc3eb0571012e11a94bd0c5e4ce403696e913be0a5c148813b2b5a1bb40258306812b08dc38980ed022e032c11b8713046a189410a8399026a07840f7813701021ffc149809505fe0c2405d8089002e0d3a09bc003026d04d611a823701f604d43894137981a02ea09ac2ff0612022400b81530d35045e0658237046a1894118801d022e0e6416c87be822f1c4c076c3050501032e0678227046e1c4c11a87bf05fe53b400082d881771c4c3df82ff0612580404440a38b3224ec38540919676115a03cc253161901c60d28d0300e20cd415b8b0e80e301c41428cb9066232ba038c0911afa028c6c780ed101221e40388b0f01762e3c0fe8d890a5616fc2b8807880e3028c05d8b8f03d60e142cc8070814702ec5c78385012235f45878d350146362424c85292df9028e092833f012235f405d8b8f0056364406597371b12201c10692bf185e21942a087790fe232bca9794dd245608741658cdd0e1e0b5c0c28d35014618ec22487bd010602141f384e703e22d14a04409181762e3c0488dbb096609cc6c880cb022e36241228d848197364405d8b8f027a07b2048c0bb171e363c3b480ed101221e4048820d1b12032c10085351a69047e3ac82928123363c076880910f21da40488d890a7a20e40f14091961e024469a40ed8ed202ec5d28b8e81772c3c076804d1b22340c1018763086a065c6c485710b8221f44059569017604dc681805304120cbc08f8284817710d46c48d351afa14a45878d03040601346c8876301da065c2b885c110ea214409a8caf10a651646ad83e3017600a41734135886a014c10481350672059c2a18cb90571065e68184351b12014c104804d03a6065c6c2910b018a229a0e9c4350195065e6c88b0f040a54dc438887d0fee202c0068c0129e627d466e94d92ad103b602480cb827a362203ccd8905062c3ca988d3480e30a0c5878203041a4afc03c87750bb234d429e84891afa01c405482b509520a1422b8d5b077e107406683e51012)))) (q (q (ReplayFast.packedGroup 6 0x2212071c0e31622245c630878b0122537c67180d7191a2b6406e80ed026233c2076c17303fa19ac066875f0df2394c2718ceb1066339a071c9170122537c6718037086a12c44a840d7922e32e404880ed01c616d406b40ed81ba02643b28091162203b466283ad01ba024448b8a0519c619ac1138c610672045c0d38cf081db3184076891681c7026448b8c6101c602440268cf10d62315a071c0e301db091ca6140e39622024467580dd15b2245c6308cc51ca6045c67840dd812233b205fc01d01060d8c4b380e28123318448b810501ba04d407682470bd621ec55f820b019e2be41c39569100e20243f887b3017e01fc5888c5715de541ca6e8af105960242076c0dd026a2bd40828917159e0dbc07685eb10f62afc10597b9100e1fc4915807f15dd03b606e8acf047a03b455f820b025604d610381ff15e610d453d412b859a0dbc06e8af5028a5ee457c8803009a1fdc1a58b1081db245c65c810481bb041448b8203058603740a48135025608f465c8ca1066205140768d52828b0b34198836f069a55a2095c149026a0b0c1018105122e17ac9e7887b1a523284066833102562e140268d532aca0592095cca1059a05cc0b34105813204ac1618145122e041408b8c60820b04ac161820301320cdc48b82991942057409a836f059a1accbd98d53100e200c02681370fe21fdc588955524560d2c082881d047a17ac903415d825605261618c61122e052406783871aa504ae04c815d02560cdc4ee80ed809a04dc0768b1082bb318448b81172f9904ae088827f02ba05d416186f5157e061404c86c905863494630891707562e9440388030fd20654095866b159e52ec57541759a4a026400b811118c2245c13f815d05862afc0ba82cb020253b41e0824701d60a9c588821d174a558c10f4175957e09fc0ba818594f601344ee41759a4a02646308917174a201c3f4812b159e09b4be6412b870a07fc09589ce82bb09fc04c811118c2245c57a8ca1040605740ba81492f6604d440382cd0d661fa46a9830b009a04ac588415d95ea005c6308917020a0404a768b850782521a06ec01715ea318448b80dd02020f041b1874f02ba53b40a49487070a2c420aec33b0491037648b80dd044e067206ecaf5122e31840ba8149026a328416680dd02e605720bac36d06de066c66b40dd867e3284198920301ba05760298b8481bb2bd40a4813519420cc40888203031a0e8c1398d3f24560d143f980dd03b104ae1668173070a0cc448b82990132349436497b32956201c40183190fe21fdc095831704860d2a082c2cb05861aac6508d250132245c01581c9070a2e940a48807026a0b6c16c87f102e648ac2fb85fd0bde0074082813d1a7e0ffc5734117844e281419c969b27f60dd43c5842b03ea00b408b414998c20b0c1018917048e17ac0a4887b194205746a2818901224f2c1658d5306621d8c1df88070fe253740b2415d98c20b0c48b815d03360e646a9816d8d7a315a0aec15d162205d41618c61122e091c0a4887b194252ec69480cd0bd6080c165833102cf0d140b2c07f1a7d057648b8c61072e0b120a4c099122e318416186b3019e354a0a2c6b31aa504de026800318c2245c0678a09065e2c4414c800d067e026409b8abf15b256fc56786c9059a07fc1df8173027a201c404880303a20c6457587f1106e1fdc39c86ff03ae04bc10f834b103a1e24235413780060134588832f18c2245c067833f01320ebc50481fd026a05cc09b8c8d059a04f46718145019a599c035c7f100d50516001804d16220cbc6308917019e0cfc04c8135026e33b43b28a09191a05cc166813d19c619ac36492b519d204bc6738145041a14f44274145809a2c44675940b18ad04f6a6f93cf043a08f4a96821e826f000c0268b1118c2245c067813503fa0cbc19f809914120b0cbd98ca1100e200c16687f10fee4dec10f834b1a8a087411e82a90e820c52098c33f026104d666282c319ad04c63b88003005618ec0ae832c822f000c08b833f0ee200ac31d86350c0e09ac19687252d825aac12841178472000c6308917022e3034067956b060e053416d82df020a21bca5f816718420a340da8ae90b8a4fca08bc003009a2c4448b822704fe03b6044811b18ad039639781148147028c7d684ef2025018e2448062814713ac4e04025814600948c940db935e10540a0406187320182052c44512b901de03b800907b1020630b816480df185c077405baafa001a02bd2f502f500fe0d7899305bd00b600b8904800f036c91d8235005a001c07685eb239e00ec8078055053205b48c78259001a00d443185e30f8a222c94b806f21160a34582926280771b94b53402d81b600b494a923b231e05641849104805b463c91d816d0472403c12c87c70f2a08d48e780550006003419f8b41146e32d42998b4e800f039411c800701da00ec0548453052600b40528945130900ee94b918f0c1e0034807803504361f043e5928701da422c01d828d23da29148e7823505fe48ea01dd18f060a498a003d18f05324a1c0068117000e48ec11a8239239e403c02a8350800f463c08b85bb000e4a1c006832f0076403c02b8b57164500ee8c78117053200ac076800d008a08dc8e783750c3a016c3008863010200fc0a79104800f463c01d908b05324a1c006811704361f043e387cb0f2a) (q (ReplayFast.packedGroup 6 0x1340208521011a16042de8873271247f407980fb80c2009a046c49900e601340208003004e01c4046891519fd02362908c5d10e64e2443887f70ed6277c1cc836d011a03cc17a937a81e7277c1b687711992541c18a8ccc80e7013402089df0ee200340ed839901f601cc5b78a7916ce126429f8b7316ea58bc18a8b7680e703ec026852113be0db429f80370006057403981c12dfa32e4517833116c200a453a82e701e503ee0268b79009a2a141618003172d03ce5b18db716b903b667a8d1718762b8a075c3e3145e2a9c04a8b270ce65162073c1a901d5038e5b280e280cf07bc03340cf8b32033a071c1330291019e033810a81ab26c40a040d18452060203ac0530279009e0018075067e009a050c8770361026e0068683152101d6001816f0f4601d41898aa5055a038c114808f01361e3c0a6409b80ea000c18980e30f4605bc1568229011e2a9400680b51782026a047c01700a6022c05080ff020e05140c5407580061e8c0f481ef01aa034403a888504f6005c482823b25c6089c0ea407580061e8c06c80d101aa0034073956b046e00dcb9e8075011e067c09588a7096e029e17f8912811f2d9479480a680eb003400187a301b2039c01b973d02de08dc15496a701a205d4042813b04be25cc0768b65014e034c258808f01e617345e081e500e903b611b80030f4603440ba816f055204ec12f89732ad60354006819f02562f040bb40e380060c4c3d1816f055a08dc0b4852700a6005c114822b2afa052c31d816501c655cc367802f1b7603b40c187d881c705bc00187a306260ab411b8169002e052c0b881652afa00dc11480fb01c600a40d8897702ba241427683648297000c3d1816f055a08dc0b4957d0626003402981db0a4e08a455281951782052a0cac003037e2a5c3648037001a55cca3a81df047e2f04b24418382d2014c00b80030f4605940148401260636ea0b2c20d02ca095408240738872125c0ca404180e607140c18040833b13344c6407b804208bc03d40db85fe036c117419b86020bfc85c419781420ee20cac499150d064e17f83012161038eab084b100b60f4c0714031806245ea0c7cdc50059063640f810d1449062621e91d30961061600b810481bb0374003418384062a12071c0fb006d00ae01580e2807f00ac01f417580560f9a0b6c02b0e01059e015826882cb00ac0fd40b5805602d2005c02b00150576015857c829300ac1b94145805622c209ec02b0fbd04de0158748826b00ac2b441318056139a097c02b0ff504ae015877e825300ac38441078056060a082c02b0df503be015867c81db00ac25e40c780561802047c7a3018e537c52e405f80861c5c27880ec80a3000c0288fc301de3fec0478fe912d61f1c40b861500860f7423384eb200e4014693805e811f0bfc7e140519f8640040478ffb00864024082900708ce01444094105820a041c1798fde820f40247ca81071a92206208bc6a71c55041e0478ffb200240247ca8615008637ac12b93bb050240142708a17200504160478ffb2002402417f8fe9088e3ffc0218309022a041c137408f8612023a077c44b089210f47ca9009022e401a055c2f3241d00c68c48031011f55f408a4031806246142778111015621548c381c713da023a055c0ab003204b2055c031230a55ac7e180ab22f9023e38b872d172100c6018885520a100c6abe80a92ad63f0c8c48031087a110c4fd9187038e27b43968717151500c68c4860b2afa045430b956b1f8600c4054917f020a0f1c0478647230604a40778081025a186489d8ab30422577a094c6f1060245a2082d18922fe191c828808f020a548489f845b0a8a068ca118129002a460426784cb00060aec6064105a0a245fc04781051059045e0d08ffe820f13ac0ac9004820b1e841ec40ed84e22292075c1ab08ad038e042820d0106139a06ec4e109ee449206bc0dd20f608e47ce86fd01ae426c0ac8a8281bb0bfc82b40d781ae1054b77905681af415c02d8a3e819f1dd42549444819b040408340ad841e126424d8cbc8157103c01b40998e4a1f3c3964019867e0062048d751006d006600c806b8c2e55bc0564019889e14fca11956b2afa11240088885088612040358003047600640b7406b8a7e1124ab5957d110a508c0088443090201ac031895080d7545c3334037800600dc04c809115b2318448b80cd19d6127403585210d6636bc6788873009a033c9c48b11198a02ac62b406b81220334675803701ae09fc03588f9004103360488037122e318406b8ad9013210d458880cd019e250a066c1fd041a10d413f8c8d198a28244a082cd02e633c409e883919c614f4066834519cd01ae01b809101ae04dc4a14037867e00dc048804d02da33c201bc63b01ba024401b8cc5162205cc56c81fd043a035c64683af18c2245c166806b049626f41d1899e80d717ac9e7807f19c6339c06686cb025e01ac18e4037922e0374114822b18c2024401582472976338c01b8235046e18ec38780eb1622315c08d80e3002e586c458891881c702240b48541096209f206ec91718c218ec04894df19c600dc06b8c8d01ba038c088801703e233141668053162228240768ceb0ed61ebc0468cf1122a33a2076c09115b207f40928c5717ea33c2071c33f122e31843c5802b0eb60dd404880e3198a091ca2a82a707ce) (ReplayFast.packedGroup 6 0x185c378813302e204b40138855052e0a4cabe956b001e0e640208189014202aa020c68f012100ce08481650b8e17440488a4714cd004eabe86172ad60f4c0068625046a020403583e32dd252f403680410a4255d43758855015214ec0a68307260a0b2c1b680130066060401b816f0832035c1ef80b50226208406f94db013604a43fb937b1539004e30b808100824c1400982352afa053442a8625014a1fd404c87510ccd01ae11a957d2ad601ac0b480a9846a020430b844902ba112c312957d023a053414987f50132032c33340a590aa0a4a035c23507a6029430b823501020104abe814d060e01ac42a800d052606040078a33075101ae312835301c202640a58666808308d4035403185f6014420a82ff006100e671b87cc8017009c0ac801700a6055c0cf93032afa01040548227045202b40058293089a05c4002844125ea04d401c813f00e102a60ab80410912067c0a9805302b2005c088817701620a4c054800b000a059c557814109521d12005c15705220a4c020801700a64c0c31d800b00b205fc09b40b1833e055c0a981470eb202ac05880bf01a24b8a058c3592c460d4c3ab869d000102ae130948f2f56199c09d400b8dce002c05a83a280e303d403882c31395029602d895080bb003c95f843507460ea41aa8353017a030c0bf820d018e07e402e80d90095017610680c703f2032405285d5025e01741198194814b148442a853d099a1adc1f5833900e214b41618b16813f006401b409d935e08644d9409982da194c09482f8811702cc03c408580f204944a84073813a065a032c2ff0155018e4c6830501c9015e1238290805303740b081cc801f16643968065257e1dd4a34800f0e4a58cc16a80cf056a00a422b84030552012a014c8cd0aca027c343400faa7a019425482b50eea51a403187252c660b540078457119a159459d80130046027c045882f00ae0512007c4350eea0194034953d09520264392963328d2100c00780c3055200a40a64069a7e64c82032c43502ba001400740578e4a27fc1f5403d82360de200fc04902b5003e3ba89ba800300041138027000a000a004c0a5052500060b8800105b61fd40134001846a05c43128a63046e007c01b8081027605341098017000208c4317801d00d20194127807b004e054c045829306b201ca000c037046e020457f803d02e2089c14c8235010a017c05c80df132e298c00482c70d1a015c00089af029a102420a807b001e5b9c1799206801f3674b74847501ce12a4007400185ba4bd4000405780ae2542004c05f01be00dc00687e50fc21e7c3e180b101f20964004916b22de5b9c1598d9d22e1021611b8171046a089c8a580df042e4bd404b401b867e08342a08435003605a42d8818502d1006e1068541257e30bc21a80850036038c5a2844d0e8a154c0c1401ba57e30bc21a8183089a0932008c0110036020c08241998de20532001c00313e503ae00180ea8313000c0c440958006025202cc00300b1065600181e680e3000c038418b80060772050c0030141060e00181bc8213000c08440d38006034a05bc003016d0606001823e82ef000c0e04171800630320b3c00314610596001850e82b7000c188414b800618a20a4c003154d051600182b88283000c561413d800632d2099c003112904960018b00822f000c3be410b80063122083c003190103fe0018ab681f7000c63d40f380062d52076c0031905023e42d816680f3000c258404b80060ef2007c02702b24d74149829702ae005c047809d01b211dc4828ed30386199c0074041aafa00dc00b80270082116414b829302b206ec11d804b015a00a403c89a68083009c020828d002e00dcabe815902fe08ec1ea87be8083000c013803702220a4411e80ed0ae206e4223819f009602b451881c100f216840208381012a0bb49004079800601e2076c0030e5a009c148819f015a0d9a05fc017120a4b8a056c159002e02fc14f808e8053014c014405d80ba056a053c2ef00a1023611892e728ad01e661783bc80bf017c7f580790222025a03cd57d0111017e7fc80791f82017c182805080bf029c7e0808d1fee588c02f8fd6811b029c04680791f820c140289623067a3a32046ca51011a01e61e98078811b111c7f7844d1fe2023405382ed07a6114c1e980a714aa045c06a40a781120c247e0408d937209ba03ccf931f8212d47f5860d063e2dc474687c10f8e1f14988881711162954997854f09d602247fb802103323fb42028ff1087e1714b018fee80e70d8c31540638a7a51a2014c1530e89006619f80790a8200a4039852113be1b9c00180a7023602340ae857100320cc401382c30732012c9908cbd039e322200cc9df00f21b9c29f854100060db42908029014e01cc08d808d0032057438587210ae201343b8937f0112055c9ae86272e76018c3428ac2803300640ae40a7858601c2046c54109621b9c039852113be05742b8870b0d0a03ec08d8ac3039e025203cc77102e21c9400c85710de61b3436980030562049418a84c9011a008425b807100f20b0c2948cfc811b000c0468499015a0cc4079408d89920134020800313be0db4053807100f2446c161971710e233fc5e98c910fee0e64a778cc880531484046853f1a12000c0ae8ac3197228bc64b80292a2a03b2079c49b0006345a046c49900e6))) (q (ReplayFast.packedGroup 6 0x4c00380b2801b08dc009819f0a7e0034059403f8c7618d411d805f010e210c0278961007d017e009805b001609dc04a405780be024c023401180ae0042046c2990155012e14c808c804b0a6402540038532000a003c007004900fe14c803e807700ec00840bb8aa6004205cc0d3002102de14c8444816b21bc00840b3853217ea058c2990b6d02be0f88010815b0dd400840a9853205da053c007122502962f580108147289400840a19442004204fc0071319026e003840a81330a644a24095800e5b9a048cf730021023e65c80108113537c00840818532052203ec299028901de14c814080cb0a64ad64063853204f2030c0072e01016e00396f080b3001c3894055a97e0042028c00722d9011e003916a8087001c8bb403d853e004201ac00722b900ce14c826080531a14008400d800e06740a64009926a029c20a837a800f003400380130066014403580290bba002417586368013002490882f7240900ce0038013001a002402382ff0612053406a809d0066002c07b84b72b8a00f2003c009008e001c0098235060a24d405387d515fe15b412c8043001601543e3837b0f2a105403e4007801a002400980590016018401a800700ca177433b40358012011c5168e8d2b8a0302003c0610026016457f800b001a002401a821b0f8e205c00385dd1d1a227c46a844d26da040c078400780c20164b118013046a001c226844703e6016a003c0090016262c0068aff006a086c3e388412c46260403b806300b6001c34684a680ef00d4b1180e900b6018e22088490e2e0a1a030c01300b22bfc005800d0012011c75b821b0f8e205c0318275159a01945ad80610012011c56680df0bba0fb446a843f159101860318009008e018456640658012261a031c0590026002c00b8009008e018c51685d310620304081817c80c70034009805900162bfc0238eb704361f1c3cf87950012018c2ee80650a2d018e0238eb704361f1c3cf879500c50186009800d15fe011c75b821b0f8e1e7c3ca80610bba018e031806581be01da031c0091311018602c80130016005c57f800d00125ebc28b8ac11d1a037c231817925710166009800d0012011c02c830920661084500828f113a0bcc86e844d21ad01660068009008e0c24819842114020a3c44e82f321ba435c81d87b9087e4352028c04700a20bdc02f403d8012011c109806501b60c7c04e40298012008417b82e524290026009803d0052002411a80590202018400b891e80c30a44123833929d901661828309022900f60048029008e08ec1148227060e267c080818f002e05bc04740298052002401e81b30672018a01ec029007a59fc19f8170807b00240068e8d168500a601480090dc602ea014c009060e0404058400983660024014803d006e00340238e8d01460fbc209844d04f100f601b803d00b200240148235004e0a34003844d07de06540a24007800e105c4a94029804e00dc01e8009051a00a4226805d00f24f3c01e86f1009500a601e8047001226b4146800d00c23a34378804b031a17ac0144061801a00f457f8059000e03a411a81cb00c10026004803d010208d4006818b10ae44b47464081807a01fe3788171046a062c1a9825b05b5002601e8aff00b209643e087cb00fe08d40308055046a00dc0c5835310ae088c896814529be1e2c05b8009000e05c403c8555001e299a03fc03d15fe016412c87c10f961bc411a813b02e2018402a800983160d4c11182db061a002414c822080c30c248604059808e0c247d6402d810600b2023c013047201640a1814f004e006c0058047010604ac00682ff02a2027202cc14d008f00f4023817e807b0bfc0b1401b87e6047a00cc059052d004619a801b187a006c00c800f2b9200f400c801b02162aac106854110ca0cfc5a28011184a18d461f83ff187601fc621403d8032006c29985251896310c106833f168a05aa00cc03d00360064625806106da0224052839d16960e6405080948033006c55580ad189a006461e4061815a00f400d8c4d13be02a435c8334807b311c00dc01b001e027a00dc01b007a02a463e403d807a024400d8098807b00f4629833701221db40bb8ba5101221e404d8140807b006c21a803d009a029463f403d8102006e00d804d015d006e00d803d00c2027e04f80ad157500f6048800d1519006e048801b006e125c3b68095015e277c00c836d14e605cc01e8334803702b400d800f156a0064629401b803631fa04fc2c301230cd405680ed001e03ec07f80b301e6024404f8106816702b402680ec8163005c09140af815a313407682c3157502b635e83348153312c083809985860262052c0990102313416180ec81435b3419a4099957203fc3b28aab066e02645398ba5101221e4556809b8a6a222204cc081009a2aea048c531165d02260068ba281031acc09e406f927e01ae005830680c71f540e480628067008400580888027009cab5957d00261d54019404183360082019c171025a004cabe86172ad600cc020854b05bd00ce09680132afa55ac0198041949e00da019c8550fe9004eab58033002608ea019c02710aa55f430b956b0de20a4c14b812d02e204cc0358033021e0d6c0378081008101beab5957d10aa1bc40138297025a05c4035803300de0a4c30b810f06b6046405783a281030624050948e80d7) (q (ReplayFast.packedGroup 5 0x340038171073258040028013001601ec04e801100050006000800d0016001c01b801302e2005400b967f0011005e037803100ad00566e2800d02aa00b49714001800200340058017002600dc02d81550286020c0a7801b120a01ec04e8003880e005417480348003000c01b800d0016001c00c8013000208d403096232dd60f5451a80cd0242045a00cc06d0016005c0aa8143029e006c482812b02620f5438c803c800700dc006800b000e00440aa801300c2006400e96230006029200ec013005e061c0454019801a00dc00881550016004c03080070376113400180ba802300340058017000e08ec0a1801302e23c94029814f25ea027403d81f7082205ea006c00d0026004400c803712a20104208801e80330034009823900c200da008c00d0026001c00c8239046a00dc02c8021004600a4148801d004a004200ec623000e04ec0b8937305be0b6c03280fd003a0c840448603012100a601b80130042008c0038059051a0094052402380fe0a5a010d033138a457a00cc00d0026254401b8019012e104c00fc193008d0066009800d12a2001c11b830702e204ec00f828d008a008401b814d0112028c00c8084803f25440a6895d05261fd4011810d0066027c044801e8033043404f8048801b0034226800700321cb40148003002100a600380190faa00a40b8868e8033004c0068019005208d42268007006e00941468089014a01e402e8970805300640068307051a00dc02f80a50043001c0124019801a001c0b88239029a0c1c2268441051a008405e80c504720c1c0a68013000e0e64a198175021a0b4404f801880430b6c01280548033279c0388042801b001c0068293052e04ec0b88013003208d4010803704ca016c4ae8857004600740338099012100860068019046a00dc290832f000e0a4c14b813b002601fc4b88623032200e419c815f0d0e239c075825d0162022403c4019800e000411d400d801a08e4003813b02e2053414987f512ba0b6c09c80b7016a0c0a00ac021080e0142006c239000e08dc0b88307029a0a4c3fa895d00e6023416d8015003a00ec05c806900ea299a003c037067e001c00680170016014c00c823b00be029404381270141006631d8013007608dc04d8089015e006403c800f0745003631d8013000e023c006875516ca00ec11b809b015a02240158078801b150403586eb03321f3c04280290225001e003806b1b8a0a4401f800d060d001e31d86350026001c11d805f010e210c03696e90d9e013c29f81ad1b7609cc7c5804b14ce0d5c1a980612e8603bc2134007800e003600680830026053c0a1801b0256029c03e4007801a) (ReplayFast.packedGroup 1 0x9c01b8007000200140078013001a000c005815500c201e40448489065e013419c8063015201dcb2580808007000c009800d0016005400b40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37761 : (runProg 6 (evenMask 217) (s37761,get4 s37761 0) p37761).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3951 := (m.poolC true [42] [16, 32] 1 0 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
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
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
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
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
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
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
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
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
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
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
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
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 45] [30] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 43] [30] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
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
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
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
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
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
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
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
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  intro h24 h26 h58 h72 h76 h82 h84 h88 h90 h96 h100 h102 h106 h116 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u122 := (R u58 Z2965 58)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37761 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3613,Z6832,(R u1 Z3 1)⟩,⟨(R u15 Z762 15),(R (R Z4561 u100 100) u106 106),(R Z7481 u118 118),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),(R Z5400 u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2536 113),Z6055,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3769,(R Z6980 u118 118),(R (R Z167 u12 12) u20 20)⟩,⟨(R u24 Z1091 24),(R Z4762 u72 72),(R Z7725 u118 118),(R u24 Z1091 24)⟩,⟨Z2025,Z5506,Z2025,Z2025⟩,⟨(R u127 Z2849 127),(R Z6202 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4038 u72 72),(R Z7126 u118 118),(R u65 Z440 65)⟩,⟨(R u58 (R u26 Z1304 26) 58),(R Z4879 u72 72),(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2205,(R (R Z5734 u96 96) u106 106),Z2205,Z2205⟩,⟨(R u127 Z3151 127),(R Z6487 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4354,(R Z7241 u82 82),(R u79 Z656 79)⟩,⟨Z1510,(R (R Z5150 u100 100) u106 106),Z1510,Z1510⟩,⟨Z2361,(R Z5842 u106 106),Z2361,Z2361⟩,⟨Z3318,(R Z6668 u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3652,Z6856,(R u65 Z27 65)⟩,⟨(R Z938 u20 20),Z4634,(R Z7595 u118 118),(R Z938 u20 20)⟩,⟨Z1886,Z5417,Z1886,Z1886⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6102 u82 82),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩⟩,⟨⟨(R u65 Z237 65),Z3858,Z7022,(R u65 Z237 65)⟩,⟨Z1168,(R Z4796 u72 72),(R Z7761 u118 118),Z1168⟩,⟨(R Z2052 u38 38),(R Z5614 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u113 Z2953 113),(R (R Z6227 u82 82) u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z496 76),Z4158,Z7148,(R u76 Z496 76)⟩,⟨Z1371,(R Z4895 u72 72),Z1371,Z1371⟩,⟨Z2242,(R Z5752 u96 96),Z2242,Z2242⟩,⟨Z3213,Z6535,Z3213,Z3213⟩⟩,⟨⟨Z697,(R Z4442 u106 106),(R (R Z7263 u82 82) u118 118),Z697⟩,⟨(R (R Z1548 u90 90) u96 96),Z5315,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R Z2397 u106 106),Z5859,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3380,Z6727,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3694,Z6891,(R u1 Z44 1)⟩,⟨Z1045,(R Z4668 u106 106),Z7648,Z1045⟩,⟨(R u102 Z1954 102),(R (R Z5457 u96 96) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2700,Z6138,Z2700,Z2700⟩⟩,⟨⟨(R u102 Z291 102),Z3884,Z7058,(R u102 Z291 102)⟩,⟨(R u24 Z1198 24),(R (R Z4831 u72 72) u106 106),Z7803,(R u24 Z1198 24)⟩,⟨Z2109,Z5649,Z2109,Z2109⟩,⟨Z3018,Z6311,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z557 79),Z4268,(R Z7181 u82 82),(R u79 Z557 79)⟩,⟨Z1447,Z5085,Z1447,Z1447⟩,⟨(R u76 Z2287 76),(R Z5777 u100 100),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3250 127),(R Z6563 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z719,(R Z4476 u100 100),Z7320,Z719⟩,⟨Z1659,Z5350,Z1659,Z1659⟩,⟨Z2478,Z5955,Z2478,Z2478⟩,⟨Z3488,(R Z6752 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3737,Z6920,(R u65 Z117 65)⟩,⟨Z1075,Z4712,Z7689,Z1075⟩,⟨Z1989,Z5487,Z1989,Z1989⟩,⟨(R Z2776 u38 38),(R Z6170 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨Z366,(R Z4002 u72 72),Z7107,Z366⟩,⟨Z1287,(R (R Z4854 u72 72) u96 96),Z1287,Z1287⟩,⟨(R u58 Z2144 58),Z5693,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨Z3071,Z6424,Z3071,Z3071⟩⟩,⟨⟨(R u76 Z611 76),Z4308,(R Z7221 u82 82),(R u76 Z611 76)⟩,⟨Z1491,Z5121,Z1491,Z1491⟩,⟨Z2339,Z5823,Z2339,Z2339⟩,⟨(R u63 Z3267 63),Z6615,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4528 u96 96) u106 106),Z7425,(R u79 Z744 79)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5374 u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2511 49),Z5999,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3546,Z6808,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R Z6837 u118 118),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4570 u100 100),Z7571,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1822,Z5404,Z1822,Z1822⟩,⟨Z2541,Z6063,Z2541,Z2541⟩⟩,⟨⟨(R u1 Z195 1),Z3811,(R Z6990 u118 118),(R u1 Z195 1)⟩,⟨Z1095,(R Z4766 u72 72),Z7735,Z1095⟩,⟨Z2030,Z5595,Z2030,Z2030⟩,⟨Z2859,(R Z6207 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z449 65),(R Z4046 u72 72),Z7132,(R u65 Z449 65)⟩,⟨(R u58 (R u26 Z1308 26) 58),(R (R Z4883 u72 72) u106 106),(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨Z2214,(R Z5739 u96 96),Z2214,Z2214⟩,⟨(R u127 Z3162 127),Z6496,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4360,(R (R Z7246 u82 82) u118 118),(R u79 Z660 79)⟩,⟨Z1514,(R Z5172 u106 106),Z1514,Z1514⟩,⟨(R Z2370 u38 38),(R Z5847 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3326,(R Z6695 u118 118),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3666,Z6864,(R u65 Z31 65)⟩,⟨(R u84 Z949 84),Z4644,Z7623,(R u84 Z949 84)⟩,⟨(R Z1896 u38 38),Z5439,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2633 113),Z6108,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z247,Z3864,(R Z7032 u118 118),Z247⟩,⟨(R Z1177 u88 88),(R Z4801 u72 72),Z7776,(R Z1177 u88 88)⟩,⟨(R u102 Z2058 102),(R Z5632 u106 106),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R Z2961 u122 122),Z6248,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u15 Z525 15),Z4166,Z7154,(R u15 Z525 15)⟩,⟨Z1390,(R Z4899 u72 72),Z1390,Z1390⟩,⟨Z2247,(R Z5765 u100 100),Z2247,Z2247⟩,⟨(R Z3226 u122 122),Z6542,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨Z705,Z4452,(R (R Z7270 u82 82) u118 118),Z705⟩,⟨(R (R Z1552 u90 90) u96 96),Z5322,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5866,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3412,Z6736,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3703,(R Z6899 u118 118),(R u65 Z65 65)⟩,⟨Z1052,Z4682,Z7655,Z1052⟩,⟨(R u102 Z1961 102),(R Z5461 u96 96),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u49 Z2707 49),Z6144,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z300,(R Z3930 u96 96),Z7071,Z300⟩,⟨(R u24 (R Z1208 u20 20) 24),(R Z4836 u72 72),(R Z7825 u118 118),(R u24 (R Z1208 u20 20) 24)⟩,⟨(R Z2130 u106 106),(R (R Z5656 u96 96) u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3025 63),Z6336,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4276 u100 100),(R Z7192 u82 82),(R u76 Z599 76)⟩,⟨Z1467,Z5090,Z1467,Z1467⟩,⟨Z2303,(R Z5782 u100 100),Z2303,Z2303⟩,⟨(R u127 Z3254 127),Z6579,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z723,Z4490,Z7346,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5356 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2493,(R Z5963 u82 82),Z2493,Z2493⟩,⟨Z3496,(R Z6756 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3745,Z6941,(R u65 Z128 65)⟩,⟨(R u24 Z1079 24),Z4722,Z7693,(R u24 Z1079 24)⟩,⟨Z2002,(R Z5491 u106 106),Z2002,Z2002⟩,⟨Z2806,(R Z6182 u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z372 24),(R (R Z4010 u72 72) u100 100),Z7111,(R u24 Z372 24)⟩,⟨(R u58 (R u26 Z1292 26) 58),(R (R Z4858 u72 72) u96 96),(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨(R u58 Z2148 58),(R (R Z5712 u96 96) u100 100),(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨(R u116 Z3106 116),Z6435,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u76 Z615 76),Z4320,(R Z7227 u82 82),(R u76 Z615 76)⟩,⟨Z1497,(R Z5128 u100 100),Z1497,Z1497⟩,⟨Z2343,Z5827,Z2343,Z2343⟩,⟨(R u63 Z3271 63),Z6631,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4536 u96 96),(R Z7442 u118 118),(R u79 Z748 79)⟩,⟨Z1772,(R Z5379 u100 100),Z1772,Z1772⟩,⟨(R u49 Z2524 49),Z6015,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3566,Z6818,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,Z6842,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4578 u100 100),Z7578,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1829,Z5409,Z1829,Z1829⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6075,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R u1 Z206 1),Z3817,Z6997,(R u1 Z206 1)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u118 118),(R Z4787 u72 72),Z7743,(R (R (R Z1124 u82 82) u88 88) u118 118)⟩,⟨Z2038,(R (R Z5601 u96 96) u106 106),Z2038,Z2038⟩,⟨(R u116 Z2891 116),(R Z6212 u82 82),(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨Z459,Z4138,Z7138,Z459⟩,⟨Z1355,(R (R Z4887 u72 72) u106 106),Z1355,Z1355⟩,⟨Z2223,(R Z5743 u96 96),Z2223,Z2223⟩,⟨(R u127 Z3166 127),Z6512,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z689,Z4368,(R Z7251 u82 82),Z689⟩,⟨(R u26 Z1518 26),(R Z5177 u106 106),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2378,(R Z5851 u106 106),Z2378,Z2378⟩,⟨Z3352,Z6718,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3682,Z6870,(R u1 Z36 1)⟩,⟨Z969,(R Z4652 u106 106),Z7636,Z969⟩,⟨(R u102 Z1901 102),(R Z5443 u96 96),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u116 Z2678 116),Z6124,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3874,(R Z7043 u82 82),(R Z270 u38 38)⟩,⟨(R u24 Z1184 24),(R (R Z4806 u72 72) u106 106),Z7782,(R u24 Z1184 24)⟩,⟨(R (R Z2081 u72 72) u100 100),(R Z5636 u106 106),(R (R Z2081 u72 72) u100 100),(R (R Z2081 u72 72) u100 100)⟩,⟨(R u58 Z2977 58),Z6272,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4176,Z7163,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u26 Z1395 26),(R Z4903 u72 72),(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2254,(R (R Z5769 u100 100) u106 106),Z2254,Z2254⟩,⟨(R u63 Z3232 63),Z6548,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z710,Z4462,(R Z7278 u82 82),Z710⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5326,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5871,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3454,Z6740,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3719,(R Z6906 u82 82),(R Z87 u82 82)⟩,⟨Z1063,Z4692,Z7667,Z1063⟩,⟨(R (R u102 Z1971 102) u118 118),(R (R Z5466 u100 100) u106 106),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R u113 Z2743 113),Z6150,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3978 u72 72),Z7097,(R u79 Z340 79)⟩,⟨Z1273,(R (R Z4842 u72 72) u106 106),(R Z7844 u118 118),Z1273⟩,⟨Z2135,(R Z5660 u96 96),Z2135,Z2135⟩,⟨(R u127 Z3050 127),Z6406,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z603 76),Z4290,(R Z7197 u82 82),(R u76 Z603 76)⟩,⟨Z1471,(R Z5095 u106 106),Z1471,Z1471⟩,⟨Z2315,(R Z5786 u100 100),Z2315,Z2315⟩,⟨(R u127 Z3258 127),Z6586,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4504,Z7357,(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5365 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2499,Z5982,Z2499,Z2499⟩,⟨Z3506,(R (R Z6762 u82 82) u118 118),Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z141,Z3758,Z6966,Z141⟩,⟨Z1083,(R Z4752 u72 72),Z7701,Z1083⟩,⟨Z2007,Z5496,Z2007,Z2007⟩,⟨(R u63 Z2823 63),(R Z6190 u82 82),(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4022 u72 72) u106 106),(R Z7116 u118 118),(R u1 Z408 1)⟩,⟨(R u26 Z1296 26),(R (R Z4863 u72 72) u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u58 Z2153 58),(R (R Z5716 u96 96) u100 100),(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R u116 Z3117 116),Z6454,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4328 u96 96),(R Z7231 u82 82),(R u15 Z619 15)⟩,⟨Z1502,(R Z5140 u96 96),Z1502,Z1502⟩,⟨Z2348,Z5832,Z2348,Z2348⟩,⟨(R u127 Z3291 127),Z6639,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4544 u96 96),Z7449,(R u79 Z752 79)⟩,⟨Z1788,Z5392,Z1788,Z1788⟩,⟨(R u113 Z2528 113),(R Z6024 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3575,Z6822,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,Z6849,(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4622 u106 106),Z7590,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1839 u52 52),Z5413,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2594,Z6084,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z226 65),Z3831,Z7009,(R u65 Z226 65)⟩,⟨Z1129,(R (R Z4792 u72 72) u106 106),Z7754,Z1129⟩,⟨Z2048,(R Z5605 u96 96),Z2048,Z2048⟩,⟨(R u58 (R u49 Z2920 49) 58),(R Z6218 u82 82),(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨Z477,(R Z4146 u96 96),(R Z7143 u118 118),Z477⟩,⟨Z1364,(R Z4891 u72 72),Z1364,Z1364⟩,⟨Z2237,(R Z5748 u96 96),Z2237,Z2237⟩,⟨(R u58 Z3195 58),(R Z6526 u118 118),(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨Z693,(R Z4430 u100 100),(R Z7257 u82 82),Z693⟩,⟨Z1535,Z5189,Z1535,Z1535⟩,⟨(R u102 Z2388 102),Z5855,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3372,Z6722,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3688,(R Z6884 u82 82),(R u1 Z40 1)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z4660 u106 106),Z7643,(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1911,Z5451,Z1911,Z1911⟩,⟨(R u116 (R u84 Z2686 84) 116),Z6131,(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩⟩,⟨⟨Z281,Z3880,(R Z7048 u82 82),Z281⟩,⟨(R u24 Z1191 24),(R Z4811 u72 72),(R Z7789 u118 118),(R u24 Z1191 24)⟩,⟨Z2104,Z5642,Z2104,Z2104⟩,⟨(R u58 (R u26 Z2981 26) 58),Z6302,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨(R u79 Z550 79),Z4188,(R Z7176 u82 82),(R u79 Z550 79)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5078 u100 100),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2266 u12 12),(R (R Z5773 u100 100) u106 106),(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u63 Z3238 63),Z6554,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z715,(R Z4469 u96 96),(R (R Z7285 u82 82) u118 118),Z715⟩,⟨(R u24 Z1617 24),(R Z5345 u106 106),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨Z2469,Z5931,Z2469,Z2469⟩,⟨Z3462,Z6744,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3726,(R Z6911 u82 82),(R u1 Z103 1)⟩,⟨Z1070,Z4700,Z7674,Z1070⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5472 u100 100),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2755,Z6156,Z2755,Z2755⟩⟩,⟨⟨(R u79 Z346 79),(R Z3990 u72 72),Z7101,(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R (R (R Z4849 u72 72) u96 96) u100 100),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2140,(R Z5688 u106 106),Z2140,Z2140⟩,⟨(R u127 Z3061 127),Z6416,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z607 76),Z4300,(R Z7216 u82 82),(R u76 Z607 76)⟩,⟨Z1481,Z5101,Z1481,Z1481⟩,⟨Z2327,(R Z5819 u106 106),Z2327,Z2327⟩,⟨(R u127 Z3263 127),Z6603,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4516 u96 96) u100 100),Z7388,(R u15 Z737 15)⟩,⟨(R Z1735 u38 38),(R Z5369 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2504,Z5991,Z2504,Z2504⟩,⟨Z3525,Z6786,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3762,Z6973,(R Z163 u12 12)⟩,⟨(R u24 Z1087 24),(R (R Z4757 u72 72) u96 96),Z7713,(R u24 Z1087 24)⟩,⟨Z2015,Z5502,Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R Z6196 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4030 u72 72),Z7121,(R u1 Z424 1)⟩,⟨(R u26 Z1300 26),(R (R Z4867 u72 72) u100 100),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨Z2158,(R Z5730 u96 96),Z2158,Z2158⟩,⟨(R u63 Z3128 63),Z6464,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4346,(R (R Z7236 u82 82) u118 118),(R u79 Z645 79)⟩,⟨(R u26 Z1506 26),(R Z5144 u96 96),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2354,(R Z5838 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3296 127),Z6656,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4548 u96 96),Z7469,(R u79 Z757 79)⟩,⟨Z1809,Z5396,Z1809,Z1809⟩,⟨(R u113 Z2532 113),(R Z6035 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3591,(R Z6827 u118 118),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z6833,(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z4562 u100 100) u106 106),Z7567,(R u15 Z766 15)⟩,⟨Z1817,(R Z5401 u106 106),Z1817,Z1817⟩,⟨(R u113 Z2537 113),Z6056,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3773,Z6985,(R u84 (R u76 Z175 76) 84)⟩,⟨(R u24 Z1092 24),(R Z4763 u72 72),(R Z7728 u118 118),(R u24 Z1092 24)⟩,⟨Z2027,Z5507,Z2027,Z2027⟩,⟨(R u127 Z2850 127),(R Z6203 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4040 u72 72),Z7128,(R u65 Z441 65)⟩,⟨(R u26 Z1305 26),(R Z4880 u72 72),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2209,(R (R Z5735 u96 96) u106 106),Z2209,Z2209⟩,⟨(R u127 Z3152 127),(R Z6488 u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4355,(R Z7242 u82 82),(R u79 Z657 79)⟩,⟨(R u26 Z1511 26),(R Z5153 u100 100),(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨Z2364,(R Z5843 u106 106),Z2364,Z2364⟩,⟨Z3321,Z6675,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3654,Z6859,(R u65 Z28 65)⟩,⟨(R Z940 u20 20),Z4636,Z7600,(R Z940 u20 20)⟩,⟨(R Z1892 u38 38),Z5431,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6103 u82 82),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩⟩,⟨⟨(R u65 Z238 65),Z3860,Z7023,(R u65 Z238 65)⟩,⟨Z1171,(R Z4797 u72 72),(R Z7764 u118 118),Z1171⟩,⟨(R Z2053 u38 38),(R Z5615 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u113 Z2955 113),(R (R Z6228 u82 82) u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),Z4160,(R Z7150 u118 118),(R (R Z510 u90 90) u106 106)⟩,⟨Z1382,(R Z4896 u72 72),Z1382,Z1382⟩,⟨Z2243,(R (R Z5761 u100 100) u106 106),Z2243,Z2243⟩,⟨Z3219,Z6536,Z3219,Z3219⟩⟩,⟨⟨Z702,(R Z4444 u106 106),(R Z7265 u82 82),Z702⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5316 u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2401,Z5863,Z2401,Z2401⟩,⟨Z3392,(R Z6729 u118 118),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,Z6894,(R u1 Z45 1)⟩,⟨Z1046,(R Z4670 u106 106),(R Z7650 u118 118),Z1046⟩,⟨(R u102 Z1955 102),(R Z5458 u96 96),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u49 Z2701 49),Z6139,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u102 Z292 102),Z3885,Z7060,(R u102 Z292 102)⟩,⟨(R u24 Z1202 24),(R Z4832 u72 72),Z7818,(R u24 Z1202 24)⟩,⟨Z2121,Z5650,Z2121,Z2121⟩,⟨(R u63 Z3019 63),Z6318,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4270 u96 96),(R (R Z7186 u82 82) u118 118),(R u76 Z593 76)⟩,⟨Z1452,Z5086,Z1452,Z1452⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z5779 u100 100),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨(R u127 Z3251 127),(R Z6564 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z720,Z4482,Z7321,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5351,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2479,Z5956,Z2479,Z2479⟩,⟨Z3489,(R Z6753 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3739,Z6924,(R u65 Z118 65)⟩,⟨Z1076,Z4716,Z7690,Z1076⟩,⟨Z1998,(R Z5488 u106 106),Z1998,Z1998⟩,⟨(R Z2777 u38 38),(R Z6172 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u24 Z367 24),(R Z4004 u72 72),Z7108,(R u24 Z367 24)⟩,⟨(R u26 Z1289 26),(R (R Z4855 u72 72) u96 96),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2145,(R (R Z5709 u96 96) u100 100),Z2145,Z2145⟩,⟨(R u58 Z3087 58),Z6428,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨(R u76 Z612 76),Z4310,(R Z7222 u82 82),(R u76 Z612 76)⟩,⟨Z1494,Z5124,Z1494,Z1494⟩,⟨Z2340,Z5824,Z2340,Z2340⟩,⟨(R u63 Z3268 63),Z6616,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4530 u96 96),Z7429,(R u79 Z745 79)⟩,⟨Z1765,(R (R Z5375 u100 100) u106 106),Z1765,Z1765⟩,⟨(R u49 Z2514 49),Z6007,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3547,Z6809,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z6839,(R u1 Z12 1)⟩,⟨(R u79 Z788 79),(R Z4572 u100 100),Z7573,(R u79 Z788 79)⟩,⟨Z1823,Z5405,Z1823,Z1823⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6064,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R u1 Z199 1),Z3813,Z6994,(R u1 Z199 1)⟩,⟨Z1096,(R Z4767 u72 72),Z7736,Z1096⟩,⟨Z2035,Z5596,Z2035,Z2035⟩,⟨(R u24 Z2874 24),(R Z6208 u82 82),(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u65 Z450 65),Z4128,Z7133,(R u65 Z450 65)⟩,⟨(R u26 Z1309 26),(R (R Z4884 u72 72) u106 106),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2217,(R Z5740 u96 96),Z2217,Z2217⟩,⟨(R u127 Z3163 127),Z6500,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z669,Z4362,(R Z7248 u82 82),Z669⟩,⟨Z1515,(R Z5173 u106 106),Z1515,Z1515⟩,⟨(R Z2373 u38 38),(R Z5848 u106 106),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3327,(R Z6696 u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3668,Z6865,(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z4646,(R Z7625 u118 118),(R u84 Z950 84)⟩,⟨Z1897,Z5440,Z1897,Z1897⟩,⟨(R u113 Z2634 113),Z6110,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z249,Z3866,(R Z7040 u82 82),Z249⟩,⟨(R Z1179 u88 88),(R (R Z4802 u72 72) u96 96),Z7777,(R Z1179 u88 88)⟩,⟨(R u102 Z2059 102),(R Z5633 u106 106),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u58 Z2966 58),Z6252,(R u58 Z2966 58),(R u58 Z2966 58)⟩⟩,⟨⟨(R u15 Z529 15),Z4168,(R Z7156 u118 118),(R u15 Z529 15)⟩,⟨Z1392,(R Z4900 u72 72),Z1392,Z1392⟩,⟨Z2248,(R Z5766 u100 100),Z2248,Z2248⟩,⟨(R Z3227 u118 118),Z6543,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z707,Z4456,(R Z7273 u82 82),Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5323,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5867,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3418,Z6737,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z6902 u82 82),(R u65 Z66 65)⟩,⟨Z1053,Z4684,Z7656,Z1053⟩,⟨(R u102 Z1963 102),(R Z5462 u96 96),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u49 Z2719 49),Z6146,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3931 u96 96),(R Z7080 u118 118),(R u15 Z308 15)⟩,⟨Z1235,(R Z4837 u72 72),Z7833,Z1235⟩,⟨(R Z2131 u106 106),(R Z5657 u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6342 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u76 Z600 76),Z4282,(R Z7193 u82 82),(R u76 Z600 76)⟩,⟨Z1468,(R Z5091 u96 96),Z1468,Z1468⟩,⟨Z2304,(R Z5783 u100 100),Z2304,Z2304⟩,⟨(R u127 Z3255 127),Z6581,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4494,Z7348,(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2496,(R Z5964 u82 82),Z2496,Z2496⟩,⟨Z3498,(R Z6757 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3746,(R Z6944 u118 118),(R u65 Z129 65)⟩,⟨(R u24 Z1080 24),Z4724,(R Z7695 u118 118),(R u24 Z1080 24)⟩,⟨Z2003,(R Z5492 u106 106),Z2003,Z2003⟩,⟨(R u63 Z2814 63),(R Z6184 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z373 24),(R (R Z4012 u72 72) u100 100),Z7112,(R u24 Z373 24)⟩,⟨(R u26 Z1293 26),(R (R Z4860 u72 72) u100 100),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R u58 Z2150 58),(R (R Z5713 u96 96) u100 100),(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R u116 Z3114 116),(R Z6442 u118 118),(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u76 Z616 76),Z4322,(R Z7228 u82 82),(R u76 Z616 76)⟩,⟨Z1499,Z5135,Z1499,Z1499⟩,⟨Z2344,Z5828,Z2344,Z2344⟩,⟨(R u63 Z3272 63),Z6632,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4538 u96 96),Z7445,(R u79 Z749 79)⟩,⟨Z1782,(R Z5380 u100 100),Z1782,Z1782⟩,⟨(R u113 Z2525 113),Z6016,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3569,Z6819,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z6843,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4580 u100 100),Z7581,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1831,Z5410,Z1831,Z1831⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6079,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,(R Z6999 u118 118),(R u1 Z213 1)⟩,⟨(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R Z4788 u72 72) u96 96),Z7744,(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨Z2039,(R Z5602 u96 96),Z2039,Z2039⟩,⟨(R u116 Z2902 116),(R Z6214 u82 82),(R u116 Z2902 116),(R u116 Z2902 116)⟩⟩,⟨⟨(R u26 Z465 26),Z4140,Z7139,(R u26 Z465 26)⟩,⟨Z1356,(R (R Z4888 u72 72) u106 106),Z1356,Z1356⟩,⟨Z2224,(R Z5745 u96 96),Z2224,Z2224⟩,⟨Z3175,Z6516,Z3175,Z3175⟩⟩,⟨⟨Z690,Z4422,(R Z7252 u82 82),Z690⟩,⟨(R u26 Z1519 26),Z5183,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u102 Z2382 102),(R Z5852 u106 106),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3353,Z6719,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3683,Z6874,(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),(R Z4654 u106 106),Z7638,(R u84 Z1004 84)⟩,⟨(R u102 Z1905 102),(R Z5447 u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u116 (R u84 Z2680 84) 116),Z6126,(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩⟩,⟨⟨(R Z271 u38 38),Z3875,(R Z7044 u82 82),(R Z271 u38 38)⟩,⟨(R u24 Z1185 24),(R Z4807 u72 72),Z7783,(R u24 Z1185 24)⟩,⟨Z2083,(R Z5637 u106 106),Z2083,Z2083⟩,⟨(R u58 (R u26 Z2978 26) 58),Z6280,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4180,(R Z7165 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u26 Z1398 26),Z5073,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2256,(R (R Z5770 u100 100) u106 106),Z2256,Z2256⟩,⟨(R u63 Z3233 63),Z6551,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z711,Z4464,(R Z7279 u82 82),Z711⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5341 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5872,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3456,Z6741,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,Z3721,(R Z6907 u82 82),Z88⟩,⟨Z1064,Z4694,Z7668,Z1064⟩,⟨(R (R u102 Z1973 102) u118 118),(R Z5469 u100 100),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u113 Z2744 113),Z6151,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3980 u72 72),Z7098,(R u79 Z341 79)⟩,⟨Z1274,(R Z4845 u72 72),Z1274,Z1274⟩,⟨Z2137,(R Z5661 u96 96),Z2137,Z2137⟩,⟨(R u127 Z3051 127),Z6410,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4294,(R Z7198 u82 82),(R u76 Z604 76)⟩,⟨Z1478,Z5098,Z1478,Z1478⟩,⟨Z2318,(R Z5787 u100 100),Z2318,Z2318⟩,⟨(R u127 Z3259 127),Z6587,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4508,(R Z7360 u118 118),(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5366 u96 96) u106 106),Z1712,Z1712⟩,⟨Z2501,Z5984,Z2501,Z2501⟩,⟨Z3517,Z6774,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z148,Z3759,(R Z6969 u118 118),Z148⟩,⟨Z1084,(R Z4753 u72 72),(R Z7703 u118 118),Z1084⟩,⟨Z2009,Z5497,Z2009,Z2009⟩,⟨(R u63 Z2826 63),(R Z6192 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4024 u72 72) u106 106),Z7118,(R u1 Z414 1)⟩,⟨(R u58 (R u26 Z1297 26) 58),(R (R Z4864 u72 72) u100 100),(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2154,(R (R Z5725 u96 96) u106 106),Z2154,Z2154⟩,⟨(R Z3120 u122 122),Z6455,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4332 u100 100),(R Z7232 u82 82),(R u15 Z621 15)⟩,⟨Z1503,(R (R Z5141 u96 96) u106 106),Z1503,Z1503⟩,⟨Z2349,Z5833,Z2349,Z2349⟩,⟨(R u127 Z3292 127),Z6640,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4545 u96 96),(R Z7451 u118 118),(R u79 Z753 79)⟩,⟨Z1789,Z5393,Z1789,Z1789⟩,⟨(R u113 Z2529 113),Z6030,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3578,Z6823,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z6850,(R u65 Z24 65)⟩,⟨(R Z887 u20 20),(R Z4624 u106 106),Z7591,(R Z887 u20 20)⟩,⟨(R Z1843 u52 52),Z5414,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2608 49),Z6087,(R u49 Z2608 49),(R u49 Z2608 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3847,Z7017,(R u65 Z227 65)⟩,⟨(R u24 Z1130 24),(R Z4793 u72 72),Z7755,(R u24 Z1130 24)⟩,⟨Z2049,(R Z5606 u96 96),Z2049,Z2049⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6219 u82 82),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4148 u96 96),Z7145,(R u26 Z478 26)⟩,⟨Z1366,(R Z4892 u72 72),Z1366,Z1366⟩,⟨Z2238,(R Z5749 u96 96),Z2238,Z2238⟩,⟨(R u58 Z3196 58),(R Z6527 u118 118),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨Z694,(R Z4432 u100 100),(R Z7258 u82 82),Z694⟩,⟨Z1536,Z5190,Z1536,Z1536⟩,⟨(R u102 Z2389 102),Z5856,(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3373,Z6723,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3689,Z6888,(R u1 Z41 1)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R Z4661 u106 106),Z7645,(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z1923,Z5452,Z1923,Z1923⟩,⟨(R u116 (R u84 Z2688 84) 116),Z6132,(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩⟩,⟨⟨(R u102 Z282 102),Z3881,(R Z7049 u82 82),(R u102 Z282 102)⟩,⟨(R u24 Z1192 24),(R Z4812 u72 72),(R Z7792 u118 118),(R u24 Z1192 24)⟩,⟨Z2105,Z5646,Z2105,Z2105⟩,⟨(R u58 (R u26 Z2983 26) 58),Z6304,(R u58 (R u26 Z2983 26) 58),(R u58 (R u26 Z2983 26) 58)⟩⟩,⟨⟨(R u79 Z551 79),Z4254,(R Z7177 u82 82),(R u79 Z551 79)⟩,⟨(R u84 Z1429 84),(R Z5081 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2274,(R Z5774 u100 100),Z2274,Z2274⟩,⟨(R u63 Z3247 63),Z6555,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z716,(R Z4470 u96 96),(R (R Z7288 u82 82) u118 118),Z716⟩,⟨(R u24 Z1623 24),Z5347,(R u24 Z1623 24),(R u24 Z1623 24)⟩,⟨Z2475,Z5935,Z2475,Z2475⟩,⟨Z3463,(R Z6746 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3729,(R Z6912 u82 82),(R u1 Z104 1)⟩,⟨Z1071,Z4704,Z7678,Z1071⟩,⟨Z1977,(R Z5481 u106 106),Z1977,Z1977⟩,⟨Z2764,(R Z6162 u118 118),Z2764,Z2764⟩⟩,⟨⟨(R Z349 u72 72),(R Z3992 u72 72),Z7102,(R Z349 u72 72)⟩,⟨(R Z1283 u90 90),(R (R Z4851 u72 72) u96 96),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2141,(R Z5689 u106 106),Z2141,Z2141⟩,⟨(R u127 Z3062 127),Z6418,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4302,(R Z7217 u82 82),(R u76 Z608 76)⟩,⟨Z1482,(R Z5116 u96 96),Z1482,Z1482⟩,⟨Z2328,(R Z5820 u106 106),Z2328,Z2328⟩,⟨Z3264,Z6607,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z741 15),(R Z4522 u96 96),(R Z7390 u118 118),(R u15 Z741 15)⟩,⟨Z1736,(R Z5370 u96 96),Z1736,Z1736⟩,⟨Z2505,Z5992,Z2505,Z2505⟩,⟨Z3536,(R Z6791 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,Z6975,(R Z164 u20 20)⟩,⟨(R u24 Z1088 24),(R (R Z4758 u72 72) u100 100),(R Z7716 u118 118),(R u24 Z1088 24)⟩,⟨Z2016,Z5503,Z2016,Z2016⟩,⟨(R u127 Z2841 127),(R Z6198 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4032 u72 72),Z7122,(R u1 Z426 1)⟩,⟨(R u58 (R u26 Z1301 26) 58),(R (R Z4876 u72 72) u106 106),(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2189,(R Z5731 u96 96),Z2189,Z2189⟩,⟨(R u63 Z3136 63),Z6467,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4348,(R Z7238 u82 82),(R u79 Z646 79)⟩,⟨(R u26 Z1507 26),(R Z5145 u96 96),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2355,(R Z5839 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3298 127),Z6659,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z758,(R Z4550 u96 96),(R Z7472 u118 118),Z758⟩,⟨(R Z1812 u100 100),(R Z5397 u106 106),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2533 113),(R Z6036 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3593,Z6829,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,Z6834,(R u1 Z6 1)⟩,⟨(R u15 Z767 15),(R (R Z4564 u100 100) u106 106),Z7568,(R u15 Z767 15)⟩,⟨Z1819,(R Z5402 u106 106),Z1819,Z1819⟩,⟨(R u113 Z2538 113),Z6058,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3774,Z6987,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1093,(R Z4764 u72 72),Z7733,Z1093⟩,⟨Z2028,Z5508,Z2028,Z2028⟩,⟨(R u127 Z2852 127),(R Z6204 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4042 u72 72),Z7130,(R u65 Z446 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),(R Z4881 u72 72),(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2210,(R (R Z5736 u96 96) u106 106),Z2210,Z2210⟩,⟨(R u127 Z3153 127),Z6494,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,(R Z7243 u82 82),(R u79 Z658 79)⟩,⟨(R u26 Z1512 26),(R Z5154 u100 100),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨Z2367,(R Z5844 u106 106),Z2367,Z2367⟩,⟨Z3324,(R Z6683 u118 118),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3661,(R Z6861 u118 118),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),Z4638,(R Z7610 u118 118),(R Z941 u20 20)⟩,⟨(R Z1893 u38 38),(R Z5432 u96 96),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R Z6104 u82 82),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩⟩,⟨⟨(R u65 Z239 65),Z3861,Z7027,(R u65 Z239 65)⟩,⟨Z1174,(R Z4798 u72 72),Z7771,Z1174⟩,⟨(R Z2054 u38 38),Z5628,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u113 Z2956 113),Z6242,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z512,(R Z4162 u106 106),Z7152,Z512⟩,⟨Z1388,(R Z4897 u72 72),Z1388,Z1388⟩,⟨Z2244,(R Z5763 u100 100),Z2244,Z2244⟩,⟨(R (R Z3224 u118 118) u122 122),Z6538,(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨Z703,Z4448,(R Z7267 u82 82),Z703⟩,⟨(R Z1550 u96 96),(R Z5317 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5864,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3395,(R Z6731 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3697,Z6895,(R u65 Z62 65)⟩,⟨Z1048,(R Z4672 u106 106),Z7653,Z1048⟩,⟨(R u102 Z1957 102),(R Z5459 u96 96),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u49 Z2705 49),Z6140,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z293 102),Z3886,Z7061,(R u102 Z293 102)⟩,⟨(R u24 (R Z1204 u20 20) 24),(R Z4834 u72 72),Z7819,(R u24 (R Z1204 u20 20) 24)⟩,⟨Z2122,(R (R Z5653 u96 96) u100 100),Z2122,Z2122⟩,⟨(R u63 Z3023 63),Z6334,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4272 u96 96),(R Z7190 u82 82),(R u76 Z594 76)⟩,⟨Z1464,Z5087,Z1464,Z1464⟩,⟨Z2295,(R Z5780 u100 100),Z2295,Z2295⟩,⟨(R u127 Z3252 127),Z6571,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z721,(R Z4486 u106 106),Z7336,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2491,Z5959,Z2491,Z2491⟩,⟨Z3491,(R Z6754 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3741,(R Z6930 u118 118),(R u65 Z126 65)⟩,⟨(R u24 Z1077 24),Z4718,Z7691,(R u24 Z1077 24)⟩,⟨Z1999,(R Z5489 u106 106),Z1999,Z1999⟩,⟨(R Z2778 u38 38),(R Z6174 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u24 Z369 24),(R (R Z4006 u72 72) u96 96),Z7109,(R u24 Z369 24)⟩,⟨(R u26 Z1290 26),(R (R Z4856 u72 72) u96 96),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R u58 Z2146 58),(R (R (R Z5710 u96 96) u100 100) u106 106),(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R Z3096 u52 52),Z6430,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R u76 Z613 76),Z4312,(R Z7223 u82 82),(R u76 Z613 76)⟩,⟨Z1495,Z5125,Z1495,Z1495⟩,⟨Z2341,Z5825,Z2341,Z2341⟩,⟨(R u63 Z3269 63),(R Z6623 u118 118),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4532 u96 96),(R Z7432 u118 118),(R u79 Z746 79)⟩,⟨Z1770,(R Z5377 u100 100),Z1770,Z1770⟩,⟨(R u49 Z2518 49),Z6011,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3550,Z6813,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,Z6840,(R u1 Z14 1)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4574 u100 100),Z7574,(R u79 (R u76 Z791 76) 79)⟩,⟨Z1825,Z5406,Z1825,Z1825⟩,⟨(R u49 Z2547 49),Z6066,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3814,Z6995,(R u1 Z200 1)⟩,⟨Z1110,(R Z4784 u72 72),Z7737,Z1110⟩,⟨Z2036,(R (R Z5598 u96 96) u100 100),Z2036,Z2036⟩,⟨(R u24 Z2875 24),(R Z6210 u82 82),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z452 65),Z4130,(R Z7135 u118 118),(R u65 Z452 65)⟩,⟨Z1341,(R (R Z4885 u72 72) u106 106),Z1341,Z1341⟩,⟨Z2218,(R Z5741 u96 96),Z2218,Z2218⟩,⟨(R u127 Z3164 127),Z6504,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z671,Z4364,(R Z7249 u82 82),Z671⟩,⟨Z1516,(R Z5174 u106 106),Z1516,Z1516⟩,⟨(R u102 Z2376 102),(R Z5849 u106 106),(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3328,Z6713,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3670,(R Z6867 u118 118),(R u65 Z34 65)⟩,⟨(R u84 Z951 84),(R Z4649 u106 106),Z7633,(R u84 Z951 84)⟩,⟨(R u102 Z1899 102),Z5441,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2635 113),Z6118,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z258,Z3868,(R Z7041 u82 82),Z258⟩,⟨(R Z1180 u88 88),(R (R Z4803 u72 72) u100 100),Z7778,(R Z1180 u88 88)⟩,⟨Z2064,(R Z5634 u106 106),Z2064,Z2064⟩,⟨(R u58 Z2971 58),Z6256,(R u58 Z2971 58),(R u58 Z2971 58)⟩⟩,⟨⟨(R u15 Z530 15),Z4170,Z7158,(R u15 Z530 15)⟩,⟨Z1393,(R Z4901 u72 72),Z1393,Z1393⟩,⟨Z2250,(R Z5767 u100 100),Z2250,Z2250⟩,⟨(R (R Z3228 u118 118) u122 122),Z6546,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨Z708,Z4458,(R Z7274 u82 82),Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5324,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5869,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3451,Z6738,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R Z6904 u82 82),(R u65 Z68 65)⟩,⟨Z1057,Z4688,(R Z7658 u118 118),Z1057⟩,⟨(R u102 Z1965 102),(R Z5463 u96 96),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u113 Z2738 113),Z6147,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3951,Z7095,(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),(R (R Z4838 u72 72) u96 96),(R Z7835 u118 118),(R u26 Z1236 26)⟩,⟨(R Z2133 u106 106),(R Z5658 u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3045 127),(R Z6343 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4286 u106 106),(R Z7194 u82 82),(R u76 Z601 76)⟩,⟨Z1469,(R Z5092 u100 100),Z1469,Z1469⟩,⟨Z2312,(R Z5784 u100 100),Z2312,Z2312⟩,⟨(R u127 Z3256 127),Z6583,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4500,(R Z7351 u118 118),(R u15 Z727 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5362,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2497,Z5968,Z2497,Z2497⟩,⟨Z3500,(R Z6759 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3747,Z6959,(R u65 Z130 65)⟩,⟨Z1081,Z4726,Z7698,Z1081⟩,⟨Z2004,(R Z5493 u106 106),Z2004,Z2004⟩,⟨(R u63 Z2815 63),(R Z6186 u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z375,(R Z4018 u72 72),Z7113,Z375⟩,⟨(R u26 Z1294 26),(R (R (R Z4861 u72 72) u100 100) u106 106),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2151,(R (R Z5714 u96 96) u100 100),Z2151,Z2151⟩,⟨(R u116 Z3115 116),(R Z6444 u118 118),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u76 Z617 76),Z4324,(R Z7229 u82 82),(R u76 Z617 76)⟩,⟨Z1500,Z5137,Z1500,Z1500⟩,⟨Z2345,Z5830,Z2345,Z2345⟩,⟨(R u63 Z3273 63),Z6635,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4540 u96 96),Z7446,(R u79 Z750 79)⟩,⟨Z1785,(R Z5381 u100 100),Z1785,Z1785⟩,⟨(R u113 Z2526 113),(R Z6022 u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3572,Z6820,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3637,Z6844,(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4584 u100 100),Z7583,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1833,Z5411,Z1833,Z1833⟩,⟨(R u49 Z2551 49),Z6080,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3828,Z7004,(R u65 Z221 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z4789 u72 72) u100 100),Z7749,(R (R Z1126 u88 88) u118 118)⟩,⟨Z2040,(R Z5603 u96 96),Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u118 118),(R Z6215 u82 82),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z466,Z4142,Z7140,Z466⟩,⟨Z1362,(R Z4889 u72 72),Z1362,Z1362⟩,⟨Z2229,(R Z5746 u96 96),Z2229,Z2229⟩,⟨Z3177,Z6518,Z3177,Z3177⟩⟩,⟨⟨Z691,(R Z4426 u96 96),(R Z7253 u82 82),Z691⟩,⟨Z1520,Z5186,Z1520,Z1520⟩,⟨(R u102 Z2383 102),Z5853,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3357,Z6720,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3684,(R Z6876 u118 118),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4656 u106 106),Z7639,(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u102 Z1906 102),Z5448,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u116 (R u84 Z2682 84) 116),Z6128,(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩⟩,⟨⟨(R Z272 u38 38),Z3878,(R Z7046 u82 82),(R Z272 u38 38)⟩,⟨(R u24 Z1186 24),(R Z4809 u72 72),(R Z7785 u118 118),(R u24 Z1186 24)⟩,⟨Z2084,Z5639,Z2084,Z2084⟩,⟨(R u58 Z2979 58),(R Z6288 u118 118),(R u58 Z2979 58),(R u58 Z2979 58)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4184,(R Z7168 u118 118),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1401,Z5075,Z1401,Z1401⟩,⟨Z2259,(R (R Z5771 u100 100) u106 106),Z2259,Z2259⟩,⟨(R u63 Z3234 63),Z6552,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z713,Z4466,(R (R Z7281 u82 82) u118 118),Z713⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5342 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2454,(R Z5886 u82 82),Z2454,Z2454⟩,⟨Z3458,Z6742,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R Z6908 u82 82),(R u1 Z91 1)⟩,⟨Z1065,Z4696,(R Z7671 u118 118),Z1065⟩,⟨(R (R u102 Z1974 102) u118 118),(R Z5470 u100 100),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨(R u113 Z2745 113),Z6152,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z3986 u72 72),Z7099,(R u79 Z343 79)⟩,⟨Z1277,(R Z4846 u72 72),Z1277,Z1277⟩,⟨Z2138,(R Z5662 u96 96),Z2138,Z2138⟩,⟨(R u127 Z3056 127),Z6411,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z605 76),Z4296,(R (R Z7200 u82 82) u118 118),(R u76 Z605 76)⟩,⟨Z1479,Z5099,Z1479,Z1479⟩,⟨Z2319,(R Z5817 u106 106),Z2319,Z2319⟩,⟨(R u127 Z3260 127),Z6588,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4510,Z7373,(R u15 Z734 15)⟩,⟨(R Z1733 u38 38),(R Z5367 u96 96),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2502,Z5988,Z2502,Z2502⟩,⟨Z3519,(R Z6777 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z154,Z3760,Z6971,Z154⟩,⟨Z1085,(R Z4755 u72 72),Z7707,Z1085⟩,⟨Z2010,Z5498,Z2010,Z2010⟩,⟨(R u127 Z2834 127),(R Z6194 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4026 u72 72),Z7119,(R u1 Z415 1)⟩,⟨(R u58 (R u26 Z1298 26) 58),(R (R Z4865 u72 72) u100 100),(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨(R u58 Z2155 58),(R Z5728 u96 96),(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨Z3124,Z6456,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),(R Z4342 u106 106),(R Z7233 u82 82),(R u15 Z622 15)⟩,⟨Z1504,(R Z5142 u96 96),Z1504,Z1504⟩,⟨Z2351,Z5834,Z2351,Z2351⟩,⟨(R u127 Z3293 127),(R Z6647 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4546 u96 96),Z7454,(R u79 Z754 79)⟩,⟨Z1791,Z5394,Z1791,Z1791⟩,⟨(R u113 Z2530 113),Z6031,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3579,Z6824,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3649,Z6851,(R u65 Z25 65)⟩,⟨Z917,Z4626,Z7592,Z917⟩,⟨Z1871,Z5415,Z1871,Z1871⟩,⟨(R u49 Z2610 49),Z6088,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3849,Z7018,(R u65 Z232 65)⟩,⟨Z1155,(R Z4794 u72 72),(R Z7757 u118 118),Z1155⟩,⟨Z2050,(R Z5607 u96 96),Z2050,Z2050⟩,⟨(R u49 Z2932 49),(R Z6220 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4150 u100 100),Z7146,(R Z481 u12 12)⟩,⟨Z1367,(R Z4893 u72 72),Z1367,Z1367⟩,⟨Z2240,(R Z5750 u96 96),Z2240,Z2240⟩,⟨Z3197,(R Z6528 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z695,Z4438,(R Z7260 u82 82),Z695⟩,⟨Z1546,Z5191,Z1546,Z1546⟩,⟨Z2390,Z5857,Z2390,Z2390⟩,⟨Z3375,Z6724,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3690,Z6889,(R u1 Z42 1)⟩,⟨Z1023,(R Z4662 u106 106),Z7646,Z1023⟩,⟨(R u102 Z1951 102),(R (R Z5454 u96 96) u100 100),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u116 (R u84 Z2691 84) 116),Z6135,(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩⟩,⟨⟨(R u102 Z283 102),Z3882,(R (R Z7051 u82 82) u118 118),(R u102 Z283 102)⟩,⟨(R u24 Z1196 24),(R (R Z4827 u72 72) u96 96),Z7798,(R u24 Z1196 24)⟩,⟨Z2107,Z5647,Z2107,Z2107⟩,⟨(R u58 (R u26 Z2984 26) 58),Z6306,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨(R u79 Z555 79),Z4262,(R Z7178 u82 82),(R u79 Z555 79)⟩,⟨(R u76 Z1430 76),Z5083,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u76 Z2275 76),(R Z5775 u100 100),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u127 Z3248 127),Z6556,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z717,(R Z4472 u96 96),Z7296,Z717⟩,⟨(R u24 Z1624 24),Z5348,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2476,Z5939,Z2476,Z2476⟩,⟨Z3465,(R Z6749 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3733,(R Z6913 u82 82),(R u65 Z115 65)⟩,⟨Z1072,Z4706,(R Z7680 u118 118),Z1072⟩,⟨Z1978,Z5484,Z1978,Z1978⟩,⟨Z2768,(R Z6163 u118 118),Z2768,Z2768⟩⟩,⟨⟨(R u24 Z356 24),(R Z3998 u72 72),Z7103,(R u24 Z356 24)⟩,⟨(R Z1285 u90 90),(R (R (R Z4852 u72 72) u96 96) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u58 Z2142 58),(R Z5690 u106 106),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨(R u127 Z3063 127),Z6420,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4304,(R Z7218 u82 82),(R u76 Z609 76)⟩,⟨Z1483,Z5119,Z1483,Z1483⟩,⟨Z2329,(R Z5821 u106 106),Z2329,Z2329⟩,⟨(R u63 Z3265 63),Z6611,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4524 u96 96),Z7411,(R u79 Z742 79)⟩,⟨(R Z1737 u38 38),(R Z5371 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2509 49),Z5995,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3538,Z6806,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3764,Z6977,(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1089 24),(R Z4760 u72 72),Z7718,(R u24 Z1089 24)⟩,⟨Z2022,Z5504,Z2022,Z2022⟩,⟨(R u127 Z2846 127),(R Z6199 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4034 u72 72),Z7123,(R u65 Z434 65)⟩,⟨(R u26 Z1302 26),(R Z4877 u72 72),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2191,(R (R Z5732 u96 96) u106 106),Z2191,Z2191⟩,⟨(R u63 Z3139 63),Z6472,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4350,(R Z7239 u82 82),(R u79 Z647 79)⟩,⟨Z1508,(R Z5146 u96 96),Z1508,Z1508⟩,⟨Z2358,(R Z5840 u106 106),Z2358,Z2358⟩,⟨(R Z3316 u96 96),Z6660,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4552 u96 96),(R Z7477 u118 118),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),(R Z5398 u106 106),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2534 113),Z6040,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3595,Z6830,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3616,Z6835,(R u1 Z7 1)⟩,⟨(R u15 Z768 15),(R Z4568 u100 100),Z7569,(R u15 Z768 15)⟩,⟨Z1820,Z5403,Z1820,Z1820⟩,⟨(R u113 Z2540 113),Z6062,(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨Z194,Z3810,Z6988,Z194⟩,⟨Z1094,(R Z4765 u72 72),Z7734,Z1094⟩,⟨Z2029,(R Z5587 u96 96),Z2029,Z2029⟩,⟨Z2855,(R Z6206 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z447 65),(R Z4044 u72 72),Z7131,(R u65 Z447 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),(R Z4882 u72 72),(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2212,(R (R Z5737 u96 96) u106 106),Z2212,Z2212⟩,⟨(R u127 Z3154 127),Z6495,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4358,(R Z7244 u82 82),(R u79 Z659 79)⟩,⟨(R u26 Z1513 26),(R Z5156 u100 100),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R Z2369 u38 38),(R Z5846 u106 106),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3325,(R Z6684 u118 118),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3665,Z6863,(R u65 Z30 65)⟩,⟨(R u84 Z948 84),Z4640,Z7613,(R u84 Z948 84)⟩,⟨(R Z1894 u38 38),(R Z5436 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2632 113),Z6106,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z244,Z3863,(R Z7029 u118 118),Z244⟩,⟨(R Z1176 u88 88),(R Z4800 u72 72),(R Z7774 u118 118),(R Z1176 u88 88)⟩,⟨(R Z2056 u38 38),Z5630,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u113 Z2958 113),Z6244,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4164 u106 106),Z7153,(R u15 Z524 15)⟩,⟨Z1389,(R Z4898 u72 72),Z1389,Z1389⟩,⟨Z2245,(R Z5764 u100 100),Z2245,Z2245⟩,⟨(R (R Z3225 u118 118) u122 122),Z6539,(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z704,Z4450,(R Z7268 u82 82),Z704⟩,⟨(R Z1551 u90 90),(R Z5320 u106 106),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5865,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3397,Z6735,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3701,Z6897,(R u65 Z63 65)⟩,⟨Z1051,Z4680,Z7654,Z1051⟩,⟨(R u102 Z1959 102),(R Z5460 u96 96),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2706 49),Z6143,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3922,(R Z7066 u118 118),(R Z294 u72 72)⟩,⟨(R u24 (R Z1205 u20 20) 24),(R Z4835 u72 72),Z7823,(R u24 (R Z1205 u20 20) 24)⟩,⟨Z2125,(R Z5655 u96 96),Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6335,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z595 76),(R Z4274 u100 100),(R Z7191 u82 82),(R u76 Z595 76)⟩,⟨Z1465,Z5089,Z1465,Z1465⟩,⟨Z2300,(R Z5781 u100 100),Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z6574,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z722,(R Z4488 u106 106),Z7338,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5355,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2492,(R Z5962 u82 82),Z2492,Z2492⟩,⟨Z3495,(R Z6755 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3742,Z6935,(R u65 Z127 65)⟩,⟨(R u24 Z1078 24),Z4720,Z7692,(R u24 Z1078 24)⟩,⟨Z2001,(R Z5490 u106 106),Z2001,Z2001⟩,⟨(R Z2779 u38 38),(R Z6176 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4008 u72 72) u96 96),Z7110,(R u24 Z370 24)⟩,⟨(R u26 Z1291 26),(R (R Z4857 u72 72) u96 96),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2147,(R (R Z5711 u96 96) u100 100),Z2147,Z2147⟩,⟨(R u116 Z3105 116),Z6432,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u76 Z614 76),Z4318,(R (R Z7225 u82 82) u118 118),(R u76 Z614 76)⟩,⟨Z1496,(R Z5127 u96 96),Z1496,Z1496⟩,⟨Z2342,Z5826,Z2342,Z2342⟩,⟨(R u63 Z3270 63),(R Z6624 u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4534 u96 96),Z7437,(R u79 Z747 79)⟩,⟨Z1771,(R Z5378 u100 100),Z1771,Z1771⟩,⟨(R u49 Z2522 49),Z6012,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3551,(R Z6816 u118 118),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3632,Z6841,(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4576 u100 100),(R Z7576 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1827,Z5408,Z1827,Z1827⟩,⟨(R u49 Z2548 49),Z6071,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3816,Z6996,(R u1 Z201 1)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4786 u72 72),(R Z7739 u118 118),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2037,(R Z5600 u96 96),Z2037,Z2037⟩,⟨(R Z2880 u52 52),(R Z6211 u82 82),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z455,Z4132,Z7137,Z455⟩,⟨Z1343,(R (R Z4886 u72 72) u106 106),Z1343,Z1343⟩,⟨Z2219,(R Z5742 u96 96),Z2219,Z2219⟩,⟨(R u127 Z3165 127),Z6508,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z688,Z4366,(R Z7250 u82 82),Z688⟩,⟨(R u26 Z1517 26),(R Z5175 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2377,(R Z5850 u106 106),Z2377,Z2377⟩,⟨Z3351,(R Z6714 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z35,Z3680,Z6869,Z35⟩,⟨Z960,(R Z4650 u106 106),Z7634,Z960⟩,⟨(R u102 Z1900 102),Z5442,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2636 113),Z6120,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z261,Z3873,(R Z7042 u82 82),Z261⟩,⟨Z1181,(R Z4805 u72 72),(R Z7780 u118 118),Z1181⟩,⟨(R u102 Z2070 102),(R Z5635 u106 106),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u58 (R u26 Z2972 26) 58),Z6260,(R u58 (R u26 Z2972 26) 58),(R u58 (R u26 Z2972 26) 58)⟩⟩,⟨⟨(R u15 Z531 15),Z4172,Z7159,(R u15 Z531 15)⟩,⟨Z1394,(R Z4902 u72 72),Z1394,Z1394⟩,⟨Z2253,(R (R Z5768 u100 100) u106 106),Z2253,Z2253⟩,⟨(R (R Z3229 u118 118) u122 122),Z6547,(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨Z709,Z4460,(R (R Z7276 u82 82) u118 118),Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5325,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5870,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3452,Z6739,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3718,(R Z6905 u82 82),(R u65 Z70 65)⟩,⟨Z1058,Z4690,Z7662,Z1058⟩,⟨(R u102 Z1968 102),(R Z5465 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2739 113),Z6148,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3955,Z7096,(R u15 Z320 15)⟩,⟨(R u26 Z1238 26),(R (R Z4839 u72 72) u100 100),(R Z7838 u118 118),(R u26 Z1238 26)⟩,⟨(R Z2134 u106 106),(R Z5659 u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3049 127),Z6404,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z602 76),(R Z4288 u106 106),(R Z7195 u82 82),(R u76 Z602 76)⟩,⟨Z1470,Z5094,Z1470,Z1470⟩,⟨Z2313,(R Z5785 u100 100),Z2313,Z2313⟩,⟨(R u127 Z3257 127),Z6584,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4502,Z7355,(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5363 u96 96) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2498,Z5980,Z2498,Z2498⟩,⟨Z3505,(R Z6760 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z139,Z3756,Z6961,Z139⟩,⟨Z1082,Z4732,Z7700,Z1082⟩,⟨Z2006,Z5495,Z2006,Z2006⟩,⟨(R u63 Z2820 63),(R Z6188 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z406,(R Z4020 u72 72),Z7114,Z406⟩,⟨(R u58 (R u26 Z1295 26) 58),(R (R Z4862 u72 72) u100 100),(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨(R u58 Z2152 58),(R (R Z5715 u96 96) u100 100),(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨Z3116,Z6452,Z3116,Z3116⟩⟩,⟨⟨Z618,(R Z4326 u96 96),(R Z7230 u82 82),Z618⟩,⟨(R u26 Z1501 26),(R (R Z5138 u96 96) u100 100),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨Z2347,Z5831,Z2347,Z2347⟩,⟨(R u63 Z3274 63),Z6637,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4542 u96 96),Z7448,(R u79 Z751 79)⟩,⟨Z1787,(R Z5390 u106 106),Z1787,Z1787⟩,⟨(R u113 Z2527 113),(R Z6023 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3574,Z6821,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,(R Z6846 u118 118),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4588 u100 100),Z7588,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1836,Z5412,Z1836,Z1836⟩,⟨(R u116 (R u113 Z2570 113) 116),Z6083,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩⟩,⟨⟨(R u65 Z225 65),Z3830,(R Z7007 u118 118),(R u65 Z225 65)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u118 118),(R Z4791 u72 72),(R Z7752 u118 118),(R (R (R Z1128 u82 82) u88 88) u118 118)⟩,⟨Z2047,(R Z5604 u96 96),Z2047,Z2047⟩,⟨Z2912,(R Z6216 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u26 Z476 26),Z4144,Z7141,(R u26 Z476 26)⟩,⟨Z1363,(R Z4890 u72 72),Z1363,Z1363⟩,⟨Z2236,(R Z5747 u96 96),Z2236,Z2236⟩,⟨(R u58 Z3194 58),Z6519,(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨Z692,(R Z4428 u96 96),(R (R Z7255 u82 82) u118 118),Z692⟩,⟨Z1534,Z5187,Z1534,Z1534⟩,⟨Z2384,Z5854,Z2384,Z2384⟩,⟨Z3359,Z6721,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3686,(R Z6879 u118 118),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z4658 u106 106),(R Z7641 u118 118),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u102 Z1907 102),Z5450,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u116 Z2684 116),Z6130,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R Z273 u38 38),Z3879,(R Z7047 u82 82),(R Z273 u38 38)⟩,⟨(R u24 Z1190 24),(R Z4810 u72 72),Z7787,(R u24 Z1190 24)⟩,⟨Z2095,Z5640,Z2095,Z2095⟩,⟨(R u58 (R u26 Z2980 26) 58),Z6298,(R u58 (R u26 Z2980 26) 58),(R u58 (R u26 Z2980 26) 58)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4186,(R Z7175 u82 82),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u26 Z1407 26),(R Z5077 u96 96),(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨(R Z2264 u12 12),(R (R Z5772 u100 100) u106 106),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u63 Z3237 63),Z6553,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z714,Z4468,(R Z7283 u82 82),Z714⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5344,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2465,Z5915,Z2465,Z2465⟩,⟨Z3460,Z6743,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R Z6910 u82 82),(R u1 Z92 1)⟩,⟨Z1069,Z4698,Z7673,Z1069⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5471 u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R Z2750 u118 118),Z6155,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u79 Z344 79),(R Z3988 u72 72),Z7100,(R u79 Z344 79)⟩,⟨Z1280,(R Z4847 u72 72),Z1280,Z1280⟩,⟨(R u58 Z2139 58),(R Z5669 u100 100),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u127 Z3057 127),Z6412,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z606 76),Z4298,(R Z7215 u82 82),(R u76 Z606 76)⟩,⟨Z1480,Z5100,Z1480,Z1480⟩,⟨Z2326,(R Z5818 u106 106),Z2326,Z2326⟩,⟨(R u127 Z3261 127),(R Z6595 u118 118),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4514 u96 96) u100 100),(R Z7381 u118 118),(R u15 Z735 15)⟩,⟨(R Z1734 u38 38),(R Z5368 u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2503,Z5990,Z2503,Z2503⟩,⟨Z3524,Z6781,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3761,Z6972,(R (R Z162 u12 12) u20 20)⟩,⟨Z1086,(R Z4756 u72 72),(R Z7710 u118 118),Z1086⟩,⟨Z2013,Z5499,Z2013,Z2013⟩,⟨(R u127 Z2837 127),(R Z6195 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4028 u72 72),Z7120,(R u1 Z421 1)⟩,⟨(R u26 Z1299 26),(R (R Z4866 u72 72) u100 100),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R u58 Z2156 58),(R Z5729 u96 96),(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R u63 Z3127 63),Z6460,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4344 u106 106),(R Z7234 u82 82),(R u15 Z634 15)⟩,⟨(R u26 Z1505 26),(R Z5143 u96 96),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2352,Z5837,Z2352,Z2352⟩,⟨(R u127 Z3295 127),Z6655,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4547 u96 96),(R Z7459 u118 118),(R u79 Z755 79)⟩,⟨Z1808,Z5395,Z1808,Z1808⟩,⟨(R u113 Z2531 113),(R Z6034 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3589,Z6825,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3651,(R Z6854 u118 118),(R u65 Z26 65)⟩,⟨Z935,Z4630,Z7593,Z935⟩,⟨Z1885,Z5416,Z1885,Z1885⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6095 u118 118),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩⟩,⟨⟨(R u65 Z233 65),Z3854,(R Z7020 u118 118),(R u65 Z233 65)⟩,⟨Z1167,(R Z4795 u72 72),Z7759,Z1167⟩,⟨(R Z2051 u38 38),(R Z5613 u100 100),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u113 Z2952 113),(R (R Z6226 u82 82) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4152 u100 100),Z7147,(R u76 Z486 76)⟩,⟨Z1369,(R Z4894 u72 72),Z1369,Z1369⟩,⟨Z2241,(R Z5751 u96 96),Z2241,Z2241⟩,⟨Z3201,Z6534,Z3201,Z3201⟩⟩,⟨⟨Z696,Z4440,(R Z7261 u82 82),Z696⟩,⟨(R (R Z1547 u90 90) u96 96),Z5314,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u102 Z2394 102),Z5858,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨Z3378,Z6726,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,Z6890,(R u1 Z43 1)⟩,⟨Z1025,(R Z4664 u106 106),Z7647,Z1025⟩,⟨(R u102 Z1952 102),(R Z5456 u96 96),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u116 (R Z2694 u100 100) 116),Z6136,(R u116 (R Z2694 u100 100) 116),(R u116 (R Z2694 u100 100) 116)⟩⟩,⟨⟨Z290,Z3883,Z7057,Z290⟩,⟨(R u24 Z1197 24),(R (R Z4828 u72 72) u100 100),Z7799,(R u24 Z1197 24)⟩,⟨Z2108,Z5648,Z2108,Z2108⟩,⟨(R u58 Z2986 58),Z6310,(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨(R u79 Z556 79),Z4266,(R Z7179 u82 82),(R u79 Z556 79)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5084,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u76 Z2278 76),(R Z5776 u100 100),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u127 Z3249 127),(R Z6562 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z718,(R Z4474 u100 100),Z7300,Z718⟩,⟨Z1629,Z5349,Z1629,Z1629⟩,⟨Z2477,(R Z5947 u118 118),Z2477,Z2477⟩,⟨Z3467,(R Z6751 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3735,(R (R Z6915 u82 82) u118 118),(R u65 Z116 65)⟩,⟨Z1074,Z4710,Z7688,Z1074⟩,⟨Z1980,Z5486,Z1980,Z1980⟩,⟨Z2775,(R Z6164 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u24 Z365 24),(R Z4000 u72 72),(R Z7105 u118 118),(R u24 Z365 24)⟩,⟨(R Z1286 u90 90),(R (R Z4853 u72 72) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2143,(R Z5692 u106 106),Z2143,Z2143⟩,⟨Z3068,Z6423,Z3068,Z3068⟩⟩,⟨⟨(R u76 Z610 76),Z4306,(R Z7220 u82 82),(R u76 Z610 76)⟩,⟨Z1490,(R Z5120 u106 106),Z1490,Z1490⟩,⟨Z2338,(R Z5822 u106 106),Z2338,Z2338⟩,⟨(R u63 Z3266 63),Z6614,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4526 u96 96) u106 106),Z7424,(R u79 Z743 79)⟩,⟨(R u102 Z1757 102),(R Z5372 u96 96),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u49 Z2510 49),Z5996,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3545,Z6807,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3765,Z6978,(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1090 24),(R (R Z4761 u72 72) u106 106),Z7723,(R u24 Z1090 24)⟩,⟨Z2024,Z5505,Z2024,Z2024⟩,⟨(R u127 Z2847 127),(R Z6200 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4036 u72 72),Z7124,(R u65 Z437 65)⟩,⟨(R u58 (R u26 Z1303 26) 58),(R Z4878 u72 72),(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2192,(R (R Z5733 u96 96) u106 106),Z2192,Z2192⟩,⟨(R u63 Z3140 63),Z6479,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4353,(R Z7240 u82 82),(R u79 Z648 79)⟩,⟨Z1509,(R Z5147 u96 96),Z1509,Z1509⟩,⟨Z2360,(R Z5841 u106 106),Z2360,Z2360⟩,⟨Z3317,(R Z6667 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z761 15),(R Z4560 u100 100),Z7479,(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),(R Z5399 u106 106),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2535 113),Z6050,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3596,Z6831,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37761 ok37761)
