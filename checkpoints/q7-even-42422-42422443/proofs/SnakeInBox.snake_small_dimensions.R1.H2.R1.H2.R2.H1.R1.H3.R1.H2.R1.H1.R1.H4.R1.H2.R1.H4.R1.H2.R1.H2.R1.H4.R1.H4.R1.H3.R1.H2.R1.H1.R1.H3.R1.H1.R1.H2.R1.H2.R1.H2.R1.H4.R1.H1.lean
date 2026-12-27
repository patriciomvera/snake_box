import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s27985 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 774711505823563816) (lf 57349) (lf 57349)) (node (lf 1044928033423917192) (lf 927833887450136616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 133605092925651) (lf 122609103093808) (lf 133605092925651) (lf 133605092925651)) (node (lf 68727597867093) (lf 13288439878) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13624369291) (lf 1008908582051905594) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 9150512896649229615148) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 9224371956382669815962) (lf 747672308155727880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 68726792364093)) (node (node (lf 14429642899) (lf 117653515960344) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648923) (lf 1117009263874179124) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876163) (lf 9002947938064399990804) (lf 1876163) (lf 1876163)) (lf 3277077)) (node (node (lf 15100813469) (lf 837755296490618908) (lf 15100813469) (lf 15100813469)) (node (lf 44535120453641) (lf 8855419056655101018196) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846250187) (lf 103365502009386) (lf 16846250187) (lf 16846250187)) (lf 3244381))) (node (node (node (lf 1335435) (lf 927836092177694764) (lf 1335435) (lf 1335435)) (node (lf 6862972516324592599178) (lf 8265123222106065813544) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14832804051) (lf 990895278490615868) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982863588) (lf 15570141288) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 11745222791) (lf 783712100156669976) (lf 11745222791) (lf 11745222791)) (node (lf 64325524299827) (lf 95662343880750) (lf 64325524299827) (lf 64325524299827)) (node (lf 68725718556701) (lf 111059801817096) (lf 68725718556701) (lf 68725718556701)) (lf 1153060609204125884)) (node (node (lf 12550627467) (lf 117653516124184) (lf 12550627467) (lf 12550627467)) (node (lf 68723570860061) (lf 1116992771199664182) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693605) (lf 11006246948) (lf 7315693605) (lf 7315693605)) (lf 3211559)) (node (node (lf 95119098552453) (lf 8265069172313467502620) (lf 95119098552453) (lf 95119098552453)) (node (lf 8634058124478159274122) (lf 9150666047623862812768) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175194347) (lf 891816085010481200) (lf 16175194347) (lf 16175194347)) (lf 3244397))) (node (node (node (lf 4764803079) (lf 107214061076526) (lf 4764803079) (lf 4764803079)) (node (lf 11068316686594672508964) (lf 8264925065921484406828) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14430134423) (lf 14093639762) (lf 14430134423) (lf 14430134423)) (lf 16577781943)) (node (node (lf 10403094675) (lf 963862685005709336) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8265123225404600696878) (lf 30239992635415) (lf 30239992635415)) (node (lf 1135030266232520860) (lf 738671709997269012) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 2056415)) (node (node (lf 12684861589) (lf 1008926169741606936) (lf 12684861589) (lf 12684861589)) (node (lf 138551150198940) (lf 1008919572671742024) (lf 138551150198940) (lf 138551150198940)) (node (lf 16040911015) (lf 9002857874867945439268) (lf 16040911015) (lf 16040911015)) (lf 3506497)) (node (node (lf 100616656707719) (lf 7600833269868454576168) (lf 100616656707719) (lf 100616656707719)) (node (lf 113813078204559) (lf 860280997248581652) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279995991999184976) (lf 1044946171204288560) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (lf 3187075))) (node (node (node (lf 79791760605869319544422404) (lf 116561319460916) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176664260774) (lf 7822239236948668891180) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 134155384815724) (lf 1794139) (lf 1794139)) (lf 8255135803)) (node (node (lf 83418980840616371656237074) (lf 1116987273641295896) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 991287) (lf 1080966172666970164) (lf 991287) (lf 991287)) (node (lf 106390194929471084095471648) (lf 103364025614356) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 1056881)) (node (node (lf 1269903) (lf 8043537106642709839900) (lf 1269903) (lf 1269903)) (node (lf 1728707) (lf 1135039055815114824) (lf 1728707) (lf 1728707)) (node (lf 136904835915945) (lf 936839987327270950) (lf 136904835915945) (lf 136904835915945)) (lf 3490127)) (node (node (lf 3288670245) (lf 837761893560385576) (lf 3288670245) (lf 3288670245)) (node (lf 7584096337) (lf 11006631972) (lf 7584096337) (lf 7584096337)) (node (lf 7852679251) (lf 114361826410556) (lf 7852679251) (lf 7852679251)) (lf 13086654488)))) (node (node (node (node (lf 155659) (lf 107213658423336) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1116985074618269736) (lf 1400875) (lf 1400875)) (node (lf 133605361377491) (lf 14966161456) (lf 133605361377491) (lf 133605361377491)) (node (lf 112434676557187077582258228) (lf 13556875338) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 1286277) (lf 131952334995528) (lf 1286277) (lf 1286277)) (node (lf 133603213598867) (lf 8043744281021662281772) (lf 133603213598867) (lf 133603213598867)) (node (lf 53332555816989) (lf 93467615510536) (lf 53332555816989) (lf 53332555816989)) (lf 139105067245789)) (node (node (lf 963870385950048390) (lf 136347495333912) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001260109979) (lf 1117010363385823284) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892547) (lf 7674593222366639472676) (lf 1892547) (lf 1892547)) (lf 3490077)) (node (node (lf 352291) (lf 1008892084880834588) (lf 352291) (lf 352291)) (node (lf 1477224663142154248) (lf 9150666041026793046100) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7584194667) (lf 114360618450986) (lf 7584194667) (lf 7584194667)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 963864889196724268) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 9150593959243499175976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 1098983325056270396) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982748884) (lf 7748569368537659473990) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1712271) (lf 954848888546885656) (lf 1712271) (lf 1712271)) (node (lf 4094074917) (lf 1080959575597154350) (lf 4094074917) (lf 4094074917)) (node (lf 139103322218715) (lf 9127690248) (lf 139103322218715) (lf 139103322218715)) (lf 1056863)) (node (node (lf 1286173) (lf 136347495497752) (lf 1286173) (lf 1286173)) (node (lf 4094009373) (lf 9150512902146787754038) (lf 4094009373) (lf 4094009373)) (node (lf 16443547813) (lf 1044925280483147812) (lf 16443547813) (lf 16443547813)) (lf 3506479)) (node (node (lf 1026915284316102818) (lf 8265105201110486532124) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 7315628113) (lf 105015306608690) (lf 7315628113) (lf 7315628113)) (node (lf 16040943823) (lf 103361341259824) (lf 16040943823) (lf 16040943823)) (lf 3441009))) (node (node (node (lf 11208302727) (lf 954870335063883822) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 819749693805723692) (lf 12684992677) (lf 12684992677)) (node (lf 135804116164807) (lf 14967079004) (lf 135804116164807) (lf 135804116164807)) (lf 8121131113)) (node (node (lf 14161207443) (lf 1134999473395925016) (lf 14161207443) (lf 14161207443)) (node (lf 135801968320663) (lf 9150593962542034059310) (lf 135801968320663) (lf 135801968320663)) (node (lf 794719) (lf 801722100888240148) (lf 794719) (lf 794719)) (lf 2023615)) (node (node (lf 8117414157133615939732) (lf 1135030259721961496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1564859) (lf 1080980466318344264) (lf 1564859) (lf 1564859)) (node (lf 9076870068535266164902) (lf 115459727441956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211591)) (node (node (lf 127005338427527) (lf 8264916056523206393896) (lf 127005338427527) (lf 127005338427527)) (node (lf 8781650092566125297806) (lf 12819005460) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 111225898279995991730552880) (lf 127550597431344) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3506557))) (node (node (node (lf 11342520453) (lf 123158389325876) (lf 11342520453) (lf 11342520453)) (node (lf 3288719405) (lf 9150422824656682041388) (lf 3288719405) (lf 3288719405)) (node (lf 121510733439179) (lf 7674512142180183867400) (lf 121510733439179) (lf 121510733439179)) (lf 16980598971)) (node (node (lf 117108525670547) (lf 927837185984806936) (lf 117108525670547) (lf 117108525670547)) (node (lf 434201) (lf 116553870278708) (lf 434201) (lf 434201)) (node (lf 15101304993) (lf 108861583835156) (lf 15101304993) (lf 15101304993)) (lf 17249050849)) (node (node (lf 1826967) (lf 774704901304713244) (lf 1826967) (lf 1826967)) (node (lf 98530627489893313900199942) (lf 8265105228598277226574) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803241) (lf 115459861659686) (lf 136905372803241) (lf 136905372803241)) (lf 3162451)) (node (node (lf 7046766629) (lf 981877083783725096) (lf 7046766629) (lf 7046766629)) (node (lf 15101206735) (lf 1004406082137194534) (lf 15101206735) (lf 15101206735)) (node (lf 7718199347) (lf 909830486070214716) (lf 7718199347) (lf 7718199347)) (lf 113262784528408)))) (node (node (node (node (lf 1204357) (lf 783720904101576748) (lf 1204357) (lf 1204357)) (node (lf 90068884532266470469812234) (lf 9298086847040151207976) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8929206032956583854226) (lf 12819251250) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 13959528528) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 1008923975214694486) (lf 1171471) (lf 1171471)) (node (lf 1089973376418857106) (lf 8855446056262632734764) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 6241869853) (lf 936823494652854280) (lf 6241869853) (lf 6241869853)) (lf 141304224719037)) (node (node (lf 6107144219) (lf 981884780365135896) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029082) (lf 1080987063388209204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1925283) (lf 6936741473815424745508) (lf 1925283) (lf 1925283)) (lf 3522847)) (node (node (lf 1400995) (lf 7822257242551085383708) (lf 1400995) (lf 1400995)) (node (lf 6107553867) (lf 9150566962934502342742) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 8117504234619358806058) (lf 7584194605) (lf 7584194605)) (lf 3539297))) (node (node (node (lf 1122437) (lf 1008900885470511148) (lf 1122437) (lf 1122437)) (node (lf 59926672416811) (lf 9298275998224501112872) (lf 59926672416811) (lf 59926672416811)) (node (lf 16443416725) (lf 14966898758) (lf 16443416725) (lf 16443416725)) (node (lf 113038991888536552793096246) (lf 8117513259410799607882) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1712289) (lf 1134992876326060056) (lf 1712289) (lf 1712289)) (node (lf 7852171301) (lf 981880382318772270) (lf 7852171301) (lf 7852171301)) (node (lf 139103053766813) (lf 1044909887589253128) (lf 139103053766813) (lf 139103053766813)) (lf 14093889000144529899614)) (node (node (lf 10478164998020239958042) (lf 1080977167783411736) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 68723570810909) (lf 8265123229802647207990) (lf 68723570810909) (lf 68723570810909)) (node (lf 7047274535) (lf 97867541135396) (lf 7047274535) (lf 7047274535)) (lf 3195187)) (node (node (lf 1368103) (lf 8855446047466539712540) (lf 1368103) (lf 1368103)) (node (lf 100949364644900102929465358) (lf 127556167467103) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 13959299120) (lf 16040714415) (lf 16040714415)) (lf 3539313))) (node (node (node (lf 11208417415) (lf 1080971124630487086) (lf 11208417415) (lf 11208417415)) (node (lf 25841409253391) (lf 954857684640104492) (lf 25841409253391) (lf 25841409253391)) (node (lf 16711868629) (lf 1564780) (lf 16711868629) (lf 16711868629)) (lf 141303956283625)) (node (node (lf 7748434236364146507923) (lf 837764092583575576) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1107989974220062870) (lf 963870381587218484) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1843423) (lf 990873288056373268) (lf 1843423) (lf 1843423)) (lf 9445859000902036996286)) (node (node (lf 778267) (lf 6420223628153316507676) (lf 778267) (lf 778267)) (node (lf 401441) (lf 1008923970718318664) (lf 401441) (lf 401441)) (node (lf 62129453998121) (lf 134151425392676) (lf 62129453998121) (lf 62129453998121)) (lf 3457353)) (node (node (lf 8486322021408760414342) (lf 783718697629237288) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436465225) (lf 1004417076045676564) (lf 5436465225) (lf 5436465225)) (node (lf 1153054011731804368) (lf 114361155321906) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3408255))) (node (node (node (lf 5033517067) (lf 136350381572148) (lf 5033517067) (lf 5033517067)) (node (lf 3288703017) (lf 1008900880974020652) (lf 3288703017) (lf 3288703017)) (node (lf 121510733373595) (lf 738665108900970504) (lf 121510733373595) (lf 121510733373595)) (lf 16846250171)) (node (node (lf 116558702747794) (lf 1080959575597105176) (lf 116558702747794) (lf 116558702747794)) (node (lf 335897) (lf 136347495497780) (lf 335897) (lf 335897)) (node (lf 9445746397716005126304) (lf 120956211920916) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1157563659344281824)) (node (node (lf 1318945) (lf 8264916049926136627228) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 8265123242996786741326) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465768) (lf 7674737338654227218470) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3342675)) (node (node (lf 57727649128457) (lf 1134999473396023336) (lf 57727649128457) (lf 57727649128457)) (node (lf 1728595) (lf 1099000915765919782) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 9002947960054632546364) (lf 16443662515) (lf 16443662515)) (lf 123156241842200)))) (node (node (node (node (lf 1204359) (lf 819749701120606252) (lf 1204359) (lf 1204359)) (node (lf 102815948431499) (lf 8855392010868080934952) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 12819333180) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104933028053) (lf 134154512400466) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1433743) (lf 1080987066810892384) (lf 1433743) (lf 1433743)) (node (lf 3557187605) (lf 9298239971626505338924) (lf 3557187605) (lf 3557187605)) (node (lf 6510321693) (lf 9002812823478508863496) (lf 6510321693) (lf 6510321693)) (lf 1153060609606975676)) (node (node (lf 12550643867) (lf 1135007169977434136) (lf 12550643867) (lf 12550643867)) (node (lf 4094124085) (lf 1135039055815114804) (lf 4094124085) (lf 4094124085)) (node (lf 1876069) (lf 8117333094534983532580) (lf 1876069) (lf 1876069)) (lf 3260709)) (node (node (lf 88255274414894044227608610) (lf 963856087936204828) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1053962173398212802) (lf 9298167939321234718810) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 11945787440) (lf 1957999) (lf 1957999)) (lf 3342691))) (node (node (node (lf 1351813) (lf 1116999921515298860) (lf 1351813) (lf 1351813)) (node (lf 33538393350181) (lf 783720897994670124) (lf 33538393350181) (lf 33538393350181)) (node (lf 12618104422856248672278) (lf 13960208464) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712130743) (lf 1044949470007853136) (lf 16712130743) (lf 16712130743))) (node (node (lf 3422724115) (lf 819747494782369816) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299797) (lf 8855364992568851546158) (lf 64325524299797) (lf 64325524299797)) (node (lf 139103053717661) (lf 6936714443421567451156) (lf 139103053717661) (lf 139103053717661)) (lf 2105567)) (node (node (lf 12684861595) (lf 1117009263874179096) (lf 12684861595) (lf 12684861595)) (node (lf 139100906021021) (lf 9298113878533520130106) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577798375) (lf 103365099356196) (lf 16577798375) (lf 16577798375)) (lf 3277117)) (node (node (lf 88859811084653856798556166) (lf 774711498374479912) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300559) (lf 14966390792) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722695761) (lf 884784) (lf 62129722695761) (lf 62129722695761)) (lf 3342709))) (node (node (node (lf 1122313) (lf 107214866432052) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 1080958476085526572) (lf 96218744414351) (lf 96218744414351)) (node (lf 136354475983060) (lf 16375513183) (lf 136354475983060) (lf 136354475983060)) (lf 1153058410315284712)) (node (node (lf 46731190542357) (lf 963864884028997656) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691421721) (lf 1116992771199516724) (lf 3691421721) (lf 3691421721)) (node (lf 1843297) (lf 97866467393556) (lf 1843297) (lf 1843297)) (lf 8658034801)) (node (node (lf 1319055) (lf 756690504137375772) (lf 1319055) (lf 1319055)) (node (lf 614467) (lf 1117012562409111624) (lf 614467) (lf 614467)) (node (lf 108807751488355205487591464) (lf 8560226089090658467876) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359055)) (node (node (lf 2751782949) (lf 8264925063722461151272) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434569) (lf 105014366699556) (lf 62127843434569) (lf 62127843434569)) (node (lf 1153054011731804368) (lf 8117504239017405317170) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 107213926793240))) (node (node (node (lf 1663115) (lf 138551552344116) (lf 1663115) (lf 1663115)) (node (lf 1466419) (lf 7822347323339725979692) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 7674584199774221926408) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 68727732084845)) (node (node (lf 1237015) (lf 102258474123288) (lf 1237015) (lf 1237015)) (node (lf 11584825526706189451290) (lf 1117005965339246644) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 106994141370981130044981282) (lf 8117459186528457113620) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 270361) (lf 783712101901647900) (lf 270361) (lf 270361)) (node (lf 1035941177349128326) (lf 9298167932724164952142) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7315742763) (lf 936842186350526506) (lf 7315742763) (lf 7315742763)) (lf 3424599)) (node (node (lf 128104447402121) (lf 8264961092519480180776) (lf 128104447402121) (lf 128104447402121)) (node (lf 102158438002440724053245970) (lf 14966669354) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 111063962566726) (lf 16846315699) (lf 16846315699)) (lf 136352529055768))))) (node (node (node (node (node (lf 155653) (lf 783718705078321192) (lf 155653) (lf 155653)) (node (lf 1044928033423917192) (lf 954855485617012776) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 118211795902611) (lf 114362027737136) (lf 118211795902611) (lf 118211795902611)) (node (lf 68727597867061) (lf 134153707094086) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 13624500363) (lf 1080966176089964602) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 8855392013067104190508) (lf 102816619585683) (lf 102816619585683)) (node (lf 1810525) (lf 8560036922513145774088) (lf 1810525) (lf 1810525)) (lf 114852675792889672658288700)) (node (node (lf 12282159239) (lf 119852807651352) (lf 12282159239) (lf 12282159239)) (node (lf 103916399583387) (lf 1135023662652096564) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 1044916484659019796) (lf 1876131) (lf 1876131)) (lf 3293461)) (node (node (lf 1843361) (lf 85766739230748) (lf 1843361) (lf 1843361)) (node (lf 57729259986953) (lf 9150566961834990714964) (lf 57729259986953) (lf 57729259986953)) (node (lf 16846250155) (lf 7453331375972059414570) (lf 16846250155) (lf 16846250155)) (lf 3318163))) (node (node (node (lf 1597579) (lf 927848737165393964) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 8855419032465845207080) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 16443416787) (lf 1004423675799896124) (lf 16443416787) (lf 16443416787)) (node (lf 1135043461982863572) (lf 134155988795496) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 13892706439) (lf 85765396856856) (lf 13892706439) (lf 13892706439)) (node (lf 29140480991253) (lf 927837185984856110) (lf 29140480991253) (lf 29140480991253)) (node (lf 8389369885) (lf 114358336749576) (lf 8389369885) (lf 8389369885)) (lf 1056891)) (node (node (lf 14698111115) (lf 119852807815192) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 7822347328837284118582) (lf 4094074925) (lf 4094074925)) (node (lf 7852564517) (lf 891802890870849572) (lf 7852564517) (lf 7852564517)) (lf 3162411)) (node (node (lf 125905692598437) (lf 8265096193911231774748) (lf 125905692598437) (lf 125905692598437)) (node (lf 6241787979) (lf 9298240000213807661152) (lf 6241787979) (lf 6241787979)) (node (lf 16175194343) (lf 909830483788398640) (lf 16175194343) (lf 16175194343)) (lf 3285391))) (node (node (node (lf 4765048839) (lf 878301994572759086) (lf 4765048839) (lf 4765048839)) (node (lf 103915460059301) (lf 8855220876281263800364) (lf 103915460059301) (lf 103915460059301)) (node (lf 16577650887) (lf 14966997074) (lf 16577650887) (lf 16577650887)) (lf 16577650871)) (node (node (lf 12013707411) (lf 1008898681950502936) (lf 12013707411) (lf 12013707411)) (node (lf 100617327796375) (lf 9150566940944269787182) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 9002749779680795328532) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 2056383)) (node (node (lf 14832345237) (lf 1117012562409111576) (lf 14832345237) (lf 14832345237)) (node (lf 1135011022429847708) (lf 1080977167783411784) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781959) (lf 108862657576996) (lf 16577781959) (lf 16577781959)) (lf 3522881)) (node (node (lf 127005875314855) (lf 7822194198753371848744) (lf 127005875314855) (lf 127005875314855)) (node (lf 131405532717199) (lf 105013292957716) (lf 131405532717199) (lf 131405532717199)) (node (lf 111225898279995991999184944) (lf 114356457701424) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (lf 3219847))) (node (node (node (lf 9740205152083657170950) (lf 117660831105076) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176664260750) (lf 8855256905078282829868) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 104575551798932480008470554) (lf 6051198663690790535176) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (lf 16980599027)) (node (node (lf 83418980840614172431630340) (lf 1135001672419213336) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3691323417) (lf 1116994970222805044) (lf 3691323417) (lf 3691323417)) (node (lf 12987084341976450596896) (lf 7674692292762348781588) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 1056865)) (node (node (lf 1564827) (lf 8264898035527627112476) (lf 1564827) (lf 1564827)) (node (lf 1630279) (lf 7896161339924160348238) (lf 1630279) (lf 1630279)) (node (lf 136905372803301) (lf 1044926379994775590) (lf 136905372803301) (lf 136905372803301)) (lf 3539279)) (node (node (lf 26940786647049) (lf 92363808997416) (lf 26940786647049) (lf 26940786647049)) (node (lf 62128917192777) (lf 14966620196) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 120958896275516) (lf 7852679219) (lf 7852679219)) (lf 100066497314840)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819747502097350696) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 32438747504683) (lf 1134999473396187176) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605092909203) (lf 134153237332016) (lf 133605092909203) (lf 133605092909203)) (node (lf 112434528969722038816768052) (lf 115462680232016) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1417349) (lf 138549404860488) (lf 1417349) (lf 1417349)) (node (lf 837769598262853778) (lf 9150548925446248644652) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6241869909) (lf 765686710691774472) (lf 6241869909) (lf 6241869909)) (lf 139105067245757)) (node (node (lf 1677893641) (lf 138546787024920) (lf 1677893641) (lf 1677893641)) (node (lf 138001260044443) (lf 1008926169741606964) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892515) (lf 8560036937906308562980) (lf 1892515) (lf 1892515)) (lf 3522845)) (node (node (lf 417827) (lf 1080949679992504348) (lf 417827) (lf 417827)) (node (lf 12101532530700077023240) (lf 9298239993616737894484) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 8389501035) (lf 127554758180906) (lf 8389501035) (lf 8389501035)) (lf 3473761))) (node (node (node (lf 1409359877) (lf 963877534184423468) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 9298167911833444024360) (lf 1417261) (lf 1417261)) (node (lf 134704470319253) (lf 1099000917242314812) (lf 134704470319253) (lf 134704470319253)) (node (lf 2023543) (lf 8117513257211776352326) (lf 2023543) (lf 2023543))) (node (node (lf 14026924169) (lf 1008892084880637976) (lf 14026924169) (lf 14026924169)) (node (lf 4094074901) (lf 1116988373152989230) (lf 4094074901) (lf 4094074901)) (node (lf 123709890977949) (lf 134149546344456) (lf 123709890977949) (lf 123709890977949)) (lf 1007727)) (node (node (lf 33537319477269) (lf 954876376337989656) (lf 33537319477269) (lf 33537319477269)) (node (lf 8389107757) (lf 8265096208204882935862) (lf 8389107757) (lf 8389107757)) (node (lf 134155989721252) (lf 90167201628196) (lf 134155989721252) (lf 134155989721252)) (lf 3522863)) (node (node (lf 8412490009117514285188) (lf 8265123215508996046876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1495254456089575498) (lf 105015977697340) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 16040943791) (lf 1098981670956531760) (lf 16040943791) (lf 16040943791)) (lf 3457393))) (node (node (node (lf 13355786375) (lf 963877534318641198) (lf 13355786375) (lf 13355786375)) (node (lf 103365704237220) (lf 837764092583641132) (lf 103365704237220) (lf 103365704237220)) (node (lf 118211661586583) (lf 15570821224) (lf 118211661586583) (lf 118211661586583)) (lf 136905775554793)) (node (node (lf 12013756563) (lf 783720896249823256) (lf 12013756563) (lf 12013756563)) (node (lf 855784546461073558) (lf 9150666020136072118318) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778331) (lf 846758097833033748) (lf 778331) (lf 778331)) (lf 1958111)) (node (node (lf 270363) (lf 1117024657037197336) (lf 270363) (lf 270363)) (node (lf 1564855) (lf 1117009263874179144) (lf 1564855) (lf 1564855)) (node (lf 1908841) (lf 120957285662756) (lf 1908841) (lf 1908841)) (lf 3227975)) (node (node (lf 6715398561535624495238) (lf 8855211866882985787432) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8781650092566125265038) (lf 9932890132) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 111225898279994892218925104) (lf 7674692309255023198258) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3539325))) (node (node (node (lf 92368171745412) (lf 131952334995508) (lf 92368171745412) (lf 92368171745412)) (node (lf 62125695688749) (lf 9297996777246626889772) (lf 62125695688749) (lf 62125695688749)) (node (lf 138003542139091) (lf 9002677715489687502856) (lf 138003542139091) (lf 138003542139091)) (lf 16846315739)) (node (node (lf 117108525670533) (lf 954858784151683096) (lf 117108525670533) (lf 117108525670533)) (node (lf 991285) (lf 119852807815220) (lf 991285) (lf 991285)) (node (lf 141302345474257) (lf 111060607123476) (lf 141302345474257) (lf 141302345474257)) (lf 17249018097)) (node (node (lf 1564815) (lf 6862963500321660567580) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 8855401038958056620110) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 127554489745446) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3195219)) (node (node (lf 57727112224777) (lf 1008898681950601256) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948559) (lf 12819152934) (lf 16174948559) (lf 16174948559)) (node (lf 16577896691) (lf 8117504244514963456060) (lf 16577896691) (lf 16577896691)) (lf 116561319460888)))) (node (node (node (node (lf 1335429) (lf 878297596391964716) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 7896161319033439420456) (lf 102816082665643) (lf 102816082665643)) (node (lf 8929206034056095482002) (lf 11946156082) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 134154378182736) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 5301985295) (lf 1008923977362178134) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 9150593961442522431532) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 990866690986606600) (lf 68725718605853) (lf 68725718605853)) (lf 141304224522429)) (node (node (lf 6107389979) (lf 1008906378532012056) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 1117015860944044084) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1990851) (lf 93469494558756) (lf 1990851) (lf 1990851)) (lf 3178789)) (node (node (lf 1466531) (lf 8855274910680699322396) (lf 1466531) (lf 1466531)) (node (lf 99740291233317385788735498) (lf 8855446079352376918102) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389501029) (lf 936842188229836842) (lf 8389501029) (lf 8389501029)) (lf 3162467))) (node (node (node (lf 10000343173) (lf 1008913530458210348) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 783720896652492844) (lf 33538124898341) (lf 33538124898341)) (node (lf 134705007206549) (lf 13557555274) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 990902975944425546) (lf 16712130803) (lf 16712130803))) (node (node (lf 14027071625) (lf 774711497837576216) (lf 14027071625) (lf 14027071625)) (node (lf 7852171285) (lf 1008901980485648430) (lf 7852171285) (lf 7852171285)) (node (lf 139103322218709) (lf 6272631656766815633428) (lf 139103322218709) (lf 139103322218709)) (lf 2105595)) (node (node (lf 10478164998020038606868) (lf 981901273039798296) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 95509714816837451367415836) (lf 8855446061760190873654) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7986798663) (lf 7305712384087305895972) (lf 7986798663) (lf 7986798663)) (lf 3326259)) (node (node (lf 30239724199943) (lf 9298167905236374257692) (lf 30239724199943) (lf 30239724199943)) (node (lf 100949364644900102929432590) (lf 105012487651336) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 14093533232) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3178869))) (node (node (node (lf 13355901063) (lf 100066497314868) (lf 13355901063) (lf 13355901063)) (node (lf 61026049810471) (lf 963864884029063212) (lf 61026049810471) (lf 61026049810471)) (node (lf 16711950551) (lf 884831) (lf 16711950551) (lf 16711950551)) (lf 17249018101)) (node (node (lf 1220629) (lf 94562832187416) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 981884780365135924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827035) (lf 81371108605972) (lf 1827035) (lf 1827035)) (lf 8658067569)) (node (node (lf 10551960966120767406094) (lf 756690502795198492) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 1056817) (lf 1135024762163740744) (lf 1056817) (lf 1056817)) (node (lf 66527500509225) (lf 891802893421166628) (lf 66527500509225) (lf 66527500509225)) (lf 3162443)) (node (node (lf 8486322024707295297670) (lf 6715398561528040243240) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6510223439) (lf 1004423673115541524) (lf 6510223439) (lf 6510223439)) (node (lf 140753663541480) (lf 134152364916786) (lf 140753663541480) (lf 140753663541480)) (lf 3506559))) (node (node (node (lf 1171595) (lf 136347495456820) (lf 1171595) (lf 1171595)) (node (lf 7583703085) (lf 1080958476085690412) (lf 7583703085) (lf 7583703085)) (node (lf 138003542139035) (lf 6567779555349635563528) (lf 138003542139035) (lf 138003542139035)) (lf 16846119099)) (node (node (lf 116558232961156) (lf 1116988373152940056) (lf 116558232961156) (lf 116558232961156)) (node (lf 991273) (lf 138546787188788) (lf 991273) (lf 991273)) (node (lf 843877) (lf 127553281785876) (lf 843877) (lf 843877)) (lf 3162371)) (node (node (lf 2214830105) (lf 9150359765465805717532) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 9150566958536455831630) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621449384) (lf 846770192460939306) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3424597)) (node (node (lf 7046766601) (lf 819747495990444072) (lf 7046766601) (lf 7046766601)) (node (lf 50033618231379) (lf 105014769352746) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 990895279363031100) (lf 16577880275) (lf 16577880275)) (lf 123158389325848)))) (node (node (node (node (lf 1335431) (lf 837764099630121004) (lf 1335431) (lf 1335431)) (node (lf 129205167038635) (lf 9150539916047970631720) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158293) (lf 12617244732) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 127558113624156) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1695887) (lf 1135030264486920288) (lf 1695887) (lf 1695887)) (node (lf 7852171315) (lf 9298276000423524368428) (lf 7852171315) (lf 7852171315)) (node (lf 68725987057693) (lf 103363220307976) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345000124)) (node (node (lf 14698127515) (lf 1135009369000722456) (lf 14698127515) (lf 14698127515)) (node (lf 4094124077) (lf 1135043453861691444) (lf 4094124077) (lf 4094124077)) (node (lf 7315726437) (lf 8560054952304818077732) (lf 7315726437) (lf 7315726437)) (lf 3309861)) (node (node (lf 88255274378863047984037892) (lf 1008892084880998428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 981897982089117834) (lf 9150666044325327929434) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 936846584397054000) (lf 7584211023) (lf 7584211023)) (lf 3178857))) (node (node (node (lf 11074183301) (lf 1135001675037114412) (lf 11074183301) (lf 11074183301)) (node (lf 59926672416805) (lf 7600842279266732589100) (lf 59926672416805) (lf 59926672416805)) (node (lf 12618104422856248573974) (lf 13959422032) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577880279) (lf 1044956067077619804) (lf 16577880279) (lf 16577880279))) (node (node (lf 5570207763) (lf 92363808899096) (lf 5570207763) (lf 5570207763)) (node (lf 64324987297813) (lf 8265096203806836424750) (lf 64324987297813) (lf 64324987297813)) (node (lf 1135030266232520916) (lf 90169885884436) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 2105535)) (node (node (lf 14832345243) (lf 1135023662652096536) (lf 14832345243) (lf 14832345243)) (node (lf 139100905906333) (lf 8855446063959214129210) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638257863) (lf 7674692301558441803812) (lf 15638257863) (lf 15638257863)) (lf 3350935)) (node (node (lf 100617059377319) (lf 6715389554328785485864) (lf 100617059377319) (lf 100617059377319)) (node (lf 131405666967751) (lf 891817738707189768) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722695729) (lf 16375513136) (lf 62129722695729) (lf 62129722695729)) (lf 3252619))) (node (node (node (lf 40134926082057) (lf 13086818356) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403384971431) (lf 1116987273641361452) (lf 131403384971431) (lf 131403384971431)) (node (lf 16644751572) (lf 16376389748) (lf 16644751572) (lf 16644751572)) (lf 2056315)) (node (node (lf 46732801155093) (lf 981879282806915096) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120623157) (lf 1135007169977434164) (lf 8120623157) (lf 8120623157)) (node (lf 12987084341976450695248) (lf 7305712375291212873748) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 8658034785)) (node (node (lf 1564833) (lf 7600815248872875294748) (lf 1564833) (lf 1564833)) (node (lf 680003) (lf 1080987063388209224) (lf 680003) (lf 680003)) (node (lf 108807751488355205353373736) (lf 936838889694953508) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408207)) (node (node (lf 3288670247) (lf 8855220874082240544808) (lf 3288670247) (lf 3288670247)) (node (lf 62128917192783) (lf 1004400584444756004) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663492304) (lf 9002947954557074407474) (lf 140753663492304) (lf 140753663492304)) (lf 95668450738200))) (node (node (node (lf 11476787339) (lf 1116992774085738550) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 7896134299634698403884) (lf 32439284441139) (lf 32439284441139)) (node (lf 8191345281055680184474) (lf 8560027915313891016712) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 68727329366109)) (node (node (lf 5838675991) (lf 4832264216) (lf 5838675991) (lf 5838675991)) (node (lf 11585104750433446281242) (lf 981901273039798324) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1892581) (lf 9002902902068126203924) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 6509830169) (lf 8264925057125391384604) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575395639430) (lf 8265105231896812109908) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7181262891) (lf 990885382684278826) (lf 7181262891) (lf 7181262891)) (lf 3359067)) (node (node (lf 128104447385737) (lf 8855256902879259574312) (lf 128104447385737) (lf 128104447385737)) (node (lf 102158438020455122562727954) (lf 1564720) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 114362497499206) (lf 16309182643) (lf 16309182643)) (lf 878296495806578716))))) (node (node (node (node (node (lf 90119) (lf 878297596123529256) (lf 90119) (lf 90119)) (node (lf 127554691580040) (lf 1008898681950765096) (lf 127554691580040) (lf 127554691580040)) (node (lf 133605361361107) (lf 122610311200816) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727329169461) (lf 114362765934666) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286283) (lf 116559171977288) (lf 1286283) (lf 1286283)) (node (lf 133603213631667) (lf 9150539918246993887276) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510321755) (lf 747672312182259720) (lf 6510321755) (lf 6510321755)) (lf 114852675792889672121417788)) (node (node (lf 14429642887) (lf 123151745187864) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393259) (lf 1008923970718318644) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 747687701318516772) (lf 1925351) (lf 1925351)) (lf 3375389)) (node (node (lf 303139) (lf 954848888547082268) (lf 303139) (lf 303139)) (node (lf 57729796874249) (lf 8855446078252865290324) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 846770195682263082) (lf 15772246187) (lf 15772246187)) (lf 3375457))) (node (node (node (lf 1335443) (lf 954857689941966892) (lf 1335443) (lf 1335443)) (node (lf 8633859947400709554314) (lf 9298140890235679752232) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14295916693) (lf 105015977803836) (lf 14295916693) (lf 14295916693)) (node (lf 1117027414004498644) (lf 16375513196) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 13892968591) (lf 837755296490422296) (lf 13892968591) (lf 13892968591)) (node (lf 64324987412517) (lf 954858784151732270) (lf 64324987412517) (lf 64324987412517)) (node (lf 105181121531399715726983196) (lf 115457848393736) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 1056887)) (node (node (lf 14698373275) (lf 123151745351704) (lf 14698373275) (lf 14698373275)) (node (lf 4094074909) (lf 8265069186607118663734) (lf 4094074909) (lf 4094074909)) (node (lf 16443580645) (lf 936838887815643172) (lf 16443580645) (lf 16443580645)) (lf 3391789)) (node (node (lf 125905424130181) (lf 8855392004271011168284) (lf 125905424130181) (lf 125905424130181)) (node (lf 7315529803) (lf 9298276029010826690656) (lf 7315529803) (lf 7315529803)) (node (lf 16175194319) (lf 936852081955274800) (lf 16175194319) (lf 16175194319)) (lf 3375473))) (node (node (node (lf 9597689991) (lf 107214061240366) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 9150368781461153497132) (lf 11611234469) (lf 11611234469)) (node (lf 14430036119) (lf 14765514844) (lf 14430036119) (lf 14430036119)) (lf 2039929)) (node (node (lf 14161191059) (lf 1080956277062172696) (lf 14161191059) (lf 14161191059)) (node (lf 135801968418983) (lf 9298140893534214635566) (lf 135801968418983) (lf 135801968418983)) (node (lf 1135030266232471708) (lf 91269397528596) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 2023663)) (node (node (lf 121508719730837) (lf 1080987063388209176) (lf 121508719730837) (lf 121508719730837)) (node (lf 1135011022429847708) (lf 963886874261880904) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 16577781927) (lf 111061680865316) (lf 16577781927) (lf 16577781927)) (lf 3547567)) (node (node (lf 100617059360903) (lf 7895981175048344272936) (lf 100617059360903) (lf 100617059360903)) (node (lf 8781650092566125297862) (lf 860290892853379092) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 111225344864161882050265136) (lf 1098992666072973360) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3391869))) (node (node (node (lf 9740205152083657170948) (lf 119859854393396) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1071961176664227982) (lf 9150404810258172526636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 104576584825608357357961242) (lf 6567707497755597504520) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16980599019)) (node (node (lf 83418980840616371454885892) (lf 95661001654296) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120623129) (lf 1135009369000722484) (lf 8120623129) (lf 8120623129)) (node (lf 15101305041) (lf 846758101054357524) (lf 15101305041) (lf 15101305041)) (lf 17249050873)) (node (node (lf 1826971) (lf 8855193845887406506012) (lf 1826971) (lf 1826971)) (node (lf 47834058006599) (lf 8265096221399022469198) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789388457) (lf 7453331373773036159014) (lf 132506789388457) (lf 132506789388457)) (lf 3211601)) (node (node (lf 57727649128485) (lf 927833887449972776) (lf 57727649128485) (lf 57727649128485)) (node (lf 12396716473473078771784) (lf 1099000915631702052) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7986896947) (lf 127555966140476) (lf 7986896947) (lf 7986896947)) (lf 107214597963800)))) (node (node (node (node (lf 1106053) (lf 1080956280485314600) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622626) (lf 7822347321140702724136) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8929206034056162730178) (lf 134155384815664) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676543674628493180980) (lf 120960238452816) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1417373) (lf 1008919579315667022) (lf 1417373) (lf 1417373)) (node (lf 1089973376620322978) (lf 8265123224305089069100) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 68725718605909) (lf 846751500763267080) (lf 68725718605909) (lf 68725718605909)) (lf 139105067049149)) (node (node (lf 1269787) (lf 100060390408216) (lf 1269787) (lf 1269787)) (node (lf 7010609527555859234970) (lf 1117012562409111604) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990891) (lf 747687705345048612) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 1351843) (lf 1116978477548339228) (lf 1351843) (lf 1351843)) (node (lf 1477237857751474184) (lf 8265123247394833252438) (lf 1477237857751474184) (lf 1477237857751474184)) (node (lf 8389533805) (lf 11409391658) (lf 8389533805) (lf 8389533805)) (lf 3490145))) (node (node (node (lf 2483101701) (lf 981879287706239020) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 9150666016837537234984) (lf 26941055131685) (lf 26941055131685)) (node (lf 16443482325) (lf 13289119814) (lf 16443482325) (lf 16443482325)) (node (lf 8121147479) (lf 990900776921169990) (lf 8121147479) (lf 8121147479))) (node (node (lf 1319049) (lf 1080949679992307736) (lf 1319049) (lf 1319049)) (node (lf 7852236853) (lf 1135002771930906670) (lf 7852236853) (lf 7852236853)) (node (lf 139103053766869) (lf 8560226073697495678984) (lf 139103053766869) (lf 139103053766869)) (lf 1007711)) (node (node (lf 51131384569877) (lf 981897974504865816) (lf 51131384569877) (lf 51131384569877)) (node (lf 8389107741) (lf 8855392018564662329398) (lf 8389107741) (lf 8389107741)) (node (lf 1892455) (lf 1098968476816900132) (lf 1892455) (lf 1892455)) (lf 3326257)) (node (node (lf 1026913085091496068) (lf 8855419025868775440412) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1695823) (lf 1564767) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 13288128560) (lf 16040911055) (lf 16040911055)) (lf 3482023))) (node (node (node (lf 11208351879) (lf 981891932828155950) (lf 11208351879) (lf 11208351879)) (node (lf 1433647) (lf 94562832252972) (lf 1433647) (lf 1433647)) (node (lf 9076798001593970114710) (lf 15570108511) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16712130805)) (node (node (lf 14161240211) (lf 94561490010136) (lf 14161240211) (lf 14161240211)) (node (lf 1107989974220161190) (lf 100060390408244) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 778327) (lf 9932505108) (lf 778327) (lf 778327)) (lf 1958079)) (node (node (lf 778273) (lf 1135039055815114776) (lf 778273) (lf 778273)) (node (lf 1564847) (lf 1135023662652096584) (lf 1564847) (lf 1564847)) (node (lf 66528037642313) (lf 127554355527716) (lf 66528037642313) (lf 66528037642313)) (lf 3375433)) (node (node (lf 8486322024707362447522) (lf 9150359772062875484200) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8781650092016033906830) (lf 14966489108) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507192074449) (lf 846774593728774194) (lf 132507192074449) (lf 132507192074449)) (lf 3359103))) (node (node (node (lf 1138699) (lf 131954482479156) (lf 1138699) (lf 1138699)) (node (lf 3288719401) (lf 927836086473392172) (lf 3288719401) (lf 3288719401)) (node (lf 121510733439131) (lf 6125057697579801018376) (lf 121510733439131) (lf 121510733439131)) (lf 16846315707)) (node (node (lf 85771907383428) (lf 981880382318559256) (lf 85771907383428) (lf 85771907383428)) (node (lf 3557105689) (lf 123151745351732) (lf 3557105689) (lf 3557105689)) (node (lf 17248821457) (lf 114359142055956) (lf 17248821457) (lf 17248821457)) (lf 17249018081)) (node (node (lf 1826959) (lf 774704902646890524) (lf 1826959) (lf 1826959)) (node (lf 98531217821732469624815622) (lf 9150548944137946316878) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1080992019110461608) (lf 11140956198) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3227987)) (node (node (lf 3288670217) (lf 1080956277062271016) (lf 3288670217) (lf 3288670217)) (node (lf 16175079633) (lf 11140849702) (lf 16175079633) (lf 16175079633)) (node (lf 16846332147) (lf 8560226102284798001212) (lf 16846332147) (lf 16846332147)) (lf 117658683621400)))) (node (node (node (node (lf 1597573) (lf 94568939159596) (lf 1597573) (lf 1597573)) (node (lf 96218878664843) (lf 8043735271623384268840) (lf 96218878664843) (lf 96218878664843)) (node (lf 1744981) (lf 14966734898) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 120960372670546) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1171595) (lf 1135026965952036954) (lf 1171595) (lf 1171595)) (node (lf 4094074931) (lf 9298167914032467279916) (lf 4094074931) (lf 4094074931)) (node (lf 6510321749) (lf 1044909887320358920) (lf 6510321749) (lf 6510321749)) (lf 139104664395965)) (node (node (lf 10537361555) (lf 1080963973643681816) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 1135030259721961524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990819) (lf 7305676355290286866468) (lf 1990819) (lf 1990819)) (lf 3195173)) (node (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 9298167937122211463254) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389500973) (lf 1044928579286925354) (lf 8389500973) (lf 8389500973)) (lf 3260771))) (node (node (node (lf 11074084997) (lf 1080958479508570156) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 6715398563727063498796) (lf 59926403964965) (lf 59926403964965)) (node (lf 1098999269653364884) (lf 13556768842) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130791) (lf 990906274479308880) (lf 16712130791) (lf 16712130791))) (node (node (lf 114359947870344) (lf 783718697226534936) (lf 114359947870344) (lf 114359947870344)) (node (lf 33538661720085) (lf 1080959575597318190) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709890928797) (lf 738671705970737172) (lf 123709890928797) (lf 123709890928797)) (lf 2105591)) (node (node (lf 10478164998020239958036) (lf 1008922871206674456) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 103916399599773) (lf 9150666024534118629430) (lf 103916399599773) (lf 103916399599773)) (node (lf 6912794663) (lf 7674647265562168016932) (lf 6912794663) (lf 6912794663)) (lf 3359035)) (node (node (lf 56628540203047) (lf 9150666010240467468316) (lf 56628540203047) (lf 56628540203047)) (node (lf 114912858300615) (lf 12818907144) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 14764703792) (lf 1974385) (lf 1974385)) (lf 3277173))) (node (node (node (lf 13356032135) (lf 107214597963828) (lf 13356032135) (lf 13356032135)) (node (lf 11142328842871013457934) (lf 981879282806980652) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 16711950549) (lf 1826924) (lf 16711950549) (lf 16711950549)) (lf 16712114409)) (node (node (lf 15944596496389) (lf 927836086473162776) (lf 15944596496389) (lf 15944596496389)) (node (lf 450613) (lf 1008906378532012084) (lf 450613) (lf 450613)) (node (lf 1827031) (lf 1098959680723877908) (lf 1827031) (lf 1827031)) (lf 8658067553)) (node (node (lf 1319067) (lf 6715371533333206204444) (lf 1319067) (lf 1319067)) (node (lf 1441222253529661472) (lf 1008926169741606984) (lf 1441222253529661472) (lf 1441222253529661472)) (node (lf 108807751488355205487820840) (lf 9002902910864219226148) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244363)) (node (node (lf 1384489) (lf 783718698971414568) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 122605479493652) (lf 7583965263) (lf 7583965263)) (node (lf 132507124957392) (lf 9002902918560800620594) (lf 132507124957392) (lf 132507124957392)) (lf 107213658325016))) (node (node (node (lf 1269899) (lf 136352529055796) (lf 1269899) (lf 1269899)) (node (lf 7583703081) (lf 1116987273641525292) (lf 7583703081) (lf 7583703081)) (node (lf 138003407855819) (lf 6936714436824497684488) (lf 138003407855819) (lf 138003407855819)) (lf 9298289549712696230074)) (node (node (lf 954848892909928580) (lf 1135002771930857496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 991257) (lf 1008919572671742004) (lf 991257) (lf 991257)) (node (lf 942181) (lf 9932996628) (lf 942181) (lf 942181)) (lf 3187075)) (node (node (lf 270365) (lf 9297933718055750565916) (lf 270365) (lf 270365)) (node (lf 1035945575865442498) (lf 8855446074954330406990) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 11408900138) (lf 1925227) (lf 1925227)) (lf 3359063)) (node (node (lf 92919941079177) (lf 7822239234749645635624) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020456222141603906) (lf 12819185706) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880243) (lf 1044938474891575356) (lf 16577880243) (lf 16577880243)) (lf 131954482479128)))) (node (node (node (node (lf 1597575) (lf 94568939323436) (lf 1597575) (lf 1597575)) (node (lf 102816082649227) (lf 9298113868637915480104) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327672045589) (lf 14966816828) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664461525) (lf 14764834908) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222795) (lf 756690501989793816) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834789) (lf 819750793317351470) (lf 33538661834789) (lf 33538661834789)) (node (lf 8389369941) (lf 8560136001704948105224) (lf 8389369941) (lf 8389369941)) (lf 1153060609606779068)) (node (node (lf 12550627475) (lf 113254932742168) (lf 12550627475) (lf 12550627475)) (node (lf 4094124061) (lf 981884780365283382) (lf 4094124061) (lf 4094124061)) (node (lf 7047258149) (lf 801730896981262372) (lf 7047258149) (lf 7047258149)) (lf 3326245)) (node (node (lf 88255274414891845003001860) (lf 1080949679992668188) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1053955576127045770) (lf 9298239996915272777818) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 1098976173398310960) (lf 7584210991) (lf 7584210991)) (lf 3211625))) (node (node (node (lf 1105927) (lf 1135014320024813612) (lf 1105927) (lf 1105927)) (node (lf 59927477755949) (lf 7822203208151649861676) (lf 59927477755949) (lf 59927477755949)) (node (lf 14430134471) (lf 14966980688) (lf 14430134471) (lf 14430134471)) (node (lf 16577880247) (lf 1098999263142969436) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570453523) (lf 927833887449874456) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 8855392014166615818286) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329564) (lf 7305649324896429572116) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2056439)) (node (node (lf 12684894365) (lf 981902372551442456) (lf 12684894365) (lf 12684894365)) (node (lf 103916332482716) (lf 9298239979323086733370) (lf 103916332482716) (lf 103916332482716)) (node (lf 15638257831) (lf 8560136017098110894116) (lf 15638257831) (lf 15638257831)) (lf 3408193)) (node (node (lf 96218610196615) (lf 6862963506918730334248) (lf 96218610196615) (lf 96218610196615)) (node (lf 131405666967695) (lf 1004392886789505044) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722499121) (lf 108858899480624) (lf 62129722499121) (lf 62129722499121)) (lf 3277175))) (node (node (node (lf 9740061028098481635332) (lf 113262784528436) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 131403384938639) (lf 1135001672419278892) (lf 131403384938639) (lf 131403384938639)) (node (lf 16644833494) (lf 122610311331932) (lf 16644833494) (lf 16644833494)) (lf 8389615707)) (node (node (lf 46732801187861) (lf 1008900880973791256) (lf 46732801187861) (lf 46732801187861)) (node (lf 450601) (lf 102259413696564) (lf 450601) (lf 450601)) (node (lf 12986944728738600452128) (lf 7674647256766074994708) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 1056889)) (node (node (lf 1826977) (lf 7822176177757792567324) (lf 1826977) (lf 1826977)) (node (lf 1630403) (lf 1135030259721961544) (lf 1630403) (lf 1630403)) (node (lf 136905372803303) (lf 9002947946860493013028) (lf 136905372803303) (lf 136905372803303)) (lf 3440975)) (node (node (lf 2751782921) (lf 9150368779262130241576) (lf 2751782921) (lf 2751782921)) (node (lf 6510223433) (lf 1004406082002976804) (lf 6510223433) (lf 6510223433)) (node (lf 1990771) (lf 108864268189756) (lf 1990771) (lf 1990771)) (lf 107214061027352))) (node (node (node (lf 13624270987) (lf 927843788759089210) (lf 13624270987) (lf 13624270987)) (node (lf 92484965266054652776169490) (lf 8265069181109560524844) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 9224371956933029675162) (lf 738665112927502344) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 68727329366077)) (node (node (lf 5838921751) (lf 113254932578328) (lf 5838921751) (lf 5838921751)) (node (lf 11585104750433446215706) (lf 1008922871206674484) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1925349) (lf 8560226080294565445652) (lf 1925349) (lf 1925349)) (lf 3260681)) (node (node (lf 794657) (lf 8855220867485170778140) (lf 794657) (lf 794657)) (node (lf 8486466157489704943750) (lf 8855401042256591503444) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1044928579018031146) (lf 16040943819) (lf 16040943819)) (lf 3391835)) (node (node (lf 92919873962120) (lf 9150404808059149271080) (lf 92919873962120) (lf 92919873962120)) (node (lf 102158438020456222074355730) (lf 778288) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 115462009143366) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 89620667072540))))) (node (node (node (node (node (lf 155655) (lf 92369915904040) (lf 155655) (lf 155655)) (node (lf 127554691563656) (lf 1080956277062434856) (lf 127554691563656) (lf 127554691563656)) (node (lf 120410819158163) (lf 12818677808) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187077582389300) (lf 127556905664586) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1417355) (lf 123156241842248) (lf 1417355) (lf 1417355)) (node (lf 133602945163411) (lf 9298113870836938735660) (lf 133602945163411) (lf 133602945163411)) (node (lf 68725987057755) (lf 765686706665242632) (lf 68725987057755) (lf 68725987057755)) (lf 114852675792886373586534460)) (node (node (lf 14429905047) (lf 131948911951896) (lf 14429905047) (lf 14429905047)) (node (lf 102816351084699) (lf 1080981565829988404) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 6936723459416915230756) (lf 1990887) (lf 1990887)) (lf 3391773)) (node (node (lf 319523) (lf 981870486713958428) (lf 319523) (lf 319523)) (node (lf 1477237857751474246) (lf 9298167936022699835476) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 1126030764498567338) (lf 108863060230186) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3408225))) (node (node (node (lf 1597587) (lf 954870334929666092) (lf 1597587) (lf 1597587)) (node (lf 8633913990596238000266) (lf 8855446054063609479208) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134705007206611) (lf 122608163848252) (lf 134705007206611) (lf 134705007206611)) (node (lf 1135041812513980628) (lf 7674755370644922777670) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1171593) (lf 85766739034136) (lf 1171593) (lf 1171593)) (node (lf 64324987412501) (lf 1008901980485484590) (lf 64324987412501) (lf 64324987412501)) (node (lf 123709890978005) (lf 127552476479496) (lf 123709890978005) (lf 123709890978005)) (lf 1056879)) (node (node (lf 8043618171440365453450) (lf 131948912115736) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8389107765) (lf 8855364996966898057270) (lf 8389107765) (lf 8389107765)) (node (lf 15638241445) (lf 990882084149395492) (lf 15638241445) (lf 15638241445)) (lf 3359023)) (node (node (lf 774711505958748292) (lf 9298113862040845713436) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 7315628107) (lf 9298276037806919712880) (lf 7315628107) (lf 7315628107)) (node (lf 16175194287) (lf 1044938474622779440) (lf 16175194287) (lf 16175194287)) (lf 3408241))) (node (node (node (lf 10134560903) (lf 927848737299611694) (lf 10134560903) (lf 10134560903)) (node (lf 12684992683) (lf 9297942734051098345516) (lf 12684992683) (lf 12684992683)) (node (lf 16577650839) (lf 14764728412) (lf 16577650839) (lf 16577650839)) (lf 8121147509)) (node (node (lf 12013723795) (lf 1116985074618007576) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418967) (lf 8855446057362144362542) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 765693307761541140) (lf 1826911) (lf 1826911)) (lf 2023647)) (node (node (lf 14832607389) (lf 1117015860944044056) (lf 14832607389) (lf 14832607389)) (node (lf 138551150084252) (lf 1008922871206674504) (lf 138551150084252) (lf 138551150084252)) (node (lf 15503777959) (lf 114360215797796) (lf 15503777959) (lf 15503777959)) (lf 3162439)) (node (node (lf 127005875364007) (lf 8043555127638289121320) (lf 127005875364007) (lf 127005875364007)) (node (lf 8191291231262545068174) (lf 1004406080929234964) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 111225898279995991998988336) (lf 120953527566384) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3416479))) (node (node (node (lf 11342520455) (lf 123156241842228) (lf 11342520455) (lf 11342520455)) (node (lf 8781505959233624260750) (lf 7822257251347178405932) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357895706) (lf 81372987424776) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16980599003)) (node (node (lf 83418980840616371656237060) (lf 95662343831576) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 434217) (lf 113254932742196) (lf 434217) (lf 434217)) (node (lf 17248821469) (lf 9002857866071852417044) (lf 17248821469) (lf 17248821469)) (lf 17249050865)) (node (node (lf 1237135) (lf 9297915703657241051164) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 8043744299713359953998) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136904835899561) (lf 114360350015526) (lf 136904835899561) (lf 136904835899561)) (lf 3244369)) (node (node (lf 2751766537) (lf 954855485616848936) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353743) (lf 1004400584578973734) (lf 132506252353743) (lf 132506252353743)) (node (lf 8255332403) (lf 12617351228) (lf 8255332403) (lf 8255332403)) (lf 13086818328)))) (node (node (node (node (lf 1138821) (lf 1080971124227833896) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8855364989270316662824) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8929188018558074372242) (lf 1004406082942500914) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187076642734132) (lf 127557308317776) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 94568470102148) (lf 1008922875703066708) (lf 94568470102148) (lf 94568470102148)) (node (lf 1089971177395601554) (lf 9150566939844758159404) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8389369947) (lf 9127198728) (lf 8389369947) (lf 8389369947)) (lf 141304224719069)) (node (node (lf 3959660571) (lf 954863182198259736) (lf 3959660571) (lf 3959660571)) (node (lf 9224227824150620029098) (lf 1135026961187029044) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1925315) (lf 765702099828031524) (lf 1925315) (lf 1925315)) (lf 3490079)) (node (node (lf 1368227) (lf 1134992876326256668) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8855419057754612645974) (lf 1663051) (lf 1663051)) (node (lf 68727060930605) (lf 891806191956049962) (lf 68727060930605) (lf 68727060930605)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 981891932693938220) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350187) (lf 9298239969427482083368) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832803989) (lf 13288333382) (lf 14832803989) (lf 14832803989)) (node (lf 7986667575) (lf 8117504252211544850506) (lf 7986667575) (lf 7986667575))) (node (node (lf 1712265) (lf 1116978477548142616) (lf 1712265) (lf 1712265)) (node (lf 3557072917) (lf 6863008546213539004462) (lf 3557072917) (lf 3557072917)) (node (lf 121510733455517) (lf 936823496532164616) (lf 121510733455517) (lf 121510733455517)) (lf 974959)) (node (node (lf 85837127663781805736280084) (lf 1008919572671741976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723570810925) (lf 9150539923744552026166) (lf 68723570810925) (lf 68723570810925)) (node (lf 7047274567) (lf 6936777502612443775012) (lf 7047274567) (lf 7047274567)) (lf 3162419)) (node (node (lf 1026915284114751620) (lf 9298140883638609985564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100949364644900102929465414) (lf 115461539487826) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 13556596784) (lf 16040911023) (lf 16040911023)) (lf 3506545))) (node (node (node (lf 13355835527) (lf 1008913530592428078) (lf 13355835527) (lf 13355835527)) (node (lf 26941189349415) (lf 927836086473228332) (lf 26941189349415) (lf 26941189349415)) (node (lf 15101255893) (lf 15571083368) (lf 15101255893) (lf 15101255893)) (lf 16712130793)) (node (node (lf 14161436819) (lf 819749693805658136) (lf 14161436819) (lf 14161436819)) (node (lf 1107989974220161174) (lf 954863182198259764) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 778319) (lf 936830091722620948) (lf 778319) (lf 778319)) (lf 1827007)) (node (node (lf 221199) (lf 1135043453861691416) (lf 221199) (lf 221199)) (node (lf 499761) (lf 981902372551442504) (lf 499761) (lf 499761)) (node (lf 66528037642281) (lf 11006738468) (lf 66528037642281) (lf 66528037642281)) (lf 3424585)) (node (node (lf 8486285992611741450374) (lf 9297933724652820332584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1712209) (lf 1004413777510744084) (lf 1712209) (lf 1712209)) (node (lf 141303419314385) (lf 9002857882564526833714) (lf 141303419314385) (lf 141303419314385)) (lf 3383707))) (node (node (node (lf 2885902347) (lf 136347495333923) (lf 2885902347) (lf 2885902347)) (node (lf 7583703087) (lf 954857684640268332) (lf 7583703087) (lf 7583703087)) (node (lf 138003542139083) (lf 6272631650169745866760) (lf 138003542139083) (lf 138003542139083)) (lf 16846250203)) (node (node (lf 954848892909928580) (lf 1008901980485435416) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120606745) (lf 131948912115764) (lf 8120606745) (lf 8120606745)) (node (lf 15101206689) (lf 115458653700116) (lf 15101206689) (lf 15101206689)) (lf 17248952545)) (node (node (lf 8191210140627507527822) (lf 7822194192156302082076) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 9298122896727891165262) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1117020816129425576) (lf 134151559610406) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3293523)) (node (node (lf 7046832169) (lf 1116985074618105896) (lf 7046832169) (lf 7046832169)) (node (lf 131956429430990) (lf 14966636582) (lf 131956429430990) (lf 131956429430990)) (node (lf 16443662547) (lf 936852083834486844) (lf 16443662547) (lf 16443662547)) (lf 117660831105048)))) (node (node (node (node (lf 1138823) (lf 107213926858796) (lf 1138823) (lf 1138823)) (node (lf 129204361732267) (lf 8265096200508301541416) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045651) (lf 1099000916571226162) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028069) (lf 127557442535506) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1171591) (lf 1080987063388209187) (lf 1171591) (lf 1171591)) (node (lf 3557187621) (lf 9150666019036560490540) (lf 3557187621) (lf 3557187621)) (node (lf 8389402717) (lf 74774038839304) (lf 8389402717) (lf 8389402717)) (lf 1153060609606975708)) (node (node (lf 10537361547) (lf 1116992771199516696) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 1117024657037197364) (lf 1548349) (lf 1548349)) (node (lf 8929278100447367282850) (lf 7674611236765148987428) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227941)) (node (node (lf 88253503491431971867082756) (lf 954848888547246108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 120410416439435) (lf 8855446081551400173658) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630630956) (lf 846774590507466800) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3309923))) (node (node (node (lf 1220741) (lf 1116987276527599660) (lf 1220741) (lf 1220741)) (node (lf 59927477723179) (lf 6862972516317008347180) (lf 59927477723179) (lf 59927477723179)) (node (lf 1761367) (lf 14966931530) (lf 1761367) (lf 1761367)) (node (lf 16712130775) (lf 9003002014245277368400) (lf 16712130775) (lf 16712130775))) (node (node (lf 1204243) (lf 92362466721816) (lf 1204243) (lf 1204243)) (node (lf 64325524299813) (lf 8265069182209072152622) (lf 64325524299813) (lf 64325524299813)) (node (lf 139103322218653) (lf 6567779561946705330196) (lf 139103322218653) (lf 139103322218653)) (lf 2105583)) (node (node (lf 10537361557) (lf 1080980466318344216) (lf 10537361557) (lf 10537361557)) (node (lf 139100906021037) (lf 1080966172667084858) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040927463) (lf 9002812838871671652388) (lf 16040927463) (lf 16040927463)) (lf 3506491)) (node (node (lf 88859811120685952419553314) (lf 6420241649148895789096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 131405666967755) (lf 9127583752) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856946225) (lf 15570108464) (lf 62129856946225) (lf 62129856946225)) (lf 3309941))) (node (node (node (lf 7305658333200028598407) (lf 102265520603188) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11142328842871013425166) (lf 1008900880973856812) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 15034138836) (lf 16376127604) (lf 15034138836) (lf 15034138836)) (lf 17249018089)) (node (node (lf 29139004497941) (lf 954857684640038936) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421737) (lf 1080963973643681844) (lf 3691421737) (lf 3691421737)) (node (lf 1827023) (lf 6936777493816350752788) (lf 1827023) (lf 1827023)) (lf 1056893)) (node (node (lf 1319063) (lf 6862945485923151052828) (lf 1319063) (lf 1319063)) (node (lf 581699) (lf 1080983764853276744) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 7674755351953225105444) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391821)) (node (node (lf 26940786663461) (lf 7822203205952626606120) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412361) (lf 1099000914557960212) (lf 53331750412361) (lf 53331750412361)) (node (lf 140753663541456) (lf 7748569357542543196210) (lf 140753663541456) (lf 140753663541456)) (lf 94568939094040))) (node (node (node (lf 1400971) (lf 138546787147828) (lf 1400971) (lf 1400971)) (node (lf 11216124826914795126824) (lf 1135001672419442732) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 138003407855771) (lf 90169080578056) (lf 138003407855771) (lf 138003407855771)) (lf 2072701)) (node (node (lf 116558702747780) (lf 100059182432280) (lf 116558702747780) (lf 116558702747780)) (node (lf 33539064487979) (lf 1080977167783411764) (lf 33539064487979) (lf 33539064487979)) (node (lf 942183) (lf 134150351650836) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 6509830173) (lf 783712100559470620) (lf 6509830173) (lf 6509830173)) (node (lf 963883583311200390) (lf 9150593980134220103758) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742795) (lf 891806189405732906) (lf 7315742795) (lf 7315742795)) (lf 3408215)) (node (node (lf 128104447402149) (lf 7896026211044618059816) (lf 128104447402149) (lf 128104447402149)) (node (lf 102157552558725185994768402) (lf 11409285162) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846315731) (lf 1098981670956924988) (lf 16846315731) (lf 16846315731)) (lf 136350381572120)))) (node (node (node (node (lf 1204363) (lf 107213927022636) (lf 1204363) (lf 1204363)) (node (lf 129205167055019) (lf 9298122875837170237480) (lf 129205167055019) (lf 129205167055019)) (node (lf 1531287651155091538) (lf 936853738470637628) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 9298276040563618513108) (lf 134155183489116) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892706443) (lf 774704900767711256) (lf 13892706443) (lf 13892706443)) (node (lf 33538661834773) (lf 837765192095268910) (lf 33538661834773) (lf 33538661834773)) (node (lf 6241820701) (lf 108860778528776) (lf 6241820701) (lf 6241820701)) (lf 1139548161054572732)) (node (node (lf 14698111123) (lf 116553870278680) (lf 14698111123) (lf 14698111123)) (node (lf 8389107771) (lf 1080963973643829302) (lf 8389107771) (lf 8389107771)) (node (lf 7852630117) (lf 846766893926055972) (lf 7852630117) (lf 7852630117)) (lf 3162407)) (node (node (lf 88255274414894044026257412) (lf 1134992876326420508) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1053962173196812426) (lf 9298276025712291807322) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449731119) (lf 12616958000) (lf 7449731119) (lf 7449731119)) (lf 3309929))) (node (node (node (lf 2617319431) (lf 95668450787374) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 7895990184446622285868) (lf 59927477723173) (lf 59927477723173)) (node (lf 16577650899) (lf 14094426194) (lf 16577650899) (lf 16577650899)) (lf 16577781975)) (node (node (lf 10134659219) (lf 954855485616750616) (lf 10134659219) (lf 10134659219)) (node (lf 3691405351) (lf 8265105211006091182126) (lf 3691405351) (lf 3691405351)) (node (lf 9298167940976811344028) (lf 7674584206371291693076) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 2056431)) (node (node (lf 14832378013) (lf 1008923970718318616) (lf 14832378013) (lf 14832378013)) (node (lf 138551150198956) (lf 963883575726948424) (lf 138551150198956) (lf 138551150198956)) (node (lf 16040911047) (lf 846766897147379748) (lf 16040911047) (lf 16040911047)) (lf 3473729)) (node (node (lf 127005338443943) (lf 774711499716657192) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 1004393986301149204) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129454063665) (lf 936859778536783920) (lf 62129454063665) (lf 62129454063665)) (lf 3449251))) (node (node (node (lf 9740205152082650513412) (lf 116559171977268) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 855780147877691534) (lf 819749695013699628) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16644833492) (lf 1099000919389798492) (lf 16644833492) (lf 16644833492)) (lf 8389615675)) (node (node (lf 83417800140907063963435012) (lf 1080958476085461016) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 450585) (lf 954865381221548084) (lf 450585) (lf 450585)) (node (lf 12987084341976450695200) (lf 9002812830075578630164) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 8657969249)) (node (node (lf 1269911) (lf 7895963154052764991516) (lf 1269911) (lf 1269911)) (node (lf 1663171) (lf 1117024657037197384) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 1044925280752042020) (lf 132506789404841) (lf 132506789404841)) (lf 3457359)) (node (node (lf 7046766631) (lf 819747494782468136) (lf 7046766631) (lf 7046766631)) (node (lf 7583965257) (lf 12819136548) (lf 7583965257) (lf 7583965257)) (node (lf 7986913395) (lf 111063291478076) (lf 7986913395) (lf 7986913395)) (lf 10939170840))) (node (node (node (lf 11476885643) (lf 981886984287633466) (lf 11476885643) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 8855364991469339918380) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9224371956933029609626) (lf 9002749773083725561864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 68727329235005)) (node (node (lf 12282159251) (lf 116553870114840) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 1080980466318344244) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990885) (lf 936830093601931284) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 1319069) (lf 9150368772665060474908) (lf 1319069) (lf 1319069)) (node (lf 57729796874311) (lf 8265123246295321624660) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040943787) (lf 93465736511530) (lf 16040943787) (lf 16040943787)) (lf 3490139)) (node (node (lf 127554691580068) (lf 7600896320263237877800) (lf 127554691580068) (lf 127554691580068)) (node (lf 120410953392339) (lf 1826864) (lf 120410953392339) (lf 120410953392339)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157)) (lf 107212853116956))))))
set_option maxRecDepth 524288 in
private def p27985 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e3e986b08f2b1f3435846318f7a18c227cc79509f11e4e3c984f88e231e6427c470f8f2e13e20a9c70f02a51bce388815280171bcc0054439899a10e221dc4cd08750ebe26783ae8767133c1d943fb86b60fea26fc4c909bd136e26484da89bb132426e4ef782fa3bda780c1f51e013c5e1a48f168353134c0d44f038d7e3c0a77dc3491df53b560c68ed49daf063476b4edd8af63b720e4c0a103913ade1af8eb69d730d7c75c4ec18bf63b02751c35f1d4503de0c680f69d570d7c7554ea189a63a8273bc34d1ced39762588e5c84c30d3413041ad831a06b20d3c18d034d0f3626b83cc84430644110422583220892111c191044511e6269847887430d7c1d0439b86be0e6a1ccc35f07310f1e26b83c6878b135c1e243cb89ae0f2a166c34b05990b461a582d085a70d2c169440d86c2103218ac34906290c3e1a4830e861b0d2418641d1831e07420e6c18f0399074e0c781d2844f0644113428b83260a2a147c193051d104e1b084128397063c0e5437b86ba0dea226c4d508990b2e1a582ca859f0d2c167429383260a4a146c19305190a460c9829084530644114437d86ba0df21bcc35d06f10dd61ae837486ef0d741bb439d86be0e721cfc35f073d10461b084108903134c240447d89a611f223dc4d308f511fe269847e9cab0d7c72a44f189a213c2791c35d1e453bfe1b08efe9dd306447744e9583263a52742c34b1d093cce05a804d039d3cc606280f49e5f026412f4f2d8862188a795c5070c413ca61058ae29e4f01340b74d6f8b4e174a662ccc51add3c9621780f08f6f1c0c3db425d8da209740b74f2380aa151c1be4f21814202740144ef789921b8c26f4e4f8242393a6b4cd6911760b7c4f94d6985e23bda207c361081d33166b4841b19893c7e1a680991ced3c060c680351e0213ec0d54e158836385278ec41b1c2d3c6e0918f19812a05ba385c7450e153c2e0be8f0a88cb044c33083f308c93c5e334830e9e2b087c18744e38992138a789c53d0add3c462d185a10a2d3c3e17982f505c222e24fec6b50d7a1a5a207c5fb081d245e4fe89169e1b1b9c34c440f819e103a785c4c90dc6137c74f835486230d2418849fd85e20b7c4fe4917922e0b744634f099dfa3c02783c4d509a21162782c2930052087409083129e071adc34e4f018092074277fc4d309aa103277ec5450a821b4213fc18b04fd3bee33483109d331b9c74c4ef986c2103a77bc2dd12193bd63cf86ff8f061bfa779c03300d53bc6168810300d53bbe1ae853b06f13bb60c7853d03990c4e1a483129dd70d2433483129dd31614041822684cb0d3413241af831a14a40d74ee784c23b962d785ab0a2d3b8e72c8ee305be0bd456c4ee39cb2242417088f69dc300ec0764edf869217b42f8830e9dbb062403882109db706341248ed49db314a431047038f061c0a76bc039034d3b5601c81ae84cf1414283867483931b0c35f81c904cd0f2626883e901360f22769c6d30cba163424786850b8e1f143e387a69da30cac1aa4e8b8a3e00b47454ecf8e461c4a766c5271a9d3b2e75886e50da13b260c18eae9d8f01c4107472f8f821cba762c18d007606b2761cec30a4614847124ec39a9e147c6a84ec1819e104a75fc52703553af60148e5f050e0b3a75dc03903553ae603c839a9d6f046c08b839a9d6b13547308029022a05ba393c7cf0e4d3ace3c387078f8e1c1a3a9c7530eb13ac633286630a2d3abe04c80b49d5b15f42d941ab831a06aa0e7c18f039d3aae03c839c9d5316041ce8399004219ac28b4ea78cce12c434e4ea58222119a735c4d7014a39aa751c079073d3a86335840508f93a7e3a0878d8f1e1e3274ec0371cda00a274dc3490ce23a662d086d09d2f134c1a486730da13a562fd80cf051d3a4e2f585170c6a1892748c51d03393a3e0cd86fb80be1c543e186fa9d1b169c2eb4e8b830a0adc11f819e9d1319a436847a18f761e82743c67d0c193a163218107059d3a0e29182bb033d1c360bb815309be1c343e787849d03039473fc7190e031e8c3804e7d8c9619443684e7b8b4a175a73cc15902ae099436282d09cef169c13241a98cce11f207bc527035103c607b801101e139d62b58e738c9e39c632b86d09cdf0d7c73745db9cda03b22eac5d50d6e176a737c58501060e72736c0c1017e05ba735c5b10791098e1a682628d43135c2d883cc8d3f1a7c35986a09caf064c72b4e699b6a0e9c6d74e6789ae0f223cec3a71c351d4e3e787a48e8f1f043a946f58dea1d1a391c7c10e451d261d38db48def1bdc3ce47318dee1d22390c7210f861cc212fc34d04bd1c7e3e0871e9ccb06340d74e63818a109407a4e61820204140144e5f820603fc0144e5d8cce046c23e462980ce01a401446238c5213fc3114e5b85d60b5417389fc9cb30bac16a82e9122d395e06185f1051d395608b811b073d372e6e582ad052a376a6e5cdcb053637c2729c18f003a14240e9419b830a066a726c18f0a0e0a140e94e479c9a391a728ce51052a0aa469a4e519b960a5c69d4e479c8e350414b8dce9c9f1aec3598219062539361568295055234da725c2ad055234b2724c6bb0d6604641884e4785360ac46974e459c8a16f42dc8da69c8b36a42df8df48ff30ba417587f89c870f7c1f083d516813906026805102dd38fe01b80f49a1f08dc11e823f1a1d) (q (ReplayFast.packedGroup 6 0x3c1418b887510e23a7c7bfc27304de3e7452d4f5585a23b8a763c6691efd0be67638f5516261ba417c8f5f1eda2c5a17ccec71eaa2c4c374818305f22c5c1f684f10952175c58685a10b4a3aac7d042f985f2296c2c88e111eaa2c4c17c8a5b0b22263418b83e915f2166c1398f818dc23e027aacf7b131a0be452d8f051f2e2c5c7aa8fab84d22aac7d4c0991f1e39da7cbc2f914b609cc7cb4fa784be09942d582269eff0ec41c78391161a12a47bf4fa5821e3e8e09887070f0e13727cbcf5513190be676382f90dce3e5c589818307da13c42eb84a90b4216947b68b0d07323e8657c8f9f872238127cbcec705f21b9c7b68f9688cf19841c884669f2f3b1c19b8ae3131a1264371898d021e05d418b8f4509c10be658b8af107be2c5c782887510e20be47cf8db085f30c5c4c682f916262bc458b8f0510ea21c41f48af91f2e127c580844f16120d947cf859b0dc23d647c08741074e1d841d74f97931a3b1c58b83371e0a21d44388f971f3f09bc7cecaab1f3702647718f9b037601a40d081fc9f373b8c0dd825f04ca08543628f999cbe0b427cbcae3021e05d418b8f591f2b1d047c8c70902610be658b8f87162e3b1c19b8ae3131a126417c4f8d81260eca17cc6e1021e05d4782831709c23a7c3c2826f0e6a2aac04c8ee30376097c13282090d8a0be413c82cc9d8f3b1c1a34f8b8ce612027c3c3e315e13b1e7638b131ef63b1c7c38b1706823bc45558f911e0a21d44388af11f1a2be42d2809b1f16055c7718f950d6a175a7cac2d1059e07041418f938116021c0144f8b9f161ad405a80870baa18a477181f905060b327c8c3cf07d62bc457c8f8d931a2c6c589849b02ee1b5427087850eb2167c04983b107660e3c1c88365161a2c243398125090211fc1ff84c49f0f263458d8ec71626126c36a81771e0a0c5c1f0858d09c21e1c3d186850cbe2b8c7c38aab042602647c7825e9d8f0d1c7638f0510ea21c47c683409f1f06ec7714f8d8dde060c1f68f8a9edf19b47b74f8b8bae175435f85a10b46159428b808b010e091c7b7862900523e2604b80b49edf047414483149d8f3dbc58d898d062e2c5c369858d1d8e1adc1a383411f0e3e145554f878b3a09bc7c04f8581323e0e10982629d8f2c5c1a38b1b1ede26347c183410b1a060c2788f8515f2026c1238dc304de3b1a7c2c1830692163436984d11e0a0c5c43a88710b361cec7c08b0d04de04942538aab1d920264034816f08b6021c7304f83963626347b783410b1a1b4c782831707d22be42cd873b161a19cc0928f8104de2aac04c821304be0c5427281bb1d2a11f27c0cf591e6e171a39dc58d0da6128c088865d07221a1439d84669eff049423f47cb8d0a1c2e38587ca9edf3d7c7b78b169efb370c74685d7046a16841118d789ef70f745784f7984e2023452d4f778092073a7bac6d5092e1654748ce9109c13dce29e81ce9ee3060425b84f09edf1bbc7b6c3cf15e20f4473d8af89ed7046c23f4f698836382a7b3c54706f5124e08884931ecb19742334f639dd22be455580a504c53d863d887431e923d4239dc73b0f913d7e1ef8af09e373c6c2e346a7824a19cc23f45cb81b204ba2e2c5cb0d4e17127aec49709b53d6e0bb84e09eb305d47a84f579e8e1d043c684e29eab0c5c7a9c17709323a7a7a8c6e106a91c962f58516848305f437183550e7a1c941204f4f82fa1b8c1aa87410f1a0f742714f4d89aa0ffc72e4f4b8132098a7a4c17912113d1e37183549e8b3acc0984ee781323b9a74fc6e306aa3a7c27046a38d4613827a1c5250add3d063d585c89e7f00c479ec079011d3cee75984e09e73166c1b283b29e6f1d0c3d84f35806a1e5a78dcf0909c53c561b2838a9e1f0f3c1f683e9162e2be42a8859b0b913c263c687ae9e0b27bc17889089de302641098ee78b4e098a763caab1d7b16c41314ea984ea0fb458b4ea58b3e095a74cc2491dad3a463428e838f461e1a3cbc52703590116022804702dd054e0a987969cf316941e549178b4a17623e9c035034d1f4606785fb05211f3e341851f0d091f360c98f0484bb0d3412e47c786963af2386c4c90e191f161a58ef08f870d3477347c1831e3c223dfc4d31e35119626584648f7b0d3478a47bb8cca3a623dacf0f122d1eb62bd8ec68f1f132c752478382b639e23bfc02f1d051d160c28e9084fb0d7c754418b831609f20cbc185032d08360c4820c84230624108420f8312083a1c9c3590725138626484e086cf0d5c1b3436d86ae0db20dbc187036d06e60c381b8833b06140ce4199830a06620cfc185033d0a060c5828087f30d6c1fc436986ae0da21b5c35706d50dbe1ab836e87eb0d6c1fa43fd86b60ff21fbc35b07ed118e265846288cf132c23343b1899e0ec2379c7450de51d0e3a287428e571d1439541538f1e054a384c78f0e111d863c787608e771e3c3bf472d8e761cb238ec73b0e391cce39d87328edf1e0c3b747ab8f5a1eaa3afc7ad0ebd1d463d687508ee71efc3b947798f7e1de23a7c7bf0e9d1e8e3e387c48efb1f1c3be47578f8e1d5a392c7c70e491e563e787948ef71f3c3bd47758f9e1dd23acc7cf0eb11cd63e787348c631e8c31847998f461ed239cc7a30e711e063dd87808ecf1eec3b347558f761d523b2c7c30ec91e4e3e0879280171f0400547698f821da2358c7d10d61) (ReplayFast.packedGroup 6 0x296c134827304aa2aaa2efc17d1d3d095e06180f284831a6c1208a5b04d209c41398aab13de09567d48b16848309042ef869b131a095443a8871010e1c9458b82570dce2aac2ea85d704da1afc2d085a30b4a27bc7868af9073a159428b85f11bc2381418e839115c62c3409283108e4b177c4c682550e4a2c4c0c186e909e212cc58080f11212036467647258d3609bc555827513de1b844c68175093213847598fc28d3709546d8465b89fa143431245df931a2c6c19685de8c6302d410380970abe074c28b863d0f8d177e12a82411bc10d567ca835487631ba47b842578dce3a3212ac25704aa0ec452d82691556026473b82711f1e27ba1d8c08d04ae0fb4589824102fa1b8c1f58af910ea21c44c6849909c21e1439a877b07622aac1a685a701323bc473b826315c6082410b810f063a119c17e8b0d0cb6197c2698b1b0dce3c343688efd1ade149439243b184ae0fb458986e302fa263424c84e10f0e1c1c3c2875907d62be4578887510e2167c0498f7507662c341b284d3161202a404580b1010e18c47308ae306923f1212ac25707da2c4c0be825707da2c4c120887510e20ec452d85df131a1a6c195831b16362b8c08c8efb1dd6095410e80991cee1cac4f7808915b21ec60e2828300511cae12b83b11f5209561208a5b04ae0fb458985df131a1a6c1958b1b06362b8c08c8eeb04121b9c37183eb15f22aac2cf809304aa1ca4753878d09c11a6e12b8af107da3d3c58945df89320ca474f43b19f7e095c1f68b1304821b8c1f58af90932138474f8785065a0c74393875916362b8c7788aab01263dd47828b0d041204947754257962e095c7dd8ea913de09bc55582731f36296a12bcf49162e1b847dd83e915f2166c0c184d1048221d4438825715560d3404c83b114b616447d085c716361ec437487431ea20ca418d898d15c63eac08c866902de0c440a4808501123ec434d43b19f7e095c5558b170dc23eec1f48af915e209041d889ef0aa23c3c3d887431ea2177c18e8b1b15c63e1410985af1dd615c40928121161a0e6c1c88dc08763095c7cd8aaa84af3eec1f48af904ae024c58b86e10b36090452d85911f42171c58d87af0f4a1d843938f2884af3eec1f48af9162e1b8457883b104ae3efa08bc115022e18a21d8c0930b361d0439f87610f5602bc1d983b10b8e17241c183a709ca324a12bcfbb07d22be40498b170dc2166c7ac85df063a2c6c5718ec70ec61d6439587a504ad3f16092816e9f773eec58b826f155609cc52d82751f3627ba7e1c099048221d4438863115c63e1410986bf04be0c4c0de811d1f253e6e43a88711f353f060448eb49f772c4c0be8b1716263eec4c6817f0dbe090443a88711f82296c2c88fa116363f0c2e385c50b32166c2ce8af91556135c04d834d04c6099457885511e9e27bc18d81bd15c60464334821d02de0c44063808900513f0e0bf824110ea21c43d787b10f1a1d0c2708f47090a0c6c5868085011202a457184d302363974333834902de0c4472f8e949f832c5c5898fbb1f7f02344c64fbd822a045c014425784ae17227ddc6df0932138474f878b063a0cb419487ab15c62c6c52d86690dbe090443a88711f7a2aac19a8f85042616642e4854b0d32092c294808b1f7606b27dec6df048221d4438859d0b92152c578855113de3eee0578207040a0914775811d1f263ee60e08ee284af152c12b81b103be27bc05782049f6f0b0c1474fb58efa1d6a7d9c1191dd53a9e1208497090a3a9c58d4fb19cbe395a7d7c11501d205227d6c6b50d7a1a727c3cf871add3ca62cf8f051d8e3ca27cbc6e91f2d3eae58b8a5b048212dc58d85911f430cac6d44f9d818a10940794ad985ba2b62753cea716193e5e334869c9efb082c6b94f758722167c1d84f618cda0c442fac5f50da13c162cf825490e700ec732486f8dee1c523e7c58304511d5e1098f8302c23baa318c10f063a04c22efc32d0dae0d5227cc78907571d3c1c5438f89361b54270433584261acc35b831302c23e0a17cc6bf0625090617c8f6102fe09041e78147071e3dec120c2f902fe3d8419a84f904820e3e58986ef09e1090619a82f902fe3d8478283170bbe296c1c78b1b06721b9c57183ab155609a41058f7d04810eae2d380990bb23e5c05a438f8bbe296c0be86e309f20be418b86771eea125c2ca833f0cb619742708119161a1e1c23f8757071e0eaa2efc08d05f113e60a382f8866b3d8478282f9062e0fb45898af1066a2c6c19d84f91e9d14ce0be86e309c50cd67b083ed162605f47828317092e3a7c19a84f99f56296a19ac3171ec20fb458986e302fa125c27087870f460be419a8ae30cbe1a0c3e786850b163d841f68b130dc61e143ac84c907d62be45788f0510ea21c4439886f12123e6c16f8aab0126167c3ca83b30bbe14cc1b2863109f11d463a8878a9f2f07e473b4f878d6a3b8c7bfc1bb05a2059c73b4f61962e3d7c58b8f0510ea21c47bf8f609ec71de421d4f6185f23d8c58b83170dc23e1c19d86e914b63dc42c883e915f2166c7b04f87962e1b8418b8b1b0b1a3e1c7b0cf610b8d3e1e58b8b1b0b1a3d8c2cd8af907d2370a7b1cb1705f20c5c58986df1f0e3e5c19c833b14b605f41398f511d3e1cfc24187ab0b2212142e38b0d0b32166c2ce866702363d8c23f4f9796362c4c58b849702fa))) (q (q (ReplayFast.packedGroup 6 0x4ac33b86990b2e01bc2dd8655189504ae2128187069a189c62b85e30cfa1c4413f81b5155901be017829d175a148411f8bc10e261c6438b87230e5e1ce43d0806f17ea40642ba850517f6165c2dd85b50ad6312a037c0b9084a0bdc2bc820d04220a04199818b0b2e094c128806f0bca179c370812b0582054a004c00905012f06212819d033e075c11582331fee2fca5ddc32d14d513de0db84f704fd181e5dd860717bd21de7f8833c8c0f0d241a58ffd051a13fc3038edb18520d3c605460786920d2c14684ff1db6406c7fe8c2506960d2414684ff0a1a0d34145801f04522f042ee8fd30d861aec34c8bf5056615e4303867d1831181e212818706960d345568adb10ee06d417087930f66181a5e0c4250d861aec1a68bc11db61a645e28bc3055a19f41278aac984b0d241a5828d09fe3b6c612834f180d06e638f81b89fa7407428f8c50977709e47e985231775408e1a4833f011a0d0280fc45b085a13c27fec34906963fba7e9d01b1ffa09e461f8bc9203e3f4c80e502183ae2fea7e9c5e1083600bc05d842503b2067438d87190e061e647e9403f807e042c02e501f85762eea743c41b0bc23a1a80ec2791775406e1a4834b161940661a4834d0e89405e5fa9015849e2fea2abc52f0aad40362f78ef897d7175c2b5455585be28d2212cbeb084a15527f0c141011d30b62868228884b10946164fd18caa15aa616cc5706961954771442586960d3429e81d3007a3bb40ea81f903ee10945ef8bb51792148c158802d02162b760ce871b0dfe0172212c34b069a14f40e98eed03aa07e40fb8bdf0a462ed401682b1033a1c643cc871b0dfe2fec00c803d001a01741588523084a05041a78c18884b03bc20a80ef084a30fc2f08fd08df710bc07a455597d61bec2aa486f88463be237dcadd189621bc8068c2d176a0e0c7f08c110492091460c86fb17e9402627d8e649fe713ec76a4add95ba3f362948ed495bb1aec1a586c90cb23b8a111c34906960d34111900904411bee14a86fa90df07d40e545558aaa312c28e8bde8aab15545f547159f9a277a37dc34905ee2b7237bc50d0c41155637d85551fc22f7c1528c108aab1bec8068c2d18962f7c628852f0aaa2ed41c181eb005a1bdc0ce4555a01a30b429781cb03aa2fec11d85bb0c92066443785548df71bec5dd46f78e2a1bdc2ab85bb17f50186020810b00c13f861a4834b069a0a3414585070032074a5ddc3490696315c7f78c108df71bec625474580ee08a237dc34b069a1bec5ef874518ae2ed462881cb009207545fd81d3047616ec14b84fb0a0e066438987150e5e1bdc2aa86450c4a10542118431187e2f242f480bd005e3f84172827e8e8b40341a5834d0a5a14bc0e9804917751bee37d81eb17bd1bee8068c2d17be0e0c020802d0df60d243a2819b05460a741158bc91fe63062809c349069a3faa808c5bb0aad3fae03c8fea9fc302e41518fe0a01f1dbc38d500d86960d34805c54700aa074a804c505002e074a803c24b011d0d9e2978366a00b11a4751500380960dea800c4e508ad3ffe38c87990c0d3ff61a4834b1ff7033c2fd82929ff30fac05a4ff786920d347f14ff585be29927f9c14106793fc60a386969fdf17c41464fed863a2b927f5c58504513f5e7eb819c9fd314943124fe7828638fa7f2c981063e263a7f1c07704413f860718e7f0e890db61c1852f00820db27efc02f01c639fc0ce4fdd887a14ec1bd4fdb954209bc5774acd959a0b7c47d4fd9833e3f5e3058fd58f321c627e9c0e31fa30bd43054fcf8bc6182a7e6c2dd05be22da7e5c0351f9314a40d641cb86960d3402481ca9cf30fac73c4fc78a0e0de42054fc58322063c130440b881611327e1c6eb0ad2174a2fac5f90be9296e0148f2114b53efe377818307da13c27ddc6150c3a3b927dbc26304ca085c0df85169f671ad436285d29f630494339847c9f57025404b802885f7043c32f82fa9c5f12141c883d31c5d3e8624d813082e705cc3e5c4a30f953e6e0f38d288f970c843e54f95819200a27bdc42308993a7603b81911d393de603b808e9ee305dc08884891e8b3d1426f42fd821e0c8432f82fc946315345184f6d820e11327b1c65d1601032606680c902dd3d862c8858d153526be24b8499090a26ba7afc8e30b1a237a7a7c5950b2225327a4c497093212544d34f47801e3ca600b806a9e1f003400b808e9d8f15942ea4ebd869204640b74ea9895613c2753c11906253a7e35985d69c9b39347db469b844a16a434d4e918b6202941e54e8386723eca39ac17d1e8d0bf639a82fc8ae7046477d45718ae213ec2b94c939926047c1454af98b622be2649ce9519260a326e0c583044d1c26384812e992717e423e4b1b81fe0b2a58bc25f043a397a589c2831e411d7e3af878a961b030c1454b09882610d2580c6d51d212be6052826495e339ac774825495c7006407647639ec61d72379c0fb0de61d8a56cc7c70a2d2aae08f816e8e6f11fc0b08e668e131c2439b47cb821e197c3e581308e171c2c3414a5b842a098a4c6c1bb04c2097c362898c93df06ec132898d82ce0b4212ac0a51d79090612a8b17131a2c4c3778f6d048118c631881fc931b3dec12049098d861a7243ace6d01e521c61a48f608e573a0c26f472582c202d234dc5851ccd09567af824184821a6c7bc89ef011a) (ReplayFast.packedGroup 6 0x77401f473985723a1a1aac2a506a9146e28d87389d53121c7b14e4d80a239323e0c1771f41072e0e587c0980b032c60240e5891203925e8c51d17a12a7e1a48a9e88cf024c7ba41138226119a740c3d91e71327e0fc8f9a8fdf040c64f47bd8c861fba380c3290e01102e31d840a85f70c8417d47ad83023aa21c7c177071d1dfe33887bc831306243d64185830a1dfa73cc0351d01397604d8e789ae3134c72e45318a5e14c46b8503386fe350a400c26904da2002818c33f204b0d1c08c8314a03b07840f78c7aa02711a41cf4fcb9f4e088207ac03b028a03d27e3ce6d01e93e6e29286551e253db629b85390da13cd60fe852704093cb61098bc49e4701dc03982629d7f13843af83b29d0307ec75f4de3823611f26efc6c50d7e17f47884ddb80a60dda6eac01902023f1a67dc53f06f1336e027816e993f07041684c6183da07cc7cd4c5f82fe025c0b74c2398be31841c18c2298c3317c651837f194d317e64f8c23070a37ea611cc231c1d018605c806098bb317415182bb1bb5317668082a519b9309e61382a5054633ea613ccdb05763752611c385070237fa60ec1fb1e6930160b2816317f317d41484bef89ae026c0b74bd3831e0d742a38eb08fdf108c7b647ed8fda1fbc28b4b9f9bc60e9c6ef4aab8b52145a3c9c58f0da6171a380c2731eb11bf60408471073d0d5e03b822683e31adc35f8696825b134c55540e5822205dc098400b80163152071c5f10c4101860178e810339002e0308be30a3a06146318c4303e22fbc602835720661bf461e8b9f203a02ec01780e303361c4c0728bf91d8230dc038800b008202bc5dc40e5805e318c62180e303361c6c3818713030a404c61b85770f2617742f48c15005e318c62180bb09a2134c3808c1d056a0394094812d18922f3e21684bc8e0301dc17f8247051a08840dd82af13711bf626984d7074a3ae461b40e384762ffa030c54b0cfe407429481f118c62fbc6028c4301762f4c5dc83830056042c03086fd0e02038c1558edb183907c65f78bcf17a62ee40f88bfe979f40c45f14b9f8a96134426a8bcf173d30361218262981306143bf8ecf0f59301626a84d71e45300606180f497ab289c1eb8a0e97a707d47e54bd183d606725e7c43108ad2e9e03b8224974b0a5c1548c0e973f2f5426984d7173e0e948128bd0973f3ae45e7467f8cfe2f325cec4d109a62b1621784bc8cff19fc0a184d109a612f4217867e8d030514078467f8d821ae433f869720321a7233fcbd3158a1b1c35c86810cfe1964218901a8d0300ec0d78b9d173d19fe124867f1e5a1a025cfc67f0d03318462f8681185519fe5d2867b0cfe2e7c6134ba598ba19f46118b9f84922e760a08346967b0a3c18a4ac597a6313c36586c10d7205942e98b9f174a2b145d38c5d049209142dd8c2306262cf418c8b18958b1b2c0b684d3173a09141318ac4974f2e945d385bb18a92e9e268903c974b134c26b8c09180a0e9c75c8c00973f1b2c35c85d30076313c26886c709a606bc32c8ba7207e30343248b9f174940fe81f85bb18c219241398a9aa07f2e9c26884d3173a40f62428ba2974f31746028c5f0b7619245d34bd397a62f5426984d71d720e9c5e74b9f890a2e7a631c42318c540ee00f80f4a073030c0765037828a12f20c3c5e9030d40460a284d109a610cc808503584560d1a819c4d509ae14c42978f2397de3c8c618503183ca2ffa817c04900d53c2678485c6a05b030c148502b8a5240a601a8e64a04f1a5425d50258d961ae426884d70ba60fba810c41508ad407620a901b89a2135422b501984923f3280bc1470d31405626a84d718492b161378ac4a027134c26b80830b0a0e82808c695097d3fc62f882909fa719dc2604c4b89aa134c6254f6789a2135422e47b781c61edc3064f0581263c127a0c03b035d3bfe74484e09d83134c26b8eb89d133c242e44c739e821cfa632c0c31dc1318e2f78efe98970d847604c2985760672612c04b06ed302e36a8686978b19cc09283129787063c0c681fe978301547b34a9f8dce3a22437c0c910dd1ce60f890108e431c8415282a718c51c8663282bb18e51c7e2c2839e8e2313941f745e788be109c2f2c6eb0da115d625d811b098913de25d84c502361202213c45f0c6e115a1b5c2ff05210cce297838300820daa160c58d16910a060c287710ed21c743d9877f0b2a1832128c64508b508363218f6c836f02f414e82810666067a0cbc03701ea04ae00f808e80df01bc5ef8607084a30445e482bf084a408405c82a3005e0d5462b81b7183208340958196841b02e420a87130e361cbc381827f01ca17a40968c3f084e31120dbc02f054602e4212820d036d01be5ef8607084a01bc6088bc9031600bc15180b917ea09441609015036d0d5629185e3033a09fc199c72f0e250b068108424836f0b04389819d09ea13cc13f8721036d0b0638f872f09ed09463038c11057e1092106c18b202d06d629285ef0caa18920d9c17506a9062e1238ff6830f0afc13f406f80de3062036c425030e0d241a681b503661c44005857500da08a20a9ca4b063a25a2037cbdf179201bc095c22b04663fdc5fa406f8c0e304414e842506920d340378bf505ee405454f406f817200bc14e86c30d76404c80c8c3318a215d427e850d17f60d642908bc10e261c5c38e872f0f42)) (q (ReplayFast.packedGroup 6 0xc4056843b0ace07e45658d13a0e234cc771443b84ba02bc589806719ca41a469f84fd09f607fc21d90a11a2607fc2d881bb04b60de46af8d1506fe2c7c16f89269a7f00c428084fd09f614a429381f500ce02bc05380ad210a16cc69f813900ea0cf4831c11d0c5134fe28084fb0d9a1b2c0b78d3f020e397c1bd8079078d34fe27e8ba709fe1afc35b8d3f20c6426a842c0a7015a00c405786c50d6e196428086cd0d9641c4797816f00ee398435b845d08b613c46e6906b828e0d1a699c50109fa34cc4c64d5384e63562589c25d20d2339401889db1626029c056906b0a4e354a589cce520d2097474c80310a0213f44ed80af015a10ec6a98f2f20e20d5c5898d591d9b07bc0ed8d0a97ab2f541208ad705ca241a5eacbd505de0b6c48a4bd5966a0b644a5425da0d233945ea8f351d9a0972689cba71a253b362938ecd04b6344a12ec6c50d6e081c294865900723cd427f825d159709cc84b826905d62b2a827c05103a12f568348ce517aa413c362852713b613f46a98f2f210a0b32827c5271aa609cc6aa8d5993f60b544f64d5583da076c6364d5398c6344a5eacce520d23a644ed8d532146276c27f86c50f6a2f546ac82d1059a424c7974bd593b602642d8843b016a2f543c14d538b6213f435b86c50cb2185c1a381472159353e138904e9a672c4c1ab4cbd9aaa32f41538d329a27344c6a74d159a2a08c46a94fa1918a28bc7d08a27144605ec7544ecd89fa2e9c7668d138462344a855c2732155276e13989daa14709cc85150ad9d56415a855c269156942a60928314a14b16545b05057a0ae353a6afd0a51abd276e138826913b5429e02a81ce97ab2f546ac90a384e2281a5eac4fd1dea42841388bd5140d356627d8c6320fe346e8518d590462346c1c18d14a14b08c468d505f813a417a851cc7d18df08c46374c7f8e4231fa850d09f04b62e9a84fcd5b0462345a6e6c6bf0d6e3732838c16120e2097a84ec053088a0dea58bc30105212c4e5898167162d2c4e36686cb0d8a05bc58982d2a1370c5443b509984d22b1a84bc269155133fe2dd8e1099fb33fc67e4d038b620fba67fc5bf0b7a340a67eccff0b7633f284ac0990b6205fc848c3ef016941a68348f38952f2a5c103505da0ba272a846c049008e0b4a845c315067941a68348ce52122422c27f86c5210e159c0fc903d211a29944c682d1059a424e17f80ff05214246834908b210e159c84781fc94cb0bac16a8a64a117421c845843aa11f40f477181bb211b41ec1779072a11702bc1035089949a0ba4469508784ea41964dc82e920c9421617f8356a107003483e506b80d61b343658017008a41ac79750818b1a29da21dd0810b7a10ea840cd5f0b7e356a83fc3bb00aa0de283ec0750272023a835c3031f4d35666af906b18f910ee2dd8d5881f3016417088d5119e0b4407c810711b218b421d43ab87561d7283dc26f1195297e53a826f05c228e40dd8a5e88770d9478a843b0eea1d3283cc2f514e941de13782df148a06ec532507585c2233a839c26f14891d463a884e29deb060c27e84fb1d923bd2838c30300fe3e9a837c303044d41ae1c18d52a0d3149c294906920d641b617588cca0d70bbc36286b70cb240f2834c5270a521b1435b865911c21b1435b865920cf0ba4120506584ea22ca831c6cd0d960a3c1468301018e05ba830c58d14b9417e03b825ea0930d9421d504384de09d44db503d84820bd44664ef5816a026c2d94e338706380202fcef500bd373625986969a7b09bc51c425d8d7e1adc0dd825b04ba1a5c0a3833d011e2cf600f80751679097612d86bf0d961adc362833f068e046409e8d3d04b934fe27f84fd0d9a1afc19f8347023204f45f78085044a34f682183149a2303242094d07872238ca672cce51a7e373411e90491a7a09cc683856720a5341e11e82311a2213f403b822504b6341c0ed903ca0931adc36285290a4e196413990529b9b339469f8dcd20920d3c69e905d13962a5e2b38a96a0bb0b9c52c505b83760b42824c34f0d6e1afc69e85250d321634824856720b5373635b86bf0d8a14a429386990cb2417454bcdcd152d417629486c50d6e149c32c858d20b72a6c1758a5c92df036c4b75059885a117a82bcd4b074e351282ac04b1ddd412613a89ce9beb16344e74d3f99ca0d3c6fa85271a7d339627e854b19ca16ec824823d046241542948d1100ee07bc112825b03fe40f282acce50a961b1435b86590b76414e82982eb05d2252a829c24120a30bd4483504d8b2a2c62516ca2d05ea2312824c5bb1e73296417488de9b9b0bac52c4ce599ca14a48264ce5a092413435b86bf0d323ce42a586c50d6e196428084ff0d7e37dc32481ef209e0694120829b0566373467280c3205a0a3c3f7802902420c4c10e827304d22b2a827c27314594126824904d869e34fa824c6b70a961b142948659069e4122825c25b0b6540fe81f8a6b864e0c6453550499bee1924823c24105d22382822c09902fe02d2821c0c7051d41061898ea70242023a81fca5d063e292a81ec9cb047a34e27dbc9cb1f4316545174f9b876e3aaa79cc2731e713dd64e7832713713d8e02583789e730cac1918b1898c713f427d825b039e005c11241b78bd206da437cc6310dd296e7e28a5a9d3f3b947db4e878d7e3a7a3d8c1930f611f1e28987c6807f) (ReplayFast.packedGroup 6 0x3afe1e98ebe93bb00142d3872b85ea2772343c3d307ba2802301c41f000a169c1e785cd0e563cec30186d50d6e1b14195817d0b2a125c27087870f463ccc3434f3b84d223ba301c41f04d21cac00283cf083e169c301472b800a173420f85a71e521cac13482e9154d181624e86050d0d1cae36a86b70d8a1654195872b1e6717fc32c4f2985ea419a77ac27104d222d2301c8f3092e1b5426d87870f46180c472476386ca18bc3b14e09884212024eec27104d2277268ac27104d227523dfcd1508bd107e002841f07da3b1c002841f07da37a43df4d859c12234a20fc005083e3b1c20f8de9000a1efe2d38ecf0ee7158c2ea441f9bd200142d285a70b320f3c2e68ef50f7e232c46a88e111ba234c04986d702fa125c2708ebf119a1e241b183650ee6236422882d511ae233c302841f07e208323dfc4fb0d6e1b1483386590a52186c6c281ff040e115c02480ab01661efc08381d29deb00142d38d3305e23b7617489b89d9f27341368a44947328e44df4eb387da1752704c3d111a937e61748a4c9bd30bd48364d85a0fe3d8c1004d5f8d8a41fc0e98051089928e61368a389a7b27041e889be948327241368a409a6722cc13688ca9a2b0ffc1064d139eee3cca395c49702f61caa683c22d191532f62728e1c993318746e646db89623daa301c6db065e165430184970d0d302e240842109891cae3958c0a887303f421c4c7fa0be3e9a4d2cc7f134a262a63fc0d701b22bfa4d2c0db134925be63f896f12d131fe06b80d914a1137e75984de98bb31746ae8cbf054e34d2390c72118fd1d8e3b183b28d4b1a948244b3585ea0b7c59a47bf8a06140427f86cd0d961b1422680c90c521efc2084c6b82fe2fba613c3b120be023a58fc3e1148229c42d883d914f92a5e36f84e294cb1b7c26d4a43984e32f2511c36519d1198624f80d919e1052e0a589db208609b452145578706350a12ec8cb04de237a09ac273124d001653284fb0aae140c09a8a230b623d8c330825d000a08b411d8195015e2a5c12d81fe952f36546c78d930b7e0dfc4934a658a0604d4511825d000a08b411d8a6494bf09cc13488f08aaf140c12e8135000a08ec1168a23032a297a02fc04100be155a330c5030cc20974002822d0476065409a84fb144616c452f8f6314ca07fc12d81bb1b2a363c0578d9306fe29b616f8b1e94cb065452f81f91e5e159c03480990a06140427e86cd0d7e1b2c056905f06ae18a408e816f018e344c1884a5f83fa096c6c64a238a060974002822d047613f45d38d8c8cc309cc0024647860e05ba002c0051e710e36065816e81f3026c07c4005800a140c09a856704ba06540ff838d03760eb42c4c8cf0a330b5446643ad85d20b7c524438d84de41ec107c2e914650016281813504ba0654002908f03fd03e603a807917de42741e34005800a41e446940058a0604d4002826f01f20f6410782f5148a16c4540420fa0f616c446a40f9a08e07e42a586c505ea41ec2d880f8800b0014281813504ba065454b40058a0604d412e8195040e07f42b38a5f09f60014281825d032a04d40fe907f040e159c0ea84fd0a323e6c107824d04b606ec1c68ca1191229940c48ecf03310e360ea802d03361c4c38d87230dfe0e340208c6a871b37e40c48d86841f13f40028f9b09f6140c12e8195026a07f483f82070ace14942a583cf03aa14642cc85b3174e41cc1d6820f19521b642c48bb71942322465580710562191c0cc838d0e261d3439187470cc1083e83986d903aa14642cc802d03361c4c3918747041e17043d28c531c4a38246c6864700e215ec330cedd0f2a19841c9420f8a320754016819b0e361bfc38990730db216642c48a230082083c02e4a238e8e1c8c6fc8d87185e29b470140058a0604d412e81950a323bd41038567000a06541038567144529b632380711dba0e1c1c9874d0cc21e52511d07304de0bd4465420f85de40f2002c19503fa29b41268a23194600142bc8e10800b0754016819b0e261c6c39186ff041e0014635c05d05ea41da536ca6d07b20f8c53e85b118c709bc5204a6d94e20f6c53685b11a7914d629a836e962f041c16841b983721c4a511c25b1b111f360658b168473114c2b8414b93b6410c4e54135829609c409a81830296276c2d8825d045a08ec11c84fd0d7e318c64c8a0f1d56341c4b28d150f9a41c4272847f18d6288a68acd331de9341e04c8501010a022468a8d58993309cc0a54c6b8922341a631c18313b602642d884fd0d9a1afc3658d8506ae09cc5078eab1bd20e44511812508fe1204188816f094e11042074135829609c412e814b13b604d413985b10472283c513896502fa1b8c24c83d309c21e1c3838133055e27b23e6cc631b1904d60a589db013216c412e822d047608e428084fd0d7e05fc04280891a2a3aac3e681350272051c23f827303c2283c51383d31f411f36044817f0132140427f84fd0d7e1b2c6c283571d7a046418880c70f9a011c84a4721832a1c8463582a3193134fe79d80e4829709740f0814a9a6700c4794808e826b026428084fb0d9a1b2c0bf8085011204e419c816f1a2a04d20a5d065139504d68278fa6826704cc0a581349a2b1b343658e5f1d7a05bc7d38115038a00a2672c3790142097a589d0a700aa16c467d443b88be1174210844c84bb2c4c12e906919ca)))) (q (q (ReplayFast.packedGroup 6 0x207428b48298a3234cc26c878f0b46168428c80050d8a20a416f8df2905332644bd845715862c5a409c82b10523c42408c81310223c423c7ca890f1e237a1c4c3651f1a1d743a783888f1f2a243c74a438a7e41fa3afc3d706ca1d7c2714a3f8a6e15b23afc75f1f1927164e2826d147d1c8662e87210702290a6f9ca3504da26ea6f4c18f031a07f26e6cbc5097934fe283850d0b6533e67948de911c125ae1e9846682a7054c192831912d532f63108e4699330b3c1668103039d309e0b380b49587429c106483d907620f428b4a898a322a2483d466181b219842728cec957f32f47084aab8a1e16ca544c51905d2209a542c03701d928ee1378a3a94f7063c0c982cc94c715fc5d347098d7e1adc34c46b18efa1ac217dc4a105f60c840878708907314dc2b5482f84de28f2413c26f14651fee2d68aaa8a3314642d38f388f1f0ba452c473b91be0b7c53145198a321cec22a873b0a3200143c785ab0b5e16c435f86b708a623544b788d306ea23641ec83651bf61fec27286110d2d1fee54288e28f1f1e3c28c818308c6026439d85ab0b5e16c400286cd0d7e1adc22983751bf220e41ef8a7b0ff612dc34b861110de2afc41188270a2e35c406d8365002a009c41780f3091633e23fdc5af0b62114c1ba818308c6026436686bf0d961adc3fd861103e21a642728ec900ce01a483e808f184e05bc00f81bb02111fee2d585af0b62208c413851706ca00543fd883701b233a253dc5ab08a616c44158a7b1dca18440f884e509520e647cf8a889073146439d84531bf220e42d885af06ea16c4561836505d2293a561c2e920c23802542c58d1c0120e61748a52906f1b343658fc68e77001428c8463150a37a42d585af0b621afc53a8a81107220dc5618a9b1ec21cec22784b506ea2a2c1b28e2d091e2a3c58fc4051bc51cee54d8973065a1cec2518a8f094e3a846f9812506852a1628c8c9914ea16c454083d9150a00142d785ab106e169c2b586bf163e16ec70884e508b6387424f848b12e62a3c2048de29933169c2d780050a3215ac17a88d30b5616c42a683df163f388470784e51c360e9c7558e0695873eec6e64abf902e205428b45198a322ade46e82e914ad2ac646e88e985ea2a4a28cc24d21122c7c3c7800515622afc28c817d152e1e243a785ab0b5e16c435b86c512de2adc561805911aa233c46c81bb1e2a0b342a588e89587233c0dd8ac19daa07f255bcab7119d2afe3c7800508c62afc77283ad0b561b140dd8f2f059a0a141ab4abf85d2205a558c24d21122c7c3c785a70b5616bc2d880050d8a05f454b87890e9e2b0455882e111c12ac62b588cf15622afc46a88e100b223642a68f149583277400285b10b5e16ac2d3856b0f1e1b1422e8abf83762ac40838f6305a625ec1064ab783762c5a559c40508f12ac60dd8ed50401277617a8ff492f7064c1b085fb0a2d25c614585fc8f0706ec3c1496f8fae1f6428b4837906e20e428b48239042208c28b4833906220cc28b4827904a209c28b48ed8276023a474c5f10cb11e3e2d38763a10e41723adc03100d51cae30986588d47100422f44638322063c797441f92de233446b80dd113d0fc634a8622841f07b480e412f8ec6427a07ac6d51eb90396061842f01e9001600285a50b4e1afc35b80e5025e083c1f88c990c3a1a6434b8317090612b425c8f3b11d209a445088ed0dc605f469f43f1800a04bc07285a707e20fb44ee43f1800a169c09780e51dea15947d0820f800a04bc072841f0b4e09a447a412f81ca107c00285a50b4e1afc35b88e3119623540978c990c3a237448e8697090612b425c88db113e119c1c881770eb61d643be87850d461e3a097c0e5000a107c47185a7041e34ca072c12f04d200147bb872b0aca17541f683cf0b4a169c35f86b70b3203944b8861d0d321a5c18b8483095a12e40bc8ab1156e2b044bd8391022204c438287590ef60ebc231836306ca0fc455f8451041a3b8a558c6e305ea3b3c4bf8f71158503960028f770e5615942ea83ed079e169c35f86b7156605e437189710c3a1a6434b8317090612b425c84e1156225e43c3870701c925c60028f770e56083e2b285d507da3e82097c0051eee1cac2b285d507da0f3c2d285a70d7e1adc1078fb50c3a1a6434b8483095a12e4821831702f2411c546897108ce04443ad8a570e0e035c097504782f21b8c17a84e11d9e1e148238a8ea0873b3c17a8a809f6b15947d04ecf8d6e1b148214d3d80f60892395c72b04d21cac0028f770b4a13f47678fbf07da12a41cc8fb504da34f27dac26d138e3e7c4e04ecf800a169c7da85631d9d3ed60028f770b4e1adc3628fb50c3a196476750478eb2119a767c2f51d9d3ed67bb8fa18d6e1b14821845e8e5700142d38fa11f6a158c3954fb59eee1adc3628fb52087185c32c4fb5800a169c3958fa18b4e0bc44db4f77883e3ddc13480050b4e0ba45564f7785d229726c9c1131f6a119a6adc48102be11323b9c0db12b91d8e11d87728c07036c06c897681fb024c07e8762883f356c002860307da107c2d389dc9ab7001420f85a71ab6158c2b2872a9ab7001475986028ee7364c1168d5a8c07107c00285a70c061dcc4eecec71de923a613483d311d124761e983dd12391dce30180050ee62772799c00d002e05fc04749dd8c06107c0028ec713b9) (q (ReplayFast.packedGroup 6 0x5dc7d24c738dc231cc7ac49dd93ba41d44704f1b8dbe3c6a7b0c0130042023a78dc3e10b223c6a7aece4316b53d5e226845c9eab1b842e34f3b86fe36b2599cb3305be2512793cf0909b93c6617a82e10fc53c560be8ecf8dc63d5a2e1c6e10b863aa679b8f50915705f40bc817511553a8622f840308b9394e1098337049538b635f811d1a360c52681cd1b0525101620284c480f71b34365857f0452340c03d816e9c0312b434b4df98fa208322e5c4a10b9537ce70984e51c3d37be15a8d009bdb01dc1254d9582fa138a6c7cd1b0051357e36686cb12fe3c9c0e94d5b81862a124dbc0cf082125be25486968a6b351c1588e128087010c29a4833898613c2318c83308b50ffe3628ee30f1e0ffc31889b714f616842d183ed1d8e01a4043896e9a9f1afc3628d5a923b247449283d1125d26de3188ee30b4a16842d189b7015e0ffa4dbcec7136e117268dc6cd0d96031c1c64d078242418a681c07f12951d463a8838a9983064c0658628995f142c28885b2995b108c23e4abb84de2aea645cdef0b7637b25afc58d1d512b862c68b0095b32b642df85bb195d2b6665685bd19612b262f8828e9557026c1e349ad812e015a297c6bf048e0c444a5451b8a5e146a318cd070c6125fe0288a4092f3126424289ac929715fc11449438a4a20e2479c53f06e91a8e04b810300ad18c612082e911e6252a209c4fb1915100600d8017001a070472f805687ff18c43c786cd0d6e0ffc0c18401184e1c9405a84f1011a2fbc04b8cb319f6308c4bc8f251fb6104c6838b5e882733f406b86a288030ffc31883e91966081c200863107fe0fa46598aab1a7e13940c1878f0d9a1afc365818d010e02a45d080c91f26250c209847f02be330456c49438f1e063431883ff07d22aac0c184010d9a1b2c05480c91f2606840438e61087a2b82200c63107fe0fa46598401040d23ce13788f28d4709bc4734401880218c41ff83e915561e3c362818d0d46116c2268101020a3e4a351c3ff0f1e068431883e91a7e13940c186a30d9a1afc36586b70d3a3b6421a808d0152176a351c2490f1d100631883ff07d232cc29f907f04090ffe3c786c508ba117c0438d030b52026c4a18401184e0f1c22683ff073d100605889431a06026c2d686a30f1e021c045845f08ba18c44bf83610882108c2018401159220e4281802915c33ee45704ac9840214ac0c787fa92ff08346af81fc9287340c2d486a30f1e021c045808d08be117431886bf06ba0efc1dd8373087a1c94240820710721494281802912861afc35b824b0d3208a42608d1b0621250e35f8481062e0d4c6838ac9048225fc1748f711285346e06184349a0f0bd4175890704de2392681c6a30c6232cc10346a38f1e021c045845d0c621b140c681a31072340c6838c270d460d741b987fb040a1f1c5204d07831a0eec10286a3020a041c52046a38d8a1a8a681c78f034618c441c818d010e022c22f845d0d8a2aac7308cc1089a100c7c987ef1dc52b667dc80568d47113435183610ff51f1e3f787c692df3b8c3fc87ef15b118c63c785a1010e022c4b785cd0aca340c6138d1b1a0e060c0fe818f0c621fe63fc824105ea1f82699c1930a2e0a1c7c94d079a0e063c0fe4d1b8f1e25bc2e68c270d8a07dc7aa499586320c9419389949a0f341c22e4c2782ae309a683c6c5089a1a8c1b08f109a071e3c4b785a50b460dd42d285a10aca168c4db8ee292df021c04585d507da340c103845d0b42168c2d2818d034626dc1028e531cc225ba681c5a51981331e17a82eb11f5330667d8055040925be22f845d0d8a1a8c4b78f11136b068c2954979933a09bc4bc497f92fe09bc4da4cb38d9a1afc36586b71eda20e4645c4fd0b652b8636686cb0d8a015c22683611f29264e4c9898b063a2b824c9c3250632264a555c5091555290636686bf0d961adc5204ba18afa0e72564cba104de2b225a1cb1104de2a9a59ac0751e312c7e06583010515013e027837891db01d44764ac39a0e31f2544c57f044908b668d822d047636546c783831915290677e81d2947304dc047478f8a323ca43c78a390a3209a417588e4947309a447949c591560374482472582aa1c924b8c57d1d5525be7bd845c907b10b42108dde906712d47df4823896e3efa40fc4b31f7d1c36204897089131224088870c8f8332cc1188cc089bf126c26f87c0902703644f3478f8b4e146440f878f04e6252a3c7c81f000a169c41c85190f1e09c4462881305c2245240fc0050b4e20e428c82f50f1e353c4098b348d471a8c226481d87a62d0a409c1bb040a07fc0348e649023169c681478f84e61462395c23b045a331a2c4c4af163d146667c878f103e15a42d185a1000a1adc362858908aa146439588328a33001467c878f103e16242b485a30b4a168428c86b70b321b1432c84510c261864409896f1046204440e883d02f61b543af4589800a33e43c7881f0ad2162475988dd08ae168c2d285a113891626002878f103e168c2d285a109b2115c4db85890b4216942d184d908ae27161d689b78d8a1fbc742810719f620a64bd844c903f1464699881f0f1e168c28c86c514820fb40c18d1310520bc4415c2df137520a60c183ed05a2059c081875b0169207e28c88291a661e3c2d28cf90a3216640bd8a3908a2271417889b713821b8c3af481d903e) (ReplayFast.packedGroup 6 0x12bc2568c4d18822f2c48e89a116f242c41fa80d501ae19f42ca81d50ee2306c53e871d049206745f0457b84ee0e8c26784c709920f3c20a857b1682411c5d685e68af71414206c4e708a62fac62643e598a614141f285b504ee0e8c206857b08a615ac626457b8996132425e8591011a2a32206c4cb0992113c1ef8b5487cb160462c84cf0996131c26483e5172e2dc45d6840d082a108462083f50ed21ecc72e90bf08861eec260440d897612f4373901687cb0d9c2be850507460f3c273845317d50d9e626827798b2314c1b390c5074a30d403c83e504ee31021f2c43d084211a4809850d081909de2dc8277028642fc5e587b308362e0213bc4cf099242ec3b8876b0e3a1cb43b283e5070a2edc02580311e7e2ff411590bd00d62f840ea81f5048a09dc5f6824f17ed0d9e1b3839386fe30ba1b3cc2f18a616e426784c906ce1d2c3b383e480e3133c26580710af60e4a1d1c4fd18b2133c26483a3218a314c1d28c35200a310485d876b0eca42d41f250c5988e42de1d48c529ab705046ad4b818ed20fd626584cd0bc20fd21d1d0b7189a0dfc6178385176e00c427d8f63009642745d685030a0213f42638b81188e02b48618b350052047c1d18ea318692e0601884fb200610f46208f63009642745d685030a0213f426584c709920f3c860809b015a430c7338bfd166a16942df80290182047c5e58b970836113c5c050c3815a2fba860cea3078211c4056816ea16f13f462983a9074a311c61a9005188242ec3b487b3216e42fe0a1814717961ce460d50b789fa401462090bb0ee21c74629852717c242dc85e4b2785762c9a85ec1851e4a2f2a85dc5e1099613341fe83f5016e02ec20a8fe7179542e603c8028a16f08ec5fe50b58b7a2ff2039c07300f2399a1b3c4cf099a0d9a1fbc4cb099a02ec1fb50b3818a00a21b4c04106d109fe2f4827e9d1f00b4047822b1d1d138636f84e09cef184430b87fa9c830d2c31c86d08e3f020c38f4dc187d6026473b8d3180aa34c26c5c5630aba145a6c3c6370cb1336672081d2997732ec15d82a519b132266c38d8b070632222abcc770aae3532698c54706f10c161828dc0997732ec1538d30a163141427e856e9fb317d414649878a463f622fbc4a3091e261a2f9c5f70be61b426a4c4171a9142be29e81d0a15b17b42f586d0a14f14a431350a18cd20c5284fc6eb1d193a960498ea4a1371bbc1f68e8ca12b18d43198516a127120c278508f82ce0f2a694c6e50d2d112e010839e83d30fac2d280658dce175a031c44b00a60dea000c0650002018a0efcd2903d2077c682454d8a9a280a479c37511e642262a186d0a10f3db42b55085a0f615c283fcbc104ca16c44794fc59f8a00a4790804904c939fe435886d1dc9037e017819d1cfe037a83dc1fd0a7a15aa83cc5070ad5299e83c8a510632299a83cc32306362b7a53bcfd1149a0c9c53b4fd186460cac579404f8a0e013a793cf271b69153650d854d14313bfe35f86b30ba51d867228da48e53158c2ae8eb081cf1d8439440e18abe1594758400b8016313a001c0e7000603824b2c6df02ee3bfa4a8c95104de2592563c5371fa1203e563880e807f00ac01f47398a3e1ce2726c0c71c9932162bf8c848853050c2144f7b8dd23dea6eac63b1ba92f460168bd08b1319ac2c446db8cce1b6a58bc643162d41d62a390a69f3715f47cd440b8202102a2b9c3390ae53a2601880af20e9358e7448a969a53358c0ec8d28962715045895077877633ea83ac3b1011d41ce17882f3127141c60c184f0a0db02bc2ea5069802200640355067874636ba832c46d024d0e662be8398a0c7281c1f08a04a0bb004c00d806a956b14dc2d949d593aa09d41368ab4a0970f7c513504787be0f741e88b749e63012479850438d7e1b14226815f08f929961f08a649e6f410c6664f27999a10746dd4f0984da09d455e4ab984da2ae241bc42f106d1bce04984cf08ce04443794a658dbe3c245324d0d8a820732563c26d04ea2b1a685c6df1e4d282650482f5117527ee462826f1169274e4e9826f13f532162a0904a990714dc293856c939b22cc17a89cc98fb32146418c7c990b320c0ec8c849907079c0ee8d0c971326fc19489588aa7320c7a845518aa615445c44c839e6e3d52640c191031a092a4ebc9d704de286263dc1e7190131b60f98c8318f6077c6364c8383d2076464141f383e607740f38d0a9e6315040e74ca598ce32ac20d8ca4885300dc2148f30992b32540f48c70a08736ec20d8db282570044095501d8bc218327facd491976106c6a84c87992e31c411a8c869f7736c464783811b593ee66e182351af13e8e24c89d982ee3e8a407ca2704de2762402c80504ea09b44284805901e09bc4024fb59b6236dc1c28c8e9f4b309c39280b517de013a7d0cc8f1b6e0e0c6d649d593aa09bc5034f9f940e0f545004f959132221c1f0888891330f741ef88989f1b16a47518aaa9ef712cc2784d89991236241c28d8a9e77326c6f283851bc1372612d8a889b1f064c6c749b78bf626da6bfc02f18cd2c9e290819c94db2474593827314d92c9e48e83df05be2ccc1e98b269ae7343c6b94d7d9a5235f411a8dc89aef0e946d74d759aea08d46904d239a4608d46bb4d2b9b623cec6db4d0f9a1e35fc1198d2a9ae735cc6d482351a3d3a2636f8e889eef))) (q (q (ReplayFast.packedGroup 6 0x131c26684c9079e2e34449889116f605340a88b950c2a199c30e87fb0e6e0e5428b83310796150c31d43318992133413b818716f603540a88b9509962e340a6866702c232b20a8c277099213340a88b93099213342c94151829a061c13b84c9099a2dec2658b8d01aa0f3c0a889a9112622442d2846f0b12046c19886770c4215742ec43318786145c1ca847e82a319dc0a6827709921334094815106620d042518c208663132426680d504ee132c5c686770b4a04a41b383cf08de053444888930d4e3a5c1ca90950c4105360c38277099213345bd84cb171a12b42578b95135205340a8c3311609053606a8277030e13242668b7b09962e3425684af13522e5424185ff0d5a05440a686a90d063e443e44367899a13244d48b9509962e3426385eb215a2c1474b833106822eaa13bc0d5218a10b413b8187099a179c13b83cf0136060c72e89170a76400c05a4277a18a0354216818706ce114c13b436788a6431422580d484a3132c26682f51279061e1b3818704a11286092867306210d9e1b38187099a1324250893e8b270f7c5a844a186ce061c26684c905d22c121b3c187079e164c3d68367030e035420a83cf098e116c326865505b60e1480184fb0a0e16b4313866709521b440ad84f086cf03542ff86ad02a2053435484cd133224842508b5309520d9a250c32d0941172e29d90028b27061c26584cd17222d3c2658187099a0f3c06a8655122e0f7c5c741878136061a237c5250ba10e161c28c4c889712a431143c182d6059c26383cf0da2112c1e085928897113423a83c4870b0e145db41878896061c06a85930b96193432a8675098e42dc5d686d108de311a33ac4c90b4a0efc16d8b5b0e5a314a2e5c4150896117a250c4a10e16172a225c187079e112c2c5c4a920e1112e2298415033b188c06a41878b260d7c0c383cf082a035426584c9033a104421e802507961fec29282db16aa114c225419d8996162c0ce844b96b2112c49145b98a4a187a225c2ef15d50e4e2d68371079506762c583cf07260f2c1b8819c872703542d283bf12860b6e1c98c4c833b0b6c1e783cb0886131c1a586d10b021ccc0c183e503390b6e399858b0896060c1e783cb0886131c5d686d10b02152c0c380d5099613c40ce86890ba2314c33a85b906120b6c5cd444b879e0f2c221818701aa131c5d68c4d0da216041af852508951cce20a845f0b17035426584c9079e114c32a894116aa1ccc2e8858a8e670efc1068b3105b22c2a0c3c0d5099613242f88593030e114c5858e8512820b6459841878992132c06a8765098e1ccc3b3818721591d9e26585a507be2e6a399c4cb01aa17bc2f884c7030e42b41df820d05b70b6c17282ef15a5061e2f785f10bba132c266834b084a2ebc5d480bd07fa1dc43998e59030d0b6e742891105b6240a3b2c5f116aa114c4918b5905ca3a1458e472d8b723132160c2c11699047e08f80288897112c28b470f82ce113217dc0d905f519ae0928f8a8c772eb436846018136399a06ac0d50b2517961e28e67087a0dc40b083c30901164e61a83a518a513a66a783c4878719ac337851681ab42dc06a8c4686cf10541e7845b0dda41c2128c41504a109de22784cb17060bd449940d581aa133c26584cd04ee0f0c1b38b67169e0f7c72e8b8e8787133c26684c916d22d441ef8e5d17250d9e238846904ee035462c84cf098e133425384e909520d9c1e18b63167e2dbc1ef860116d62eb46178c4116da0e0420d8569176e2f2c0228ef28787035413b8469094e316425584e9099a164c2d283c30bca179e5a283df16f91796620841b179600dc41b4593879e0e8e04d83ca84ef03541af84cf099a13242c9846f0bce09dc5b48b51077e2eb41d183df17250e8e26684c911220e8c263845d212a179213bc47108de035413b84c709d2139c31d83c1077e1c3c84e8bad02dd1c3e263853b0a862ec4368463b898e0dd4479853b1761179e282839506e9164e06a84cf0996133426483cf16ce2e345a783bf09ce0f7c2eb8b8e8b170f7c5cb440d907215ac29d83ca87cb02041cf419d888a0f040b740d5833a0354751435b970a0f7c5a3419d88de11a406a835f04ee0e8c62c84c7033a10546268bad1882106c5e5835b09ce114c255908707ca0e742d286d10af6004e009802501dd0f96007903a86b70d6c1f2835b18b20e8c13b8469033a310420d8bcb175a313423780d5098e13241cb858b006e10322c5c899110d10361af857b1cc2113429d83bf1ce215aa1f2c4cf0992390c5ba435b833a105423780d51d562eb426385a50bcd067606a8eab08de06741f284ad09920d6c5ae840d16b61634629457b8a7218ec28b435b98b211a4237819d07ca31041fa876f0bc20d6c13b8c4d095a11441d184c907be10342b58897174614b462985930b161c3a206cc5908d211bc0ce83e518820fd43b487b30ee21c742178bcb175a09dc626845101aa0e8c26383cf0b4a103435a8c530e72306c2bd853b088a43042b78bb703aa00ac5938edb17c115ee847843a881b169426386d1088639721f2c277099e131c2648b6508be18dc5a38c4d175a0f7c32b86d10b4a2e120cec46f01aa09dc1d184c709ce114c6268bad210e0f3c73d8eaa81ab09dc1d183cf0a0a16042be83e508d20e54629857b081a316428f8277099e13245b2842f08a2) (ReplayFast.packedGroup 6 0x21841c883d1112a0fcc54b8e26891b0d741af863a878b1b8c37083c510d10246048848785be053e174885481231fe431c835d06c2083416f817905e20ba4048892d0a261404431880910ba26344f78f7f042639fc40b827310b60d946d6409186c20d7c33587f906ba215410686390122210443289a901262174555870b00460f3c1f4886d0ffe21a4448826f090a2592048c879029e2104048892109cd053e0a787f906c20d7c335835d090e139c423884f109a210c4288455108a21241ec8365091a0fcc71584e51c51139e049885c890f0d7c1ae8aab07d221a20a7c86d029e0d841af866b155e21342438ef70f0a1dec7b284871dee1e2c3d584e707220f842c6834f108e3d542cc8a26955f0d841af866b0b3a09bc432848712292a7631c82d0952f0d7c1b084e51c6106ce33483371e1904460888491065206ca51ec86d0b36217251acb9f1bcd10e61f9843887cf0f4c1f34023925a008a513c35d06be26524e9c59d0b361f7449687e893530d742ce859f10da397442e43c5878a21b2311c0990c451d7e2cf875e934309b4785480586ba24b472e880490971bbc1f685d690870d741b08843041a212a4b2c54b12c9226e37186d7113526661f7899581360f324bbc6e104de17224a1c1650da1244631c82cc8ecb133426583fc8dab1d9448844df8daa137a49fc2910426263249ec1f703a124ce32c892f8d7a1a620efc1d703bd09ae2ce826b1e350f9e2428d928047008c2878e83011a08921e2c35d06be16941f383c48c770fa4555429d8c760a72496c5b106ba0d7c05283cc9247057c0ab814892430d741af85a50799225624e848b11291a8605286a0922f13ec283855d031524561f0858d1a1524462f289951fd9240e6ae82a91be122b646282e913d90a7e14f82b705390a7e14f8cc3054232da14fc29f057234da44bcaf919f60992449c5f30821126e24d81771601224637286590c32115a447c5430c6e400a443c04b0eb520e64fd82df13a520361eb8b10871b32ec1c64803901a09bc401483793da09bc4e847ad8f5a052a3e4c0930b3e3afa3d6c78f0e1d191e16186468efb269445680dd120d1dde7de817f02de021472f476f84e209cc5134767874a3512130caf91742098237bc4fd0ded098673782608e6f1cdc16f87668b7f184430b85168b7b16f42df8cfe8b7b383c2de8e208ecf0b544834765865a17923a9ce4519151cde56b82e91229079611282210b060c420ebcecd03ca075c6b546a98a1a1aa2399c09b012a0e72396cf23011d08461228ba680130bdc00482108e1f0264132470b813616941f58e6689f30f8c27c8a968d5b14642e942a39b3a0a8c66a438d871a3542354c2170f851a0e1da8d3087731c7c12a839a80fb01f41dc839a8ceb141c27f856a8c7f0ed41bc463b854a0adc15d8cd6853b0a7415182b51b9d0a76673829d19bd188e0dd82648bff0f844b245e79bf23a122f2c9951fc9176628384ff0add17462fa82928b270c0414943c9830601e41e486cd0b5a03e22c4c17f029113a601990b289cf0f845af44e1854e34b2233c75308cd131e4db820c88df15a42ea437f9bca37841bf8ddc889715842b385168853142c281856a871b065465d8dd3054633da1acc50509fa15aa13fc34b01fe0e3413dc639059d06de35f831083173c442e9406d884a0d241a5834d17f609ec0368bf50896181c608818b0492306417b82bf155d062e5ef806d0c0e30445fd844b084a0d2c1a682bf052e2a72036cc51069a0d247f58c3306b209ec1158bfb084a062c122860718322f7c0378c1103ae148414e81990e261c7439781b7074e0e946228c39015e2ed40168429187e17a403641b784f609145ef818b1832181c608829d04563144290806f069a0d247f58c33074e0e946228c39028602bc5da802d085230fc0db831d12ed09ee7fb8c5117f60d241a5834d17ea112c1188a37146a09fc5198b0d04f6304213fc27f18320d2c1a68a35069228dc5e4846f182209ec519446f8d860d2435d834b069a3fec7fe8c3f18ae0cfc19e841b0d2e12e451e427f869a0d2451b86c30d760c5c18f82f7148e30447fe869881db007c00780ec80db02f4036827e889710941278bf487f71bac2eb43c18caa3d0a07ec59f01f90e4e1f08a7c870b135426b812286cf00dc7f0435b87c21382172c0bb083617841fd41b98372066a0c0c11b030212ac0a442578ae604640a4803704ad0b6e3be8776833b186c3098516830f0d342d786d0829b05dc7a240d5899a132c267814d030e03545b38453125a0bd45b941238a760dd206ad0c5030e053406a84cf099a048c2298655167e0b6c61283848247061c25484a70339047e091811e84ef00c485c4187830e053426484cf1a6213345b48b17125e2c9416c8af4830f13240a684cf099a2da406a892f030e2ddc22f87bd05ca2c920c3c4c9029a133c5a080d50caa0b6a0a6d0c501aa10b40a680d50ca6139c22f41518e1e0f2a0a6c0d5218a10b406a814d04ee061c26481510b4a0d6a198c0d715f905462f884c7099242b41a5842517520afc595414da18a053413b818701aa13241e78151066210b444783670ff617941ca85170c7e0f041c94367899209dc0c380d5218a10b41e78525122e0d6a198c36106be0d742744151a18a09dc0c380d5099613242168b7e829b09dc0c380d50996)) (q (ReplayFast.packedGroup 6 0x543e147f5802a3b2a3f9c0151d691fb600a8e928fd7005475847e9802a397a3efc0151cc118a600a8628805300540144517802a145a270c0151cfa160c0ce42e389c2347216bc2d70fc60bb442942d785c60b5c3ef47e782c6250a3f2c5030a1615ba26fc17709bd1f862ce89768faf1f5c4014757866e1d5a14fc317053d0f261f483c88fbb199c70047db8a4a2b1a297c0770a5d1cd628a87348b27032c2c947d990021722013c077004d035606a8c3a8f8f005412685c91e411ebe8238f5c8ea33e341d1452f8a5e298a39ac63d0f8d194e8198d46885717bc437435b8a82357a127c3ab1a0a0774638420b831a06440f4cfb91a49039e24b85de804317240c887d901ce1f6c105865303d206340c8824b0ca61ebc2888021073a1b6c3ec85c9031e0644410882d0722360c6b2824f1b45082e3a887af011a20d43ee87d9041620c439a87410f1a05f4329835b092a1214412882d1e9a10aa105c7510f5e023441a87dd04161f6432980210a220ec41f4839d173e36a2105c0e70fb217240c887e1041636023f0c6530f5e12dc241808d0fb220d441887dd07c2177a215c7af0ca614540128d710962046c77c869f085616223edc7751ef9039e3d781930322194c78b87e101ce0f3c1d887da81cf17240c981910ca63c5c3f0888304de1f643d780210a221f9444083b1096e0fa41ce887d0db62e7c073887e8fcb17240c981910ca63c5c3f0888304de16743d787d902fa154c2c8808d10351f860c981910ca63c5c3ec87af0b920084288882303d20234440839d0fc2206c36d826910fe12142ef47e191020f4c43e47dd84de17223edc88307c222023ecc7d9032606443298f171902206c19188568fb306340c8831b0632092c40a46af9e321abc43d47d784da17223eac26f0c251ebe6408f608eeb09a42e446538ca61d462e4818d032209a46b946af85be0b843fb46539902064c0c787d70ca6244416f88188ca7320440a8515032606342818cbc8c77064c0c789108b93118c2e442f79b360bdc6bc4635a1420cf2317cd35053232fa30dc5910b1a20ea232c18d0a06063c28581fd0ad90b6e16d84648c270f847a945c98fb60ba441f4467824a119a2a4c0150696041c32182cf17de01d466043b386ca1d643ba83b30d5e4122289c5b11741143e21e8bc08a13160c5d3450181363fe2273c64d0ca61b42246c6350a9112266d890671b69121e00a866d0ce2362a233c193032219cc18a4439890211ec33384c487e70fcc1938325134d0fce581832d13090f16083864308750d8664d83831bc90d7e00a86130c363a7a1aec5910aa50d4e3758d6e804f091c18240238c5e10e200ac02700461fe41ae83c5002a15a469580af1f4100561a980af004600543fa802706ba0d7c55587e907b236c21a9c02700460d747dd87f906c219542a580150fea274c3708027079e17241a987af07e61e346ca87f287e7009c00a87f908aa13943f58db5082e36ea1e2c0150faa0b9c3f04361804e008c1ae8fa086a7009c1b08db281cf16742338f54804f005401380e70faa09b43ee40e7804e0054073909b0faa09d43fa40e7804e20141a983510046005428985010a1e14241ae83610faa1fa43f981ef03da0b741eb87510fca0d940734027804e00543ec827304d21fd43ee8f1f03761f9416a87e0804f0d4c1a88023002a1fe428985010a1e14241ae83610fc2009c16a87dd0fca09bc10687f50fda39742b487e90ebe3acc3f943898dd615a46b7414f848a081a073c20d0fd9009e00a87f90a26009c3f082d50fca06ec49f891080471f9c00ac14f091a1fe422980150046144c0138291090e24440d882f105d22024431885b10ba06ec4208093071221b41378e8101ce3a921c4c7f906ba0fb42b48c22829f144c011802705221fe4243891106ba0d84106817905e20ba4404886910b206ec371884109ce0d741af826f029e0f3c1ed8aab10b9053e0a78ecf102e0c7404687fe829f09cc1f9401d8dd615a432c401585d20b7c011801d002a01ac31d848903fe0e241e28843029e2152421c1790ff20074284835d06c2074c10686391122226c273c35d10b621b44348863108239743af885c878b0e2431d82e91d6621b21c4c63b002a007403580230ff20b7c174848903fe01641e28453091a16d442d885510c6217451e81bb07b20e24420448983ea12221e2c63b002a007403587f905d205e416f802306ba0d840ff885b10aa21a442c84e7041a18e40dd8891108221e413783c48c77005400e806b05d20b7c01181f90911139e1ae835f079e0f641f18aab111912263fc8513004e0a44488885487e70c6c76743c5863e3b3a1d5c1d918f5053e3fc8513004e06ec148891080470b7c011814e8123139c271402381220ba4178817906c20d7c335835d041a2194431880901f60eac496870b144e0f14246884110da1664434826f090a122448a87ff004621e21d5c35d06c2083443187f90c72140400a885d07e606ec4c68f7f042621b473281ff03fa152c02c885b06ca3a041ec83aa87e721741ae8361041a218c0bc884107e621a4371875f10b5139e3c2875912d50fce42e835d06c2083442d83f306ba0d84106886310ba0d943fc86ed09a20d7c33588650a1e14243348e410b660e441e883ed1c4d0fce42d886306c20d7c33583650ff221941ae835f08aa) (ReplayFast.packedGroup 6 0x30a2480c90105be2b423f1c2e90fc50fee11290b1044a2a2428283fb0ad9213e0ed81e11a1107a609781e8901b0aec67145f58bea0a3a00dc0190036005c2ae884e87b70f6c49f83d9101924fe1ed8af707c62bd21d0c581074111de23b87e6890f0d242438218927b0abc14b8cdc87b72bbc57383db15d924b6090811d00511b2e3658f0e924336c448bcd771b7124567d28fba91e70fac73d40d181fe0342235d025061d0a9e0bf86b8853b0a741538cb885f3087409082f904c51126224846b08da229610c800b20ed0136028804d02dd226e0b08eb71caa16a41e5439387aa0e4a44ac4331fcd00ce0198384912733c4677841719ed220e441908114e5220e2c890a48c3f0e741cd858108f917b6058867e82d302b4053816902dd17ae30f88830bd617b42e685cf0431220e83c861e90bb396c4ef82e10481002e005885c8a7f002c29f42db80160b6a2adc00b0ab5138600584e089cf002c273487f80163f6243ac00b1125191e0058646802b002c00a4871801621d2437c00b1ce5174600585d0830f002c0c3427f801609fa432c00b17f1215600590869003002c59a45f3801617ca3fac00b21591eee00588f28ef7002c66c46d180163902367c00b1f8d1b2e0058c5e8d8f002c7b646c180162a7a2fac00b0be91ae60058ebc8cff002c40040c980160322324c00b10e1011600580448bb7002c3dd44d780163bf20e5c00b0395135600587f489a3002c73e448d80163a6a1f8c00b1ce90e1600585da86d7002c736421980161b420b7c00b02dd073e630820f192905b600585f31a2105a600581370bb50596005885d06f105762f8836a828b01240fc8f7280af141c27f856c80173b0461b8c5500160e9461e400b815e2ee40a2800b09a2135401681e700ae406c20a845d0c8a316c29188651fad05165f18bb9028a07b45ff414580ae1b1c35c8f670cb20e140ae814509aa135c46088bd11760d94618415da0361dec624842f1772042c5e6414580ae1b1c0ae801d0289057602b800b02d21b1c1208ee305a207dc627864918b505160b684d102ba135c848405789a2135402b845681cb09145d384fd1da9015e3bd842d189100ee0068ae2801700ec00581690d8e0394167805681cb00ec0a2800b0a4e1b3c36586c102da1ae4072885503ee3aec0d6800d0022073c7c18ff081cb00ec00581690d8e0b4402bc6551cb100ee0a2800b0a4e03940d883f1091a086414d82ad1db600ec363816905a230740c686c102ca015c6074219828a002c293848d00760fc4363816901ca06c41688c1d031a1b040b28edb18560a5460b805781862c34189821900520e1402b44d385aa22e225fc0390359123662d82b317990fc60a2800b0487149c76a40e5828a002c29380e501ee21cc0fb8bf105662efa072c14500161dec62483f105660a6c1568243111a2f9c0728be88487149c365816d177e2f1c0fb853d048606b4131800d039d0fc60a2800b0a4e1b2c0b68bf1111a07dc29e8bd7035a0aac0068c2b181a073a005c1450cfe0acc1f8800b18b50fc61f886c70d7219640b481b105a239621f8c1450cfe0a64155852903621dec62484d109a610b41f8848d204e303a246c77b189210b429486c702d20b440c686cb0d8205942f890a7051e0a3434a8011062639940d6821b0b7e081480a848c87e31dec62483f10c4a17c460741458ef6312426884d3097e22544378be5055a2f740a28ac490df12fc44a82b1055230ac3bd8c49028a2e7225fc4bf0ef63124005842d10dd12fe43f88830ef6312444a869509a2134c2168147097d225644a8be505662ef244ac2af05622f5a43fc6c702d206c4168877b189213442698895085e21fc15882a9206e30aa43fc89510fe1dec6248bdb01863f9a44ac77b1892395c8088ba517b60a545ee488d8a4e07dc762488391060abc1548bc691072ef41558bdc910314f449e487f85360a5c5f2487d85ce21ee17488ba90f314f42b6486f8caa3c1a436c26f0aa521a60be885890cb17842f18c43189630523bdcec118aa0e9c61b472f8d8a3f0a306c34909a21ba433482da82270cb418f88a481eb044c1e9877b0f0a03d22bccd131e66073a004c5e30a3e19f42bc860d0f661c8c397800890c7125c2478b0a8fc70b543f1486199aa33241528cb480af05a40b680568c4f1494313485d80a6336a42dc6df1eb5216613985528b0b020c2c2822490af0e7c2c0869c86bb166c139835c90ab06c477e853d00150a9e6a082a71a5d028e051802890a70ca42ef4851a0ea39ac698484f8ac6121c1e18126909b199c34c484980ea28e2423c5e71a622c5a3bbc6c50d6e19622adc5170f7615aa2acc497122914fe29e818f0a4a194473e90ad0b06145a279c55b09e6156216dc53f2111008e16d8022802b00543bb45bf802a16fa422c015122d1aa600a86a889d30054274444b802a112a0cec015033909de00a8276878700541e1457b802a15ea0c5c0150315047e00a811e908700547e24841802a3f0241fc0151f79038600a80e08e530054394483d802a425241dc0151f31209600a8e76904700546c7481b802a341a08bc015022d100600a84009033005469947fb802a1fea40bc0151079205600a8dde9013005452d4805802a3eaa401c0151d3d200600a8e9c8fff005477247b1802a1ec23fcc0151f251fde00a8f108f87))))) (q (q (q (ReplayFast.packedGroup 6 0x2e9c58584fb169a1a4a43bc6bb06921b0c43b4b4da13a072a349cac3045e00d48558ad3007208ac73284fd174e2c2c27f84fb02b63e940bf869295a700d48558ac30072063401a822f0456408c19f83471cca04640bf808509f613f45d38b0b1f4a002c054884106f52b0e01a820713b52af626b877a84d309cc1348abc945b035c504c27316f51a4e19e812b051e428211dcac3047631ba346c68d0d25072e05880a902dd01ae1399096806b00d4504806b049a1724117822b1e963cbc35b86bf000a072c3ff8ad3108528260358ee700d600d48518f2f00d609546988b0a90a318f410c4843867e0a1423547ad802e210a3b7c00d0f8111660058376843f02245a2420f898a1304210866a80d701ac11580350baa02bc6b786eb049a172478f8dc101622d341078557141101ae01a821f02fe0d34117813901121164022806a88b301dc1158035043e022412685c902fe0d3404c822f027205bc3ef845915f209940028ebb2146376c2ab445980ee08ac01a821f011209342e4817f069a0264117813902de1fa45a6820f1aa509c62c88fb6843f2e6c115822f004e3c3c5ce821f15a62e5a10fcb9b04563c3c5ce822f004e00d404c834d0f1e1eb410f80b1067a0bfc1818e8502de0b2410c86e908b9087e5cd822b1e1e01dc0478039006200dc5ce8035049a17241178c271d92214417f821f1d0a09c410782cf0ede18f422c861d14592146115803500ee023c0188b8d0f5a3ba44284b9d845e009c115803501320d345ce86e5168e2b4c1324b9d806a1ed25cdc22b068e08ba5cbc6e50da12b4e2d78ad2971b308c8514b0182562a12516cc5d07c228b2138c27116012e0e2d3824d0b920d34375883d04312d7e0c1845c968f135c0e8496b92d61074712823b1aa125ae4b58b831c792d063368516908700344214389884e10d421f845c806b00d41c48f87006903d624b80f4961732241188b74806b00d44c68b5e95a709342e4878f0b56089e2df8776826b3dbc18a86710a2d00d65a0822f045604d401a8339034b2e3476d4035826a08ac5a08099006a09342e4834d045e0cf410f8227034a08140df81bb04b62bd4771422784562d04732822b000a1cb209ac22b1682026409a8035806a07d45698e64826b0264117822b068e05fc19f821d043e2d0412685c9069a00e45a39019028e0504113870f037a00a40648435178204d45858893021632925c5c0c91df11a4e349821896172c2c5ba859504e62e2a09ac1351e9e2dd2596c93705be2cb23e0c2db06f119066798c67070633a231ec6410c7a145a223c43f088e05bc1818345024e3ba425684788e571cac3e04b958b0208625a0cb4103fd2e4e37684f0972308ac3c78f8f0e1d2e3e034808e8aaf155c11d8b74971b13f41ab4b83883a38725b7c70f0d7e1b140338069013209342e4834d20be02b43148823019217f25b6c44708b9089e12685c9069a089c3ef830302dd06ae01a81ab000a1c3a569c00504c908be569822b045e3b5a5aacde119360e046ee4b4183762d7a11ece8508b908be1158ad31daa13f45a08ba716da08bc11e8d8c968308ac5698ed5000a3c8c1a6852709fa13ec01c80210e1e3d2c04c81f5037606f41ab8029023a2dbc5a08b551d8e174c09580b10fe639244e9816e96833cec1b080b116812d561158ad31daa13f40028f4b06ae047404c834d0a4e3f345aa8b83016205bc0638b3f06212e0e3a98b8195de0ba44934b6f95a600e4010822b1daa0014791870f037a00a40fa852716de3f445b18b8096df08f41158ad31daa13f40028f4b06ae047404c8f23069a149c01c802116ea41fc3ef816f016205fc79e8b6e970308ac5698ed509fa00147a583570e1e06ec7e68fd10cd21a643728b5482b7056c0b580b496ff02d40b58fa496fb2c5c22e4b7b84d225f25bcc6bb0d9a174a5bbc7df1bb52dd67108e3319512dce7508f5696e320f432c436186c237725b7ce671a62308a26fc10f09bd2db66c082311bcd2dae217819696d301dc0f24b678eee3f0a5b2c6390cb12d8e37385d3000a1e3c3fb86110eed2d7e139873696bb01e41ce808f0a0a3adc5a94b59898213141e18e0896ab09cc5ea4439887212f25a9c1b1084a05bc3f4877a969f1b9434c4b4d807202640d884251d7613ec27e80051e463d2c0478227168a014435c4b47800a3b525a2c1d1107e1fa40b748438032210a5a0d09d02dd2cfe35e86b30cb12cd609f813b02dd2cc604c834d011204642b986b90f6201343ef89d2964f26a465f405f8706017a44bc04b1a62225a592c3290656259a58ec6bf004200c405680671036208c1884b0d821205ba585c27316912c16024875a95fb0d3412d853d15f90a261448516960309cc4f6480d901a37c257ec56b15eb20f426a4aeb888a0dda571c6b91e1d2b4e1a78d39069e08ec6f34ad185663502563ce8706252abe26b81d295571ae404742e3818600a2151c2a305c52a7e7f8828d01fe25da54bc7eb0d2d209e4138a5894b70abc1598d2c87430f0c1d04a3d919e232c46988d501fa236251cc9df05a1289e3ef844c93df086c2c349df8d6a1b142eb49d3818e04224d4c2af056635722e1c26f0b8525de54e82d10a7215aa151c2bb054525ae11d82311a3125966918dbc9287349c6bd82351b8d1b26228844d0d6a1af436286c90bae215249fc523005e) (q (ReplayFast.packedGroup 6 0x38607080390456088c357820120fa2de40e590190dce174c0f881471dce081419e8e4d214108063c780e181c2175435780e104020fac69880b107da088c773822b08ba117c4149035108306c4212818f010a04e404487df039520a637385d3103e2904841835a903f1ef41e281f08f83001447985d70b423aac49045cf800a35d2070c6af01c2309c39281fd0362109411586cb0d5e07f42af82231dce074c0708c27036210946f4856504563a1c2bd845d1096116c3fb881f108515ee2af85650c863a142bd83471d0a0214044802905060cfa2bdc6e70bb623cc3e0882881c31abc0fe8de90abe15941118ee704560fac1f680a9016217342e7845d0af60384042813901122d4a2bdc1b1084a08642bd86430b0e2abc0068b5c8d5f08ac05786af1cf21752357d06d04463b9c0a280a7015e02b40348067000a08ac3578fbf028e1f6679f89208d5f07a4115845d162e1abc3ec85a511e601cc35d87f3011d1f6648e82df05ea2c841e88b288e5707e483642239f52088a164c5db067d088e0c8822b0446175403b8ba71fc641b405880a90a0a0c0c103820500722d4a134c0ad0e55088e3c7822b05923f8c17f83031fee157c2b281fd04461ad437385cf068e309c0bf82cf04d10b2603481911fee298c03b8fe3015a029c4258b6308b9088e111819114c63f8c18185d7168202c40e582c910ed1e3e2b2822b1da91dd659389a9056234022b7cdf31ed233b2202cca50702380c674841b1bf908ee17f828d0a1a0d5a070c5650abe1af4070823a845f09a40fe417b85a21ed2097c5171ede201201ac405098100160bd8099069a04bc11587d9006a08bc2b7817f010a04e4044877504ca3c7c00247758a7a01345a2456f82f602641a6812f045600d4117856f0ae200141328a6d1e9500160028a3e8adf0d347738f1f0b4e009c03b853d1e1e07441fd85cf04321b4416490b120de072a1fdcac31d1905ee115822f02f60504580417b825e08bc1fd813902fe3bd41158035025e03dc117806f0ade2e9c0bd90b08adf08ac01a80f7173a01143ba43fb84563c3c0978ef513b61f6401a8775174e3f8c53183fb0a0a13f42e78b410c9e15ba3bac22b006a03dc3ad8b9c87f704bc115803500ee2e9c27e83fa8e57029c1b586288c072aa456b8af701fa2c1a223c6031142037447243f18a4a1a2c42a43cd89fa0fc21a2c52710e509ce79a8edb03f909a629e877a84772d041a24197806e2122097c4470eea00d4115812f03f2065c38780050ffe1f6c5b74197825e02bc01a822b1cf2111c1178a5f21562b2c32b817b03d20f74420845520e209a40a38a09032e1e3a0bdcff7175504be2238035045e08ac097834d02f6159c32a8edb03fa0f3439583ef0e221154536823b174a042c4b58273126d29b601380771b9221ba395c34d04aa16c4013886e879b00d40fe81bb069a111c3ba822f045641147648b9b0b62096c53681e882f72e44097c447006a08bc1158a5f079a2b2c097845503fa06c42128bab175208ea097c447006a2b2c85583cd14be08bc115884107ba07f40d88425175608ec097810b01520fbc39580370282356c0bd4bab804e298c4374ba982162e963958141032d2b2e2238aca8f132e9c0f443cd806a08bc1c5c5271db505ee855884107ba05ec117822b20fa0c5c504808f093201e426e87890f0e1d3c383813307160f3435f908a871742ac01a854b06c6042c1c54b9f84b607f25cec23b02161caa274c4e900de03225cdc5670c9e158426a886f06862db6336867108951e3e06c872a8d9307c426a4447806a15a41178447028e3efc22e8b9b028201bc042808902fe1b2403380a70eea1fca364c0350ad208bc22381471f7e117c22e8b9b028201bc09c8085011205fc115878f0aca157c28081650d92173c0e58b6d08821f7c10c84350a2a1a2c31046c988be117401a822b184e1b2c3648ea10eea00a2223c22b006a15a43c7884b08ba00d42b4822b0f1e212c22f812b1ec215942af822f067a0d245ce85cf07d602c4054844716821af45b6857b0b0e072c0928eb896830d2410c848d1681111e0138077088e08625cec22b006a15a43c7822f1586175a5cdc22f006a159476d4b8d8cda0c52035c6bd00d508b622e86431dc500d6116906d00692dee1f6845d162e3b8a420c273213118f6042884080d7161c31e4035806a297c174806a96c7206c3ef816e8ce719cc85446538ca635325a6c801011d2c2e08e816f018e0c522f9c7f70b421afc75d8e65040a00340078a41044a210a2abc5f31df108c66988204845b08c45bc85d5045a05fc01a822f0456021404481390396155c0c68edb1dae1fa427d877b0409155e118822d02fe0214044822f027217545bc81cb040e140401a822b0fb234545bb8556845b2c2c115822f04622b4c0028ebb0baa00d45318f0f20ee08b468a4b0b846208bc1158347040e06345b14ad38ba62b0e37383468efb26943be8936945b1fd476c4877804e0c0c55e4693839620040934231845e2b0c01c822b20fa1a4c1a58ac30072063401a90ab045608c40e58103020e1fa403b8b0b20120dea118c69306962b0c01c8ad3006a42ac117822b184601ac73284fb09fa3e945d3817f1b120cf452f8231214231945168cf48d2708bc5618039045641f4115822f15a62b0c80c8035215600e443b8e6509fa) (ReplayFast.packedGroup 6 0xf44540409180020f5c55883eb0d5e221c79488cb12ea235404886dd02fa0d8a1f5c00107ae221c357834b0ebe1c2c72e83eb0b0a14ec3df8fa5184e1c940bf86cb1ec20dec58b90751cf61acc2bd8ac709be23a417a8a9b13b625cc24b8f7714d11efe0a28b170b951d7e1eb80010fa617541e783eb07da34c43578f29012302443df875e910f221c17a8a7507ba2a4a443c8d307ba237226fc8dd12d6137a3e9c3d70baa0fb45be86af87ae00044ee43d7834e000437586af031e221c2b4853d1dda158c4e790750c72326472e89c107ae0fb42e689c901eb1b445a083c3137a03d44e343d7834e000483a8e5d138226fc0c785d71a261f4c28c87f702fe272414283d702a63c52443c6af036210940c786eb110e17541f583ed1a623ecc7e1884516ce16840ce845711623a14083820d108e17c44db8125214e081c468c0b3015605ba458c97f1482113402485ef214e081a357c1a700021abc2b488768d5f221c0ff86af0409221e0d3800110ef3b74459484f83621094024872500991f4e0c1909b1a2614f42ea47c993422972151c0d305450d8e1b187c8862b346c145412f825e064c18a43ab83c20eaa040c0810735076642781d88d5b108421780d08af30214044802885930e9465041a7800221dc0d3855d0ac6221c31c86eb0af2173436887d3031e2d0435682c91dcd1ab644381a70af217343e986eb03aa157431c8563031e2d041a58f7300321ab23e9c5790dd6221c47983ed00023c7c58b89808edf07846aa46ad90ca32622bcc6eb03aa069c2ae8e8d0af2221c3568c2715391ab60ea88870dd6175c74686391e8e417479880311075069e44386eb069600042ea83eb0fa61ab477f81a718da34c445841a783aa069c3b788b0854f0d1c153833e91633e8445847d386a61bac0ea87d31e62174a3e9c1d50fa6077a26fc8e311a2137c44f49f9871a29424f9c1050c79221e00089f28a033974443850093e70bc416e88ce93cb0f742ef49db92e60cb454d49a9863a2eea4d0c32d12d1024646588dd11aa236c371817d01212606178875f8ebe23724bac49711c51b7636e86d7153525ae471832d113d1d7e0be86e311b2232c469875f11a92596193832512e922c617888d28c6b18d41a348a18702350a43bc2f305e22382415c82b116521ce1ca870a89af109426b485d9936042c670485586460cac4c7484d890a12644b04849916e210e17a82408bcb125c2f2484186360ca44c04829862604742fa830e85a70d2c3f4802902de032c16943e5823e0f923e0c8c305be27e23cfc2df13e91e3e0228b0c8d83126424a895c8c8f288424889628bcb128c4b143e793c227944f589d107ce27a2279c2e705e60902243cf0513c911c64118029019220520eccd2503b23582070c34902dd000600080e10ba90fee01085bf0d310f1601b86ce860700b456e42d9878a1172070c0e10dd600043e0423f80f211c41cd40e1847e08ac07082d8847f0384858822b01ee00045d38f1f160a41141fd8005047d017e2c182188003038411583eb07da017c3758001060613cc2e985a31dae02c4057834b079e001411585f31ae6343c6be848712ca0e0c6308f15140916d657689a1154113ce181805f0dd608ac03b8d6f1512174a16cc0f70b9d000602f86eb0c8a0fac0708005045616d405780b11dae0c0c5bc8d6f0ba6168c5318d0d0be635f46b98c6d090e25941c189e313e613cc3cf86ff05b20002181c0e104563b5c2e7822b00be17341814487a0ee420c0b243038c9e1bac0c88ff7090e21bc164c58306ad08f678a8a2a844b002c575816e8403213426241f3916e0bac463405f81c208ac76b80af00be17cc773823d015202c41f683eb01c2191c0028d73045608040f9885c80bf08f405780e100be1e3a10fc3290bc9017e7d9822b044a01dc0c88b79015202c407080050b6a073c164805f043e0c0c59280890fd21ae2181cfb30dce1b046b78a88843f01dc0c880e104563f8c1ab8fcb038e07142ed821f16490b2603b819116f23ecc164830305fe072c16687e91b92022456942c985920d5a3c7c1cf10b908f61f683eb01c208f43da8647846a00146b9845d020e3a144238301039508f607090b1015202c41f6822b1fee2e9c1ab8f1f0f1e191c11e478f8a7a42bc8278ae28be70014643422580ee064405480b107d6370442a8225001a14141bc45cf800a173c6dc4235800a2fcc603823517b108c67428ee2826f044c45840e18be6038411588490ba9038607085f310520fac09b80af0ad200143c782311f411e3e77f8842826f17cc1f5882901c20084002822b1082370401c80a901621e3c5bc8eff10aa410476a8fcd09f60de41ba8165087a3c3c09b88ed1e6e10d4533485580ee3f8c5bb8aaa9093159476a4841908217cc41480e1000a1e3c77f8fa1108708ac7e68f0d1fa11e3e3c785f2908317cc0fa8b7a905303840028d9e80bf347c6d38c8d1b421474016805e8be70014070823f9b3e00146dc823f1a4111ae2b4906c8467001469282331af10386235822b01c220a40c686eb0ad23f0c6b7884516ce168429485bf0be520a623580e10ad208ac357d02b16cd11ae070856920da081a111c6370211080677f82010d6e1b9c569833f0d72393423542018362109455790831579038610085d50402038411586af07da08141a3884108b9))) (q (q (ReplayFast.packedGroup 6 0x6c0c183ed028a02d442585a10e66426c128801b109605140c183ed13be14dc84d8d130f6a309c16841458036212c2d083ed0dde23cc84d8eab04a2006c1f681832136051400081ad014e021c04589df0fca1ed484682d284fb102c22d41ad8002006c4258c1d0d9a060c0458087014e208c03380450bb206b468185930805007613e8327065a262200dc3ab003a18e400d80010116021c0914287850e0ba417388c2850f241417889ea833b0a2443e82f111f5048e1678a7b0fd1006e09183ab0dd600741a586390002023405480870326022c3f480b102de032c3fc801b0ba6168477f8845033a09241fd8630833b11ac065819c80371bac2e6801b043106767f88776824706742ea8123050b00e43cb41238002064c00e83ab0dd6175c2ea85630fee0a1c2f88285108a16844bd909f1d0e23cc0ce808d1d561d14542824b062e0d04694848308e21c9424084bd08a2048c239877507ce16d46a381e11f7511ce48e86b105d20f9a238c1ad003911ae1808403860e092a1ebc4191c310eae0ce81f389e6212417481f2835b0004043819301161fa41a580af035a28e21c8c34f1f410c5650d82f5117d06b60c980ad014e01240d6816e85af28a417a88c2851321f44f1427d93660c9458a425187fe2482113c45d1d4208320cec01d0002022c043819d015e1cac4ef81dd94f620ea0cec01d03ba15a40ce41dd8002022c0438de90fd20d2c2ea82051f66072c0e082cf035b032c3fc419d8abe37a400e80010116021c39a85650a2e02341a5845d08be3a1458b8643207207042ad87f90c42100c1418435108e21cc260418b85d60ba449c40f585d224a200ec01d1dc501ee00b8eee803b01ec375856901ea35bc03d80010ad22f0c397801d0dd602342358205040e06c41248245034610947e1846f1dfe21140c585a11f3629044bf80b1033a17bc76f80190d26131423c416d82da241416a891282db0b7c1748ad482cb2b3416a82e91219024616f8b2a80f71ed403d81dd0aba158c0b6809105ae18b2048c07b03ba195400086e70e521a5c0b285630aba022c0d6808d0c9e3bb44798f2500de176c26a8eab0b9a024438a87c10d0e1dd20b2c00100f607742b1808d0caa06cc327816483bb1b9c6b785d30b42168c6868227031a077c316416d869a118c2d386af15e9059637388f3015a02bc05380651d0e07c418a905d08e61fda03dc07b0f6904de0108289062504ce065816e80f7000404683910dd615742b1807b069a169c78f86af0bae42bc82784a7170501ee1c880010dd6022c043808d11e609441e785cd016202a403d81370aba1bac327856300422d0436a8655026504de1c8807b04a202a405885cd079e1bac47980010116021c04683170caa193c2b1855d0267044c36181650c5a09f436187c111561bac23883c307ae26bc0b6845709ba10d43c380d30e0e04cc36e411380da21ba03dc2510722173403d86eb11e63bb400085630aba02340ee864f10de09f41d58021168211c451a82f1022604da1ebc4510fbe069c22643ab849209f41d582d708e2415a0eec42503ba076c5d941658aba1bac0918eef02ca18dc00d87e684a301ec3928001010e1bac47985d717423a1c046825108fe0f5c3e089af0d0e38321ebc001010e1bac47985d7174201ec1c88eed0ac6022c0d68091875607643b38c7c80f71bac1c880010ac6022c04380ad015e029c2eb86cd0122008432a83d7008e01146b486cb0f820f7460e824b00f60c1c72887148d970e4437588f31dda307436540918dd623cc1c88eed00020924365862d0722158c77686eb11e602bc2eb80010492021c04580ad014e1b3432a86cb062e2e84743808d0fee0f5c0228d690f8204341ee809108a213147a48e0c81231f0422b809113b21b7644e82df12a91b2e05781d90d630bc448e46af8002085c77345fb8f3e22fa246c2f105ba243a1c8c7b50d5e00842fd906d0002023437585d51f6621142e98659091a06747cd8391098a073c38a8a350552415a357c7b50bf641b40008249039e175405480b1079e3bfc7d98247062e023477883490dd619642e9848d0b463434716862d033a1abc45287c1021a1b044ec889d05d2254a357c19d0ff226b408284568c633ecc37588450cb206742f890a68c5b201c16a880a8bf71ed400086eb1f66174c6b786590b420234045874506823f24125413785e204dc48d459f893e128c5c3457b823a1fe226fc28b1baa0a32238cb5908e21f9a253c01b0395124e1e185fc88e7205c22b84bd1baa1c32144c21b05120c42238c47309810f5e36684708723091476f90a686c7387c70a889286a7260c1968af284a3302c26041a7819221d209bc31d026d02462418ab3135d00060008cf90122069c000887701eb15a45e186e716f23ecc4228b670bb616fa048c0911e3e069c00080f513ba06ec4e640f58122426c2d38463034e000437582510ad2158c2ae88b3139e272447982df138226ec31c80f484a30d4c048c75f07ae000404883ed1f7e060c3778e7b0d5e0fac26f863108b6129c1b1825102f20bd45228a81151625cc3798a8e84a31b7447088e31196235446c889f11b609442cf862d0cba0e44358849286c70d8c17a8d8489bf0d2c377818307da2c5c3218e85089e08340c7853d1a2626dc2fd856507861fdc10c43eb9dde41547c4436394ea) (ReplayFast.packedGroup 6 0x21fa0efc3131052058469f85d681c3038414741db83b6077c6ae82b9197d1bae2c08eaa8dcf090417a88fc8dbb278418e89528d9732ac70183831c4512061e1848085c30b8417582d5165d0b8612082e1159d1ac635882b30536335a358cce70532373a357cba705f11aa63f586988d0f228463b466181862192325c54305b918c649c82eb11fd18862298376897700144ee43538c423dd2130c4a1097503d666380f50481020e041826084cf099c1a943579e6a3b5202fcff700be0d5a310c32b064627c230ac62105d21852316c6690679189e21784c48c43090417a89048c2b0bac4a3460f880e378a304cf15139117fe30a861d0a2d17ee48882dc862b41cc18a45ed971a091c18845db83c207b463c44d38ce6130216ec2dd09a61c52093c019024d17666fa89ca8a8734c42a145d782660a3a270c19109c111be725846f1b55138627085308b67086436385b2834f069c0b745cd9a4a079c648424f8ede093a2e2c6c70a2d150e58b83751bb6150c1684127802e049c026459f99323bb227ac60f09ea18222bec0051da1134e17484d285bb0b9c17882dd11ed156e0268f728a63194432584d50fea189a297c0050b1e1712253c0991a7911be1588d1e863f04cc14842b78afa0b9c2ad429f885a131214ec42f20e1099e1938325133d011e023837a847f0f8424b8b6083bf0adc6f741db901a34ea0ebc31f065a0c7459c4081823e02020b4c29f0539011e13382da808b01b43ad8047006205a402241b987ba0f7c59941ab87ba412a025c3dd162101160f980ad0eb60114053800103ae114c22a804b00ae19545c58c1d006240bc3ad8047153a02b405786ed09e204ec22a8001035606742e68737198a0f7c0ed87750b3d06ae79b846e809702b43ad804503ae02bc0f9804b000200c481781b903be08fc0d58249069e0dfa11fc001006240bc0d589d5048a3cba0efc0ad015e1bb4278875b0096029c0ec823f124106e6056875b008a075c05781f30dda13c4023804b007a029c0008031205e2a740ef8d691a56194c00284a703b213746768e0f1ace00bc28e853104de06e20ecc3c7074616a437e41d783e61d6c023804b015e00c481785d703ae195454e8c1d000235a429785d903b114be2ec87750e29075e2eb852f011a02bc0008031205e075c1228f2f04da27541f6880f07ba33b42c9c0d708ed075e2eb81f30eb6011c02580af000200c481785930ca6075c54e84a707be33b415787148bb3411c1ee8e91101d164e0008031205e075c2c945d783e61d6c02380af000200c48178a9d1ad236c41ef87368a5f0004056875b008a012c05780311e8e14bc476808f113612222e9c11f0901004e01081410025173654e846e85a718e4169414b8002052c097870e826b047409a413d827a04e40b745b5869604cc58d406b8d8a01aa2d3c4fb1e55168e1488d3f10c91686303813284db27ec13a826d11e10f4e1e98a7e8267031c09943d788aa07ca1b1c363112610741eb459f916e19844a9459390f62bbc13a89e288ef146441b41a788ee069a2c5c2f111fd15f646682f11371038606580c701c20a321cfc563073d15be4d289368a3309d428c45698dca19622b2c91f15d2035c4cb45638afa2e522afc12f1e96052a2aeca5b196a0ac466a455b85d222ca297c12f0f5a052a28cc26d155114063688b4689e7185c26a42a38546218226ec3df07a2283a26bc6e516e112a61a5885084c3098423c43ed87da09d44a843078ade382c20b8e1285270c1c6168292838f085c0e344a7808e012454e81df1ab1123628284fd0ad911fe78489d6835706ac0a544798e3e12847f544738d8a11c635f85fd0ff50b6627282d888df12342fd446b88c61f5a18fc991063e269a205c7fb079509963ff826487db2544136897c838f071c28b43e7800a250a1aec0a90bd90a861ea835c80130a84004435f88c60d7a1e0c0051af90eae2c8906082a70d440a94399864625921a8c323108108ee123823a834b091c0d2420b800a082a088c00502210bee27e86a885f300146b94289800a1e4a13cc4631005095e23187c2813b027417c42518dd2162a0bdc1b109ad051619c8256826f12642ff412f800a1462032cf490b3e268a00dc11d026d000600d83ed025e01947df86ef11e612a41cc909b04a2006c0c183ed028a02d4000812f00ca426c2ea85370782022c3cb8d130dde23cc04b8eef184e16847df84a90732277c25984b71e4a0b440bd85631ad209e44bd872105121c5213ccd6906a21c543ba840507a228320bdc01b025e0fb42ea89df028a309c84d818300ca14dc689817a828b006c1f6812f00ca3efc37788f309520e6484d814504a311bc12841458002006c1f6812f00ca1b342ea81831f7e12dc043853709520f040d9875b20d2049c022412f80360fb42ea801b028a15a40c185010ac6157422a909b1f7e0fb4000884b1d0e168413c80b50e4a02340458eab098612044bd852f025e1e5c0d642798036212c36683ed030605142b485012136157468986550ac6193c22a84531f7e000482e90691e8e2e84046808b014e38fc26187c50f1e0494236881504f235a417d83519242076c662848c85f724841a882fb07a20eac46088b901fa22d21d5c2df13ea19844aa42fb941a22f44ff895b05f62842144c1d9122e076c0f087671ad906b61a0824a828b)) (q (ReplayFast.packedGroup 6 0x60c02281f9014e16d404181fb09e21acc35d86ed026640c417c89dc879b060c02280a7010607ec046824b079a111c27886b30d762c2c1a044c39c2238141d38e0c888f0f3402281fb0106092c81180a7030604cc1e68083008a07ec125808d03f216d41a086730986115477143cd808a07ec05381830106092c04681f90b6a1ba446c82510ebe1a0403781331dc601140fc80831e5e07ec000864f073e248439b816507be176c2a8826f088e33b2041c183008a07e40c888f3014e16d4041811f8ac23b8a041c183008a07e40c888f3014e16d40008083069a1c3c09980c90d8a1afc2bf87db0bfa112c7714083808a0644479801f03f60f340468247023e020c3e3894a823f1aec037829d01e1020e02281fb014e019c0c1819111e6007c1e684e9048e02340fc85b500d204cc0418ee30322060c2b386ed09c2232c08f8832879b00045d38a891fee14241e648f380ee18a2478c0010ae20014214835912421ccc0338277030607e4388c5b51dc518fe29d863e8cd70d04261866b1cde19ca2f5c0010e21176632a85ea80a71114029427184e21762474c12f0abe052c0138501001a41f402648e182820c620dbc0990e1e06dc63f48db82fa05e448243cd8a0a0f3246cc1831ef522e645a88b891ab026c57c869a9197008437486a88e5f1cbc22d48c3800a318c548448184de202a11dc00104763cbc24041738da605ca460c18301360fa405a48bd8002249c1f0892480970f7c025460d8c1a0de22abc55714991a6e03b869a8b03160423a8ea29067115441948b994e60f8453848b587ba0f7c548405380a604222abc00111f62bbc573817905410f2e0008f4e82d3091c1e54061890205a43b080610aae3cda458c6bf004e3d2a452ca4704de2a62450c0010921226e2728f2691271f7c22b482f800220ba444c4411715221e097892084bb0014000825c91072aec5c2482f800a04bc541870f105d21fe2b187328403080425e487d8caa21ca1c9c0050ec20e4c0ed487b95fe163458142618ae609823b0c005104d102e27e840a8ea71d4c3b04877910636a21bdc6690dd21a6216dc2db06f521ce33a8fe890df36d470d85bb1c390f4e78a83d282c7058c0b085568eb717b415882971ba515463ad8afe8a9f29bc54183d914f115362a685510a9d157e000855e898f131c742422f845e081a1c8c39106c121ae1928a50907725645008a07171220ec4df47e7974e2da428680e086170c2c3f348658d1e1a243f3430b8616017a2abc0c90aad218e0c7805500510ea61d48de690c3104c51f462d8d2e18b434f48578b363e022abcb8b1a7e155a240c13309011c560508714854f02340a3813d054e1aec361869690ab26741f0899a90a31aec48447c987c22bb21ccc3990f9120f6191832512d91e1e3c3883c9097115424847c98f5a1f222ebc5df07a512062eb8d3f0901151616582cf0a8a344a424c9b904ea2962422ca570652262207eca4d149e294c52480fd14652106556826f163120f64c78499162906ae0d5906287a72a9c588883d13110e4e1c983d315210f061e089b880ff05bc099807e907b1674639483b82ea0a8241ac21b049520a62ef89ea85930b2465440099bd638dc71a8dd90012364240ec1bb15f11eb619488548beb25d446e4481890217d2317ca4f146629546c98a4a80c3348466680611b31179630f847a8bb724f431744d389a60d0215cc5e5057117362ed85cc830f16fc41e818681e700dc079470b82f6074a2f2c863090a2c3a247c5e50e16259a149c293135e26cc24789aa8f0f125c25189888e17126451544938f5a090201ac4c1006a124a343c1e7194919b614187868bdb1a1c6a34491a08e1c2a149c4990921099633685ec80ff01fc149423788c6099209ac0250269002611b8008902f0c8c535460f895e183a2bec6d70af90bee23182fa85c7064c1714815800221aa406c0011111202e000883489d3009427448038be22a7a3fbc18f16b9056e0ad89148d2702c434947e5831e2bf23ebc085166100561a5801487e31a441f847d3831e2d4a3e3c0a7163917ae29285ea8f8b01e442b43fb8dca0fea3e1c2a92072391a075c0eb01d200a2119c2331b491f064c28a5115fe2bec37081108047292c5298a5114aa008c52447bf83762c5a17bc2f71b490aa615487bf15a232e23dfc2ad0556330a3dac903055a0ac469d42a9855e0aa41588ce68db31b642e047af8f5e33541558daa8f5f0ab41598cca8f5b0bd4451479f82660a2a248c4a309211e4e0b586cd1ccd16b67538dcc878f399c1e385ad06f51e1e727802887973dbc1a041a7888210fc0d3409f813e0f2a240c3490515047e08f84808edf0854395454f9692153c5a542a58bc60a943b3cfff033111665f784588ebf1ba4838475b84de2a9202ec02d00b90296805804f84aa013a050d07f014202941bb425784ae3dbc395404f809e34c427d8ce48e5f113c584449189222e62395c7c704bd1ca62ce8aa68e4313941b1471584aa1c7c350470d9b6a10646d9470b8f5e0f8440e4319950a030605f80c10395028e18c8956809f09546988257009e097a04fc09f01451bbe7ea84f48c8f2134323430982de0c2418f40238916008a1dec6ef1a950a36145887f051a04cc1de8d3e8e0f28c451746f3893e12744b346ef9a92354215cc8631629077e0ef828d1a7e) (ReplayFast.packedGroup 6 0x61e372818709ad13a604c8278805f00b40178c6888d32be42a38e9080fb4014234850d00fa104405880c887430ed42f543678a4e0d9a15cc1f5008901ee03d83a080130ae400444b782060b2a14dcd97053636aa14ac295055a374a052c205014a0d821b5c36b1e8112a600981fc8913050431a4471842a096c3628b9f03420772227c001106d111e0008b1088530264099431b902e10a452e831b15c910a633b832b207d10960508e9087df000477181f3095206ec69f43d3804224b432443cd925a3baa1d8c3b10ee6254a1d8c0d710250e4e0f781ed19390e2e105853d049d0dae218808d01e10d9e0fb8878869b18e42b4434b97823a14052433b80021cda190c32d064e254a185c65f0642126a0d3c5250caa10b40d385b8860b0e7c00f887485a70864273865b0fd90b460538204831718c40c58842854f008437285610ace1aa213bc6b5125d069e34786890fea1712037c00100dd052625f824a80df01bc1f483b0817f33d467883a719d501be05f83b109de12dc0378149023205843748fad1e061a7c49183cf011a02bc185826304ee34c46028fcd059e0be40d38233875a28f20d3c0bf076213bc25b814902c23c0c42886e9089e069c119427785a23f3417c824f03fa20aa037c277076204e403780af03960224042819d054e059211dc69704761994331844a80df02fc37484b70d8601bc80c869684ef0ec413b84551dc607cc1a58139011202bc04281cb054f37a43f4427782720ec419d80bf09de1ba425b8089015202bc042827700de072c11282a708ca1f7c3f4845b05a60b72153c2071f4223a40f94277817e12dc1d8808501520224374818d20323b6c1c58697054e08ec27f86c30cce1f7c13b42d3845e1954458869684ef13bc22d872f086a02a4064416f911205ba129c1ff008902fe04680be84633e840b240bf876212dc1188455028221440cb80f3017e072a11dcb3f0d2d08c60a086e9096e1a7c34e8f0310a210c433486610462116a119c021076213bc25b8fad10a227cc22642238a860832105c1d5008a073a0fdc1250ce639340b741e99d2a3ec464941d98d3e0c1469441b1836210940c784f2836f1b44111416982860f120a8c00107dd04de44f82e912d104d603380448267011405a40fd82860c6207cc5630b6503b62fd81f2810709bc75487e080c32c441748944806700cc1378554802702bc00940538a461d9a019c0010e75004e0418655002500960b48346802700940099055008a020c2b3856100c207e40fd854b0002124405680a700a601b4019405380a603b40378775062e011445580ad014e019c03480590002023c11a87f9048e0b4c27481331e5e04d408483410dca2a5c24185d7168600047ed860304de13e44808365154503b618b800120be021c07687750ec20f4a029c00100a601e482f808700ee03b424883931af21dd46e282331a4a35846678dbf181229644b48a5704a604da029c021015a029c022864500ce01a40ea862909d20424000812b092208ac3da805306d604cc07e8dc51e6e03e469241098c6e289a07ed0210f6a03f407c8d4681fb0d3c6f840f98a46066438c87990c163f3c2f08dd680a7300c1a78c1e804b02b40538013008a020c2b3856100c207e403381fb00d207542a58001010a023424880f901fa009401087b50c52045c00a8053069a1d8460140538042023431e8133036e1f9c029402580020234248808506ce051c09c877511b6042410580248213029c0468085015a0114033862909d20d8c21a861f105e122207ec6770c8a03f41b3814706721dd47d387611e4e37146928ccf0dde24fa07ec6e500421aa207cc6550105014e0f480fc8027020c32a8012804b202c30d81088027020c022806703f6009402986cd0f2601bc1d18277002611442e54053808a07e40418561004a076448880ad01360184033806901f200a401087e30c9e08ec1e68f6120fa04f43c78053088205448218750879b01140348061010600940fc856103b2244405680f900ce00a43f1808d046908ee0108147046b008418b85c910ce20543ea87fc83b302b40c9860701f218a2012c04503f6026c03380ad003e13a404180690ace00940ec83a30b961f7c44786010106195c04d806d008a019c056802500d205bc2b183e483b31b1441184708213008418b85c90b3a170a041c083000210a402281f9008a019c05380ad0e221fe2041c00100c201140fc80af01062be43878491025e36c2041c0af00020d642148061008a07e403381fb00d2020c00287890922026c46a82f9046a02b483e816f08ba040413b891681072774022806103f22df2030c0af00c2021c0428b0101061954030808711e233e2041c06100ea029c02281fb079202140438079010607e479781d9068e04243af41d980020aa43b089208213060c037816f000218d41a386e911b2094411d89b7058e1a34097855d1e6e1f02030c0a7008a07e40418f2f0306019c0fd800100c218a40c98515004210a431d84550dda114c32780131df241c42e5810900de051c0b781d90cd632bc3464061808a07ec0538183088e0f340fc85b501063cbc0ea80010aa2115437684530caa172c76186810252051c0a1818100de1d440304681971e01122a8c04503f6019c22383cd004a01a404780a7030612d40a1845b00de1fca223c3cd1d12)))) (q (q (q (ReplayFast.packedGroup 6 0x1b45f7412d80da04b21c8c06d0d8d0e16036842a819301b4064437d80da13521bdc06d0fe50dae03684d0868b01b41c2421980da08620b7c06d02dd0c4e036825b0a7d0bde2cd8e8107661d743d287790d4a171a10fc21f135204da176c7ff1e950b2e64b810b19a50a5627e85270d5d003e0078294857700042d88c85173e004c0ff429b8c2e184427440e58132118c07242158132118c4c681bb0b6a0854387862908e10a5600f876e850b114426342658b62124212bc6bf0b5616fa110c0110506048a106c06d0d8e05ec10241df869e37820b0cde11a8e0ad47088e0519da0e9c70680c3112905062b38ee2824304bc7a585b2823f20f45268329130504261028bc11f410396109826304be06f435f857b062503161098256805f0cdc1bd401d8daa0e6418b802f003a031401c824a818b01b435f801d0626048408e8155061e1adc3628021005203143f781de818b06f4395402f8daa0c5c1cc801d050a092a00ec21304362ad200dc01b076e0fa400e86d50a9616642d283cf11560d3c1078d630d4e25e46da401b84ce006c27985a50b62004c062851905da09b200dc0130d7e1b541cc831700361c941228312803716c400982670b5214dc35f87ad0daa0e6418b80211bda07f406283ff0c8a159c22587250116230400d85dd150a099439a8863003a2b244bd85ed07ba1f0c0848457005e135c70940c59f760efc4904009841a002204ac4dd1f3d0026067811f031a00e440280c3013202a40b0800101ca0c3400483450576292c1108a5905ee0e947224009831a00e440280c302c2026408f836b013602a404a8001011a03c40048455053a1ad40918ee28013105406180e5018a0f6c217869f0bca002208fc36b028202640c68039100a030c053809b015202541068dcb04420234078829501da081405480a70282083404c818d007220140618221011a059c04a809b1b9603c414a82cb023e149c000884b0ad5047e27d8ec5023e081214ac88d052a048c8058c230b650a5600086b5053a1242110c06d02b208340c68039100a030c04b80a7013602640b08ed5068a0aec27d877b1d0a0df41c885b2841b0264072818d007220140618161049212220a0c18d00722014061814106d6083415d41418132063401c88050186029c054816702b205841b58141041b092414a829a828301b44468ed51f6a13ec106877a819f02640b0822b000a08840c68039100a0e8420983c1203210cc07280cf0282356c31a40cf814e02a421c8fb502ce033c106c27b01e9033e0678283058a0834220834d067d1106054816708b62dcc21a88d920d510e604d8d30886701b40ac81611fe61dea1e0c0050782367a209c1f701ed0f061158221074200141d2c06d031a00e440280a701360264054816702b205840008ed71f9a3b540fb8fb509f6104c3bd80f504f62cfc5cb828306350e8611582210577029c1ab8ed6844308ac2e780990b0a00140548920839f088402f825b1f95052e20a84f48287139421684570bd60eec1d084e5085a10f4222844306e2050c21c8c6b085a416421c86c309ee1a5404683fb1fee161a0a1c8650ae904fe29e859e827710f480640ef807209147bc40df8e0e282a060c42308bd00f627281470c15001e3f5869c8007178c001803719e60abc0188ca7011636dc002810b1199000e70383a51c1e01b430d85e30006388c003803d055e33ca01ec0c11129001e70383a51c1e00f40578006807b00146db40079c0e000c71183a51c1e01b430d8007007a33cc21980c101dd00f600385e30a42381c653802d033e1c6c37f80031c460e94707861b09ca10b4305829f097a13ac0108689085a329c08584e5194e01b40ca80b1039e017401e80410ba637fc2248456800f178c2908ca7005a067c30d814319e636dc653812903c61c6c37f810b01be001c02e40039c0e0e94707861b0bc6181c67982bb0c92329c09d813f0252051c6f28e8b0e361c0c0858002827f381c1d285e30c0e192467982bb032a04fc0478077040e073c1e0413f9c0e178c30d83a51c1e181c679864902760aec0ca822b030a1c643cc8207039e279c2f182bb1c0e0e94707861b0a4213942108e17050240742308fd28277105478e84e5027612f4236806d0396110422b413b9e3a01b40ca813b027e051c010808d0152081c04281cb1b6e03240a58051005119260578e0e8c0f381c1d28e0f00da181c30d463d80ee051c123808e8c630abc0f38fde8c371e7470343039fbe001c18145e39c0e0e9c30d8e1a817302e42f187b68c37353470383a51c1e186c6db834f1bc9186e01c81470492023c09580af015201dc6db8ca7025e098c7708cf302160972275c4eb0d1e1312305c695053d181e0a180c10df50a0615d851f0bc2106c14082e48c070f2c0008f5e84d301b4134452382fe148a2fdc4291a250f3601083cc81fb01b407e434986922c2a0b5c16b10fd0c26361830886bb01b41ae45f980da19fa2dcc6e90b7114c629285308baf149440145c582fe18f2183c721060d148e0c787d6854b148c15243098bf20c2218cc06d0631138629284e0838f06440e345bf8b7e34a22e1c6191a5116e6333896e8b6700042d982e91fb516ce473826f124d15562048456877b3fd40b483bc8aa3321410244f980ee3a22279c32113e20c944b344efa0f6081a26bc415130d) (ReplayFast.packedGroup 6 0x35426584c907ea1db43c084a502520c6201fc02b01aa2f2c05480b1082a01f2015c0fd02163164159800118a62ff40158c4d0b76241a015c0fd02163164629851f00da311c20e82b301aa2ff40f6830317c200ac33d80b91826064c002800106ce149c5f6803f0df21bd402183a7185e01ec61a40fd81aa03e60578bb680db3164629806d028e306c33e80d509ca2ff4002808d0996132454684b1152901b606a80fd1796139462c8c530a3e132c07c800d006200e45db8be102de131433b81850e261c5c3a387690f420b94620806d186a15dc0388bf717fa00142cb85bb189a3f742f586a1132a022c531418598b224fc0f18bfc82df035407e8bcb18b200e45f08c53099610841408c4081f3035407e8bcb18a6316426580f90842310417287710eda1da438e87550f661ce460d863d17ee01c461a8f3d045609240c28be081f3035427284bd01fa2f2c62c84c9016202a45fe80f908363104236816f0812400207cc001004a09344414043899e133402140c5989a0e0c5db407b8a7615ac3278657213a25dc26784c9076a18fc224837500f6003428b843d08a603e42fe8a7d018a137a0cdc00503c6066a150c6bd06120b3a14dc583022509f61d5904d14b10986002884884bf000439b8d6302d9094613f84010ff108760018e3884271acc818411180160dda07dc47f049a0092050c0fb05ed0276002885280cb04043fc4025813a0442007c025001e011404681110002019476488c1079e02840bcc93705d22bfa050c3f304ea0bc449d858d04250196012808d01e204442628065014209d40bc8cd1031724d419889a2814300040504179822209d40bc893b11520cb4309417985e204460078091917e0ba44f34025801e024404e8111004a0c8c4f34025942e22fc0bc800114321b840128f510e821e341f084e28223003c04e88bf02f2000450c86e10122060c501818b0e7a1cfc3d187ab02222874195821d07be163c29782890a9a1aac37690930d0908760008a19079e0fa4144859b1419044645f817900022864370806f12ba04441948a15054209441f48a0c831715f43808a1d00de25720b9c0cf016902861788936813b0b9c2c54091801e270c17888d6804b001454182751385003e298800f004a075c0dd8fcd0575009600785310b9200940b981d6804b02740128ec900d2004c095872d11e61ddc4c682e0804b02740128001079e02441f4818b165a02840028591042605e416f82a11645084e45488571255075e109890f05aa23fa0c5c98d037603bc15d4091804a0f3c04881738f7e115a048c0911e2a0014050ca6105be235a04ec09d013231fc050809d013206f4248833f014b01bc22b40a1813a026463f817f013201f404e802503761374358855a813b05fc04c8119014a06fc0de80a1013a01f40448589005216840b98e490efe09841e9851709ca411400981f50a55028605281bd037605fc04c86b9067201f40c5849113a606f40dd80a103ae05941098b750796235a0ebc881071a156a0c5c08502fe026403e80a503ea06ec31485a113f200142ae855a82e7372471640a582fe0264387825f0d8a1adc10e80a504e6004c033806906f6196422d40a58132097c10e870f0d7e04640bf83110b4218a45cf80891e6a3992012c317014a00940b940a594ce0294291817382e60c8c1958b0282e72a1c1938a50814b0294194886a814b04dc1918984801f14c42e4800f01490096384870e801f0c5c0728099011a075c0128af90e1e097c17d800f0d7e16bc38483fb0576068c13c81731ec609f43144173800221cc2a8402582e60c5c072808d03ae0b0401284e50d3e0a6c0c542c182e60c5c072808d03ae3b24012c45f084e0a6c012856882e70c5c072808d03ae05cc0c540a5811a029212bc7df2001084e174853e814b14c42b181bd03161724052806902e60264043802904ae0d047c18213015a38b212bc01301e2000467080af0ea615ba0b9c01301320a6c2b48633136a09e2052c5310ac6062c2e480a5004b0b0404c856704f218cc28681bd037622040df80010ff200943f2837d04ae09546ea85eb1d92115a012c0f10002009407282a915fe05cc47f42c18132159c13c81bd0376220414d83130ff2009412540a5840e14c42b181bb031600040d18575053603bc76d80a50582379a2bac777048a3d2a2b1c5310132097c12282bb81321c3c15d825e8ab723fc29fc2df159d024604889348a6323ac1748aa482e726145818adf10f605ca1edc6d30f9501f601b83da80db01b403e43bd80da0ef228cc06d18d5140603686ce82d301b40b442d380da0b4a0d3c06d034d0c16036830481f301b407c41fb80da07ea27bc06d11c113ae03685d885b701b416d44e780da22221e2c06d0789138603686c8845f01b411744dd80da1e7a03fc06d00fd11660368458851b01b414644d780da2cd226ac06d0ab5011e036804689a301b4298431f80da0c7a093c06d024d131e03684e0873f01b41cf449180da1712244c06d171511c603685a2827b01b409e444980da158a222c06d0a01110e03688d0844b01b4112444180da1a321f8c06d07e110e60368692886701b4516442f80da2d320e5c06d03950136036804c801701b4005442b80da139a1edc06d10e10f0603685d0877f01b486143b780da20021d9c06d0fe90e9603687ba8743)) (q (ReplayFast.packedGroup 6 0x41f4808d12e2139408281f10d6e0074043801303fa119405481830a6e32cc3e9825108aa114c0b185010e42075a00ec249003a28d20b7c161011602a4046810507d200042b8886108aa09340c185011136003a082c0010fb50196082806482c30fa4272812f1b721d244b88dae82bb236c12f4147888201b20a2c12f1b720514647812f021633320a2c8cd0b22241a09dc249040d04e635e863705b504a610c83c3073d038e00880e281fb00b46bf40f99c26380c1c08caa81e71b5451a40d58c2e18443ff8b9681a727ac069800713e2125c06a40d381a627a44f589ed07c2274440389530932216c3c2878b0e4e1eac07989f10cce1b94227882901461f8416e83170a961b445e2834d0412209424340f393da27ac4e8859d12a605dc23b855881a727b44f58461090a03cc07c89f10cba034a07cc9eb13a21b7c1f084db0f161eac372844f1052028c3f082dd062e19a42a5869d179e0d32079c9eb090a035400389f081ab27b44e8859d0b1a11dc53240d387c216344a983210935028e36e8325014502ce0c98443015602cc40d831e818f007c1418228818b0b140fe40c39d461802052c45d0b86115a008c001002217c43e68695062e064c0039019014a0f3c0e580af016202a408382c3018e040c1638273049e0e1418f815d0ff201c40d4812f01860fa4306883b0fb63e82061c6090c8e0f9a052c68b0d221a54008907101861b4405240c38d221a54838800100221a2c2f8819301861fec3ff80c50b86115c2a185e7162e0a140bd8ead0d4d031622e845f0a861ef2061c6170c3a117a008c5f1051e00447f78337035e0bfc348868b03263b8c16e86170caa0bb402440bb915e0bac45140b9849a17243ff404983fe081c024870a814b11743218070805700ac3ca40718d221a2c10c406f85c6048a036c6e50475001e036800700de187430c81f3011a3f34057800109dd01be05c806d0152021404480af011a05fc34f81f1067204e403781a51daa3a647a584fb0fa63cd2037c06d015202e434f813d13fa0214044806f0a0e13fc28a84e10fd23b8a037c0b90d3e0ce44fe806d01520214044817f063e048c16e8085017227f4044806d015205fc34f8339063e048c09e813903e202bc046806f1bd208bc3ef826303b21172003c00700da021404480a901721a7c09e808d02fe01f403887df014901c60c6819300e20a8c793885e800f01b405780070a0614543128de90c760b72003c089011a3f3405c817f028a01b4054807d010a0004037845f0dca185c30880bb0236045409c883f0f8a10447d680070d3a073c0e482f9017e415c51a82b514ce209c38640bb80da0224042806f1126072a05cc06d028e12e40448021010a02a412b84d680e31724002848080db02ec04c8089000201b404680710172201406284a71fc639bc06784fd0ae60ce406189211cca209c0b081da818b02ec044806d011a01c405c8805012e059c0628eef01a624842af812f01aa1584074c5670c9e0df206ac17f000201bc22f8b7309723ebc07483f10711034e04280010e660e6c3758ba106b212c41b58d28818b02ec04b8071011a03141bc85470a0a1ccc168855f1241031605d80a700da023461181211b6102ee05d808500e205fc09980b5000201b404680b90c5203246b8839b0b4215cc033808906f60ddc00a811704d2004c7e58f010bb6031418b81470aae34ac70887370b76186a062c06f0b1212e422b40bb82fe04cc05a808500da023403880b90c5203246b8839b00ce02241bd8015017600146d840bb8466221c7a540b980de14440c6802108c63aac0a386db0f1220b44188e2f104101c60bf809b026602d40098bc300e101b60bf800100de01b404d8133016a3e54038407b87c22032038c07b0272051c033809b010a02240bf862906f603241e381a900e101ee033809b010a02240bf802104d2045c1bd8589078e12c4038cea30ea21414801406d80de228202cc001025e09843118760807f001400088df025e097413a8623116500f629283b30a2d00ae01f803d0056010e292853b025100f601e8c2e807f00f461780d501fa016401f802b099a01b46268be1188e07ac0218c41084610f409d850f081e080c5f68b1b18260afc4fb4043989a03f401f8be103d614740218bcb00e2030c609829700f6403c5e8407180562f2c21880f280870abc08580bb08323f7a01fc02b2032306c1a78bfc807b00f401f8043018a00ac21181b4807b00f4620403f807a310406a8043176e00fc3a5875518a61bd43cd802b084617bc26684c917fa146c626852509d6034c61a83a700e2311c5fb84e50bd61a24347819116a21fec05c40d38b0200ac21180d500862edc01f8f9b0dea1e6c6298bfd0a3631342f7842b1fd1010e05780d4807b00ac01e8bcb0862034a01ec03d01aa133c05d83f70ed61cc40218bed01f231340578333176d03e601585250caa327c7898bb718a607dc0858be10a4218c201ec0d50056132420a80d31796106462384e5007a306c15580af176e042c48240d381aa034c03d876b0e6203e401584cf099a01041b6836f189a14b40a1c5250253195405e40d381a6304c06180f381e62f2a05ec0010ad502e621f821880f717a405e876480db050c015403f899e13341b4402b805601b46298c47179600dc01f807b1f3a310203dcc590cf6) (ReplayFast.packedGroup 6 0x19c014808f032a07fc068834b03261fa416786b500262f0c0358e85015a029c13f80af002626d480f8226832702bc0ca804501a2004c000873702ca06061ef892119fe0872080c2470e6e05941ef8753069e36c2068c03100f2023c00980a700ce02bc0568187178607fc014826901a21c7c7378181025a040421240d186960344289826281a30344282850d0fa6102c04040d180520e741f283a301a20d6a0c3c0ad032607aa0c0c24708f104e617488ae82431bb45b2411f804a1d84174825c822f18e42b3837c820f001445240e984360c3a059c56109a100fe31c81dc804b00940b1812f0e1e06fc23180b301d200fa059c015004a04bc0598f4a81df1b945e081390362361a059c163040e001c0774025804a00fe09781630c4612ea012c0b3004a001446e800111be0f8401f4025849a00140598455004a234c00088df11c60f7c301849d157d017e32b81a50c9e017a059c2df025e058c3118005075a233a055c525017901fe67082af053234ba03ecfbb00eb149c29d80bc80d307840f38c8c80b301fc2b2401580fa001c02c8075000a01140098bc3008e019c0348001015609f405988a10096026c00a8164816702cc16f88db008a00046e181511e2a2b54588881d0e52154a059c905121623ec24b89e481570ba4057800707960014022806700d2370c45088bd013600541ee816c80fb02bc02c80050fb101d602c8005008e0004191832900ea047c4c5804b0b2202aa03ac059000a011c000800704fa29dc02580aa80b3011c00088b900ea00fc17482df1492016403e800704fa02ae0578dc280fb011c67c804500ea000445c803f05d20b7c52480591e2a0c5c31c80131786019c034839902a60d34448892d1df6184408380b30fb100fe00088cd11be14cc3c8874300fa001c09b8325007e3d6203ec5f511c60c9c785803f85aa00fc4674075956e011e0228013178601d4055818300ce01a405780a7002a011c83584f10dda3b8a023c075015e011403480a700262f0c03380150306011c03b81eb092217e408b80ab000206040f28715112e01f453b80d39a5616f439b407d802600043a9873680eb011c02280691ef1011e055804500262f0c0c18067015e029c0238075096a15e427881050b42084a03ac0af014e02ac0c18013008a01a41cc8347011e01d41e4807d044a0dfa03ec12101a5011e05380af015601140098bc300ce01f402386ed035a0d1c0c341ad814e124422d4047814e01f405780ab008a004c5e1818300ce01a4000907120d623b40c384ab0af212442d0830d0636011c1bf812110ed061e000839919c21d4c3be40ab808a004c5e1818300ce01a400386e901560cf4334892d09f218d4008862d09663a2421783c9030e13fc2958b3d03ea2c5c1a6845a830f19a40228013178601a47328253035a3934286818707dd02ae27c804500d2001c0338013079a02ac814852904ee15a467c800506a2367a055c2f9008a019c03483cd000e1ba405581f1083e115467c41f182a63382055c18301e20d14055829c83d718a405385a083b70ab41558cf683b31b140c781c501fe0b3a0ebc0b904c5073e28284fd017907263c18214837b044c0dac391017906be37287dc8253195c3278128835b011405680a701c2168431483b70586094a0cfc47d08f61afc03c83a30c3d03fe07f87f883131ecc3dc87230e3a067c6ab81891a2d06965b6811283232f040fe41858a8610020bdc12703a105de483858d121505be464858d1189058e00280010ec5034e000887680ff01fc06988a6827b04f417c415d85e60bd4464406f806e01ba0a2ca9d05b904360e084b6820b05fc7d780210af1037623a830481af39a46dc40d381b2037447d407f81b2036c4c140358536112a00dc105003a0f3c29b8001016202a4069812f011a022c0438151063216c40a287d3021a006c407826d07da11dc06b8fa3055a33da00dc0b101a604bc045801d02a216c404380a90a6e05143e9800106ce063c1dd85a9011a0c647cd81050d8a004c1ff8567089609440e9801900fe11cc1c6801b006a07c419b9064806b000401a88410f0e38742c68736803714dc3628709003600d451a407f82be2c7c03f9006828b0074069812f02a216c429b8087011602340588f9b020a1adc36280130002051479a8de904e607743fd8709003628d401a820f0519051600e80d3025e05442d8808d0632021c04580a901620414362800100ae320c0ee847701c20e32069c105003a00040a281510b6205742b88c8300260004127817701a5057600e81510776051405480b1079e14dc2cc80130a96000479a8de903fa15ac76a808d04a222ac12f414580260074082800106ce1b140b188111486063c05480b1079e16642a5817702ba0514128805709aa04fc3e68403063d0516082800106ce004c0bb816f000e2c040a2417788de13dc2ae416f800209f46dc4163820a290c00e800106ce15c46dd8d21056236e43628ee30fde063c113845f08ba1fe440f827c82c316a40a8407d81e205fc03e401d87d214dc000801d1a620dd411c85370026000479a84530ad5007608284e503e2058404580a9011a060c000801d0ae2015c0b7845508a603ec280848906c5007608284e503e20004009846502c202a41f48971011a060c00e81fd190a058c0de87f91c5a06b20b1c1610116))) (q (q (ReplayFast.packedGroup 6 0x7840008655028614dc28581cf0a0e069c29e85390b4e010c7cb85d70301010e32a8043000221f422e87bd1dc5014e651810b19d9014629e802f0179013e000853d0ada00be0178019033a159c07a402f805e050416e402f8152013c27f802f01620c7c043808b048e048c31c89fd06960b62027c02f0a4e13f4027856704963e3c3a2404f809e149c12584fd005e1d1412c8ded0d3e09dc27f853d011a02c4045831f024605ec33385b9095a0fec22f404f80320672017c5271ca60cdc04f853d009e393c34f866909fa0fec384802f036615c42d9805300a20402029c18f00a5027e29e804f066e393c34f84fd0e1200bc0d9818f00320cd4029c0b10152022c3e986fd125a01544cc404f8cd20cdc34c4019813e014c0dd80010032013c10b81410fc9014e00c80551a622f0404f81f90a7a00041b3818f20163a140288053022e159c2d4881880a70cdc74287d10c86000433a81cf0f9a40b4029855d1b622304025405387fe11040d480c280a32f048058e8500aa0d9c0c781b50496073c06387f88033027c0008367031e014c00c81c100a206d413b824b039e1d1400f87f880a3006404f81f901f200041b385ed1d86063c0468677066e179c028815902ce07c4322806d04f61f4415880f903aa08ac0cc87190f323c9427a8415080a0c1c22b4051866e006404f85e703f203e400083670bda3b0c0288b5f016901460ea822b0cee191415881990e3202d43cc8183204213d200cc053013e07e407c800106ce17b40ea853d045619dc0e9801900a2028c19b828b0eb6213c0c1804b1dc619141528dd0814706d413b869f0496073c3a2802f0875014e04f8f8f013e00041b381f901f217b40ea818f045619dc32282a70ace193c0a380b90bba0ac4029409f802600042b886e5013e2f0483a805516261114458869f0ae21b9404681da813f00042b886e5091a14f41b3818f0c9e03f4006801903121c241fd80a3013e19a4238813e831303f40288019000215c402b8337052209ec16e40fd80020d9c7b980a3066e07fc748853d03a2211c12680f90bda15c4322848d1d860234115867703ea096c7558ec903b2022c81c88a108ae03f40c4814a83ff03e415885ec83eb15c4458811281470004046870916aa1d5c4c980a307be17320f8c45d1ef6116a0f5c2c9194504060808db083cf054c3348398835700040d541e5800a163c16541db88a2114c10041c58cca198c2258b3e836b1b941538932835f3aac06b403d807a194405541918b9606420c0c2cd1dc5005e0068017038a0772053c10d000500a605380ad0ff2032401440d39846011403380151786034c05380ad011a1fe406485b500520ae432940d38002034a0aec3df07a224c41748af682231ab422d410d8b76001479c40fb800209b42c983ec81c704ac21c40a587aa1b9a023c0fb0c3a10b47d680e30d6a1af40da8ee301ea07cc321810d014a0b6c3af8047015e04ea023c00120a633e42c8804716e903ee11684b313f9037e2ce886c8143158408b409383b61ac2007c091000e0244000800f012628ac51783e1014206bc11e4093801e125c143400f80020f5c049800f01be12742a640df8002037a007c0930a960f5c241809102fe1bb400784f1008a114c50e8a0b07d2122c512811b02222dd4000808d04e1024e241809102fe00040ae81810dda13c422983cf07d2003c5178a0b143e284437083650b360e1c3a6874f0eb21ea41d783a70b81003e048817f09061bb427883e9079e114c1eb8001093a003c50c88bf01f6280c5098a0d0b1a024a0aec3d70c8a057424e8314835f02340b140a1811a0d4a048c0a101221bcc4ae84a314390286048848f0142079444e40a18122123c25181e5119102460f381eb093e02443238a17035e0b5a049c093014102460f5849f07ae02420f2c45503c907ae0f3848312c607ac4ae848b12c207c4078889d0762199c37489590ebe0fa4229895b074a288c4af41eb83d607c60c082f5113907ae0f3845512c5079e2418499109a1b04333889d0b86079617a818083c319540a185a70a7214dc0384145828a07ca0dfc325064604da0dbc67113dd06c61158294830f061c02240e98ce203a20d7c619035d066e016819a801f003c298401f803e08820d6c02504b90656214854481d700044cc407b836e0862019c0250065018e010866c804f136400081ad0002018c0d884d91142026c0ca83cf02fe009c1d186bf0c1e15e409a80b480c7136444c807a804f065426c88a1023614640bf81b10016009c3338d710c1e018c2858578804f136445083cf0906065404d81bf036205fc08d800b020a0e5c00081e1113203ac2bc860f080e02340138435117240642e741e1800208fa0dfce670d7e3daa0d8c001032a136445083cf0362046c00381bf0746078444c888b093a22120f0c17f0016115c04d8490837f136424181950362046c35f8de30aaa05fc450809b09ce14620d8c00109b206b624c83dd10a906561ee83e1090a00045ab4193892e2b820c0cf29118d01a60348c7482030f3c1d188a080d73ca44a782eb121500c62c683da805301140148013178602b403380a70b421fe400a40298052021c00a4029832a011400980af00020344018808f00d604040228013178600c40338029015a02bc053800104fe414c0c080f480d701140098bc30062) (ReplayFast.packedGroup 6 0x1b94316848300ba177c0b682870c760d3400780a080bb0c5c0f38b4e8047000c00b8061000e22ac30c80f1008e0f3c02f816d00ba01ac55b80230c7233842c880710b32154a02fc01700c2001c30c8047079e017c0df82e90bbe3d4c24a88a880bf000c00b8061000e18640788047015e000402f898b026e228c2c882ca80bf001c11a86190dca0f3c7a98499062e0ca40a981e700be1a742d683ad0da20354531406b837e2112030c047002e000c00080070c2a02ec8298613037e02ec194903c80bf233404e88a280bb028c0c540478002047a011c0030002018200bc001004609f400188db0186011c00b8b151632242c03582f105be27c456d86390fde01741358aac80bb02bc4c6835d0595005e0238001004609f40618003015e0f3c02e832b01ce0a1c0b68615120a2c4431c898d002e0d740f2405d8006236c1e7832b01ce0362023c0030046236c06180011e72295c4668a5d056e15641d685990b3a188c519402381f2017400183cf0002017c17382e905aa0c8c30188c91292253448c85df10d2011c011405f85d20174197859500060f3c00086d701ce0a1c0b686150fe218e43f7894500be0a2476988590f4e250445587a30c0a24d42578105067e007c2bc405f8b32167431188ee80bb000c1e7805d05d223742fa83270bbd017617488e2808f166431140418b623e1201bc3cf071e1e2c3d580af0b1a064c35582070a961b62018c01b0349008e1e7817d01be125c47a401d80060542007c01b0eed00360e3870e8007003405780010006152c007801d03de22b42dd8b750339007600683e90c95000e001800f804600c427280d68007008c018800d07d202bc0018001001a00740b1808b010e11ac01186ed0152060c00787e905421b42007c00d05b9000e0018cb103da003c2f58e3a80631bb400683e91f361bac36882dc804707cc006c0af0082011c00e800d0c463d2c7718de900bd0036057800d03fa01041ab400d808e00740578de900820fa41e784130a7a008c00680370112074c01886ed0ace045c368850916da0f0c10f80e306860b0c17c807f14ba17dc3174031808e010420980af0002421402e8041008e14f4055802301120fa41a386e90bd618b2011c0470a7a01040c1802309fa159c5d380311e1e10bc0e9815f058618d402ec1b119f100c601180470ace14f40578de90152060c1f480850fa620fc0c28ee28047011c29e8041082600740578de90152060c1f483cf000242143768031010a11543e9845302be065c41f8115023604640c28fe30782010c09e838d004500c629e84130a9600040958f0f085e023c03d80770fd62db410f834305f23ce409b81750106291c0188a36808f02bc02080a903060fa410282071a6200e402e87f700023f340238fa102ca048407a405d87d202bc1028d31008200940dd8230808f16cc0538b748083011c054818309ca02bc6f483e908a601740408621008201b403c80b702c9020605783e9015237a422984e500820204036c249040e010c036408180f203f4102407980860a9a020c08d0081011e04680410116021c0578de901520fa477187e9030a072c3fc80cd0196088c167804708b501060578de9015213941f48041010e022c03c8ee30fd206140e587f9023a02041a080f280f302bc1f48183015237a4020808708a601e404b820501fa2f043fc80b704fe059207ec18502ca015405bc361069e042204bc4e5003a15842b38129034a03ca03cc0af1bd20d041248207003a069202ec54304a1014e13f87f8808313b427283e9015e0e641a38a351f3601e4375839d011e13f401c81bd040d00be01b82e2805b00b405680fd010e00bc651802d030605fc04581011a8e36c410381fd027e1c4c3b480410322218c02180b7086e01547098fdd1c1617841fc83fd0836105c2308ced158a3832020c0970202351c01780fd040e36c4651813f0e361bfc0fe802d030605fc0aa808b03aa37ec7488751008216cc02e80530086398c00c8627033d025e0808d47005e03f41038db119463844290813f0e361bfc0fe8087005a060c0bf8155011607546988dfb0082017474780530086398c00c86270c3e130a016c0fd005e022c0808097184e1c9405a8eaf010e0e8411782071bd200b204bc02f0202351c01480fc805b201415e80b71b6200bc65181011a8e04fc38d86ff016a025c01680fd011607541f58dfb0082010c02e8e1300a60d541718dd0805302340098067178600a2048c7251d5e08ba017c1011a8e000407e8db1008a328c61380870116078c0178ec9030609b40998053012e0b8c0ca8838805f36c40808d47008a328c0f18001115a16f40808d47027236c407e808d0202351c0228ca303c602447068001115a309c0cd87190f3215c470886450b1a0b7454e88790a4a00bc70984c50562052a080c0fd1b6209240ef40fd81fa36c400280011e720434708858d0202001c0834101828204046d8816303f206b45b58052828336c40868001000a38340a08007026e12643af88c2828336c4708800500023ce42c6810d020d04fe0cd81398a423842086c0251b6104066d8816301fa090c25440fd9c2236c470785d5021903e617481ac81b71b8c370844681b3111c06f8aa6818f001451d40c3800200943b040bb892602ec17781388147271406c80db1311027e01b83448087)) (q (ReplayFast.packedGroup 6 0x34c480581c1178201cc321806f0026010c0058413001e000400180110a762dfc0c188c3000a3ce41f187750ec1004e00880030016004c0b182051a62026c09780730d36402c0e081ad000a000479c8ad9040e0d2c085803905c633f2009c00301a6003a008c01500170004006800f07be0f7400b800b11822514174804a8017003400783df0002004445680170136002c0568087001a003c1ef818d057218a42da833a8017004c0008011001a003c1ef88ad178602b400b809b00020044006800f07be22b400980670006002c73383c70d6e1afc2a480488017023404380010022003400783df115a005c056809b001618a200bc00f001a00040ae40118002003c0ea8045001a0f741e883df101e230455c400f8b66000c00781d5008a058c046800d00023b244508855008209d45ad8b370dc6009c087831d0299003e2d980250022003c4f140118b66009417488bb001f07240b2400d800600b2005c0c901a1001e00083df1e71000e00580070c9e000c0054007800e002c00781f3000f005c046800b000e000e001822c800f000c45580af00161af435a801d041a0044102801703461b143158007079e0004319863909d2074c805803b0e6e05b437184e30f0a0084365800d0c822dd415988410b6e19e40154021801618e40b2401d8022002c36286bd0d6a001c2158432802302bc10380110015006e3278048802307cc007c63905b900360898fa08017008c16e801d0a1a02c40548007002e0234001800d0682091c27e81d70a2219c41a487f9001600841248317015e00041038011006206dc007801a8063112432b86f08023001c00b808d001a0d0412380a90162007428684fd03ae144433883490ff2002c01080108047001c00b808d001a0d0400e8511010e022c3f481cb0602048a005c0070682000c05784c109a604940fd80e100161a8a00ec017001a091c1248007011a0d0405480b1000602bc00e84c109a6049423385a103961fe4011804d03fa0b7200ec017001a091c003808d06820074010c017024a119c33981cb004607a200ec017001a092418b8ea30036005c00682470492001c0468341015202c404f80870116000c06b80bf20ae0abc11a801d01f60b7479787b1024500760578031040d006e0038017011a000c45580a90162027c00080bf20ae0abc0f980bb20a6185406d82411ee200dc5874011800e005c04680030526003412480af0002010c103820b10de22b2006c00d0022006c00b808d000e000c021829f069e005c0468007015e035c0d783b51f42099a00dcd9f002e02a404680b1013e3384008800d015e006c51a8eab076a00740218360803b03d40ce805906be16ca00dc017011a00440018007053d0046006801701520234058809f000e000c008801b003a005c04580af006a2174010403583aa07b41c9879700d100866708021002e02c40548007000200d41548093056609142d08df7178a1fe40b787ef09b900d600b808d000e000c1e78001116e241448581771146241c137830b11ca039447c401d99c2001c05780010f5e32346d4810b02ed006e2608ea31469004600b808d000e000c0088017011a001c36a80af024a3cb42508bc50396084472681fd049e13ca008c4c11d460d3c06b400d8a1a13f400b80a9010e001c006823700221bdc00d81490afe086c3e7842a8037004400680af008d004628684fd0152003411b8505015e006c10280bd0a1a13f4054800d046e006c0078010803713f400b80a9011a02c404f80070292086c36a8ce101f6367a008c50d09fa02a400685050042000c00b808d0162021c0458007015e07f40ee8205048a038407486d50252161c51a866f098100362868021002e02a404680b1013e021c0038003015e0004006824b106a15fc10b87cf0daa086467086f11b3e03ec01a8206801b003428684fd0a0a005c054808d0162021c04580070006000425f82790fa6057c00886f102c211242828219036e19bc150812703a5004600b80a909fa143425f827903ee0084058877700360042006c50d09fa008400b80b10152001c00186f7001a12fc13c801b02c2004200dc1c100a500462868505002e023405880a90006402c07081d301d2049c0a8839501d5003600386f70a1a141400b8087011602c405480af049620d42bf8217098e0c7c0a781230399001e00d81f3000e184430b800d01721b1400d801700020b7400e8a7b002220940118149190a051200ec2dd0d8a32642a080ec801b001c3268017000e184430b86e5003601c410c81490cca19a43a2800d05b9006e0038003015e37a402e86190036007422b401b803602ca00ec0af1bd2013c02e801d0006081402f844d02a2001c30c86170dca20944ca80dd05a5017e69883bb06e60dc4077405d800e010c00e8017015e37a40038003040a081c294845d00ba1a0c69883bb06e22f4c22f85ff048a161a02ec04f00060304226404f80ca005a00ec003003a08b2023c043040900763268007803a013c001845d009e02bc00b81f31bd2011c01180071d0a2c5c0e181c100a226d410387eb0342017419b80630d310176742809b0bce1f441da85d30162168421c404f808e18e453d800f172e07141a680170046013c0a24047802e02bc77182dd036a37a40e2800f022604ea011c10301fd005e0118047002e000c1e7800700c2) (ReplayFast.packedGroup 5 0x1001a0014001800703710016001800d000222f45c082e90f91000e0028011001e000c005800900fa004a004c00b0022002400281830026003c00180f70ac2056a009c003001600140078fb48017002400880f504863f340908164801300140088183001e000c005845508a602340048c270e4a11647dd80591999002e0058ee2801300241e24011801e004c00181830122002c009800f0306000c75786ed00221af431c801a802300540018183000a114c22a8013002200340078001040e309c04888c1109e05cc02183b704f6153c207806f1e6d00560098183001a003c0018207016a0054376864f02d6001448b40158306004c001800f0122004404580b5031e201439280150d6a0314321811120e100560c180130006003c04880b50022063c0458805040e010c460808d003e014400083410f86090482880a50019004e0088183001e000c2fd838b002900460088013002b003c4608001012a0032009c00f03f90046007824e801703d4003c00f000600540058183001a05cc003400b800a000c6d880010022004c2b88015001e000c45a90470136103440e85270016173a00ac0110002004c2b88005001e000c0068fbb010e010c03a854303fa064446081c11d0a00bc2ae804a80270044002800f0006000431c80130ac21fbc00a800d010e022c0ad8123005e00fc021818300960d9c2ae4015802600442b08005001e000c0ad80130c72004400280030002055c0ac8183153a416c6d88367116a411c34d85ce802700440078013008603dc0008057000600540c18b9308aa114c00683df1e7222b40bc80cf091205a434383bc802b00140018db10022003c00980f70002123431c8003116a0f7c1ee81ab208e033c4a2805b03d63a8c00a869b0be5005632b80030002099474b8af0802718e40088001001a021c046808b007e048c43c852507be0f7400a801312890056007800108aa114c2078c0102f22f04202401385e206aa008c005001e000c7da400f801e0054022800500523482007c015010e061c09a800d031a0ae43fc8b1b02ca0f7c19d400b840e073c5d34005800a00940068099000602342318001001e021c04583df07ba005c57c85b108d209547358e91084a010402a88090412085c12383b90fbe0f941df812d1d9205c44d88b3b063a043c79d83a9007a04c400c870505fa2e8a002c01300160044209800f000a000479c812f000600741d180c707b2010c29a80c280230014000800b000600440b18013184e06b479a897700650076008800b02c6007479a8ac0803b002c0018163025e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27985 : (runProg 6 (evenMask 217) (s27985,get4 s27985 0) p27985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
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
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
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
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h28 h32 h34 h38 h70 h72 h76 h88 h90 h96 h98 h100 h102 h108 h118
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s27985 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4190,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1019 u88 88),(R Z5269 u100 100),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2112,(R Z6372 u88 88),Z2112,Z2112⟩,⟨Z2977,(R (R (R Z7739 u34 34) u98 98) u118 118),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z238 65),Z4498,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1260,Z5395,Z1260,Z1260⟩,⟨Z2347,(R Z6765 u88 88),Z2347,Z2347⟩,Z3197⟩,⟨⟨(R u79 Z551 79),(R (R Z4973 u76 76) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1479,(R Z5570 u90 90),Z1479,Z1479⟩,⟨(R u113 Z2528 113),Z7157,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3417⟩,⟨⟨(R u79 Z788 79),(R Z5103 u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1825,Z5844,Z1825,Z1825⟩,⟨(R u113 Z2743 113),(R (R Z7434 u34 34) u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4282,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1070,Z5303,Z1070,Z1070⟩,⟨(R u108 Z2163 108),Z6519,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3013 u90 90),(R (R (R Z7766 u34 34) u98 98) u118 118),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4906 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1295,(R (R Z5421 u90 90) u100 100),Z1295,Z1295⟩,⟨Z2367,(R (R Z6840 u34 34) u98 98),Z2367,Z2367⟩,(R Z3229 u118 118)⟩,⟨⟨(R u79 Z658 79),(R (R Z5015 u76 76) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1510,(R Z5615 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2548 49),(R (R (R Z7205 u34 34) u88 88) u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3500⟩,⟨⟨Z902,Z5168,Z902,Z902⟩,⟨Z1923,Z5869,Z1923,Z1923⟩,⟨(R u127 Z2834 127),(R Z7513 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3813⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4316 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1097 u6 6),Z5323,(R Z1097 u6 6),(R Z1097 u6 6)⟩,⟨(R u108 Z2219 108),(R (R Z6547 u34 34) u98 98),(R u108 Z2219 108),(R u108 Z2219 108)⟩,(R u127 Z3062 127)⟩,⟨⟨(R u65 Z437 65),(R Z4931 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1355,Z5499,Z1355,Z1355⟩,⟨(R Z2398 u102 102),(R Z7051 u118 118),(R Z2398 u102 102),(R Z2398 u102 102)⟩,(R u127 Z3255 127)⟩,⟨⟨(R u70 Z714 70),(R Z5047 u76 76),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5764 u100 100),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2633 113),Z7247,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3618⟩,⟨⟨Z951,Z5200,Z951,Z951⟩,⟨Z2016,Z6110,Z2016,Z2016⟩,⟨Z2880,(R Z7543 u88 88),Z2880,Z2880⟩,Z3866⟩⟩,⟨⟨⟨Z165,(R Z4396 u90 90),Z165,Z165⟩,⟨(R Z1177 u88 88),Z5345,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R Z6712 u118 118),Z2295,Z2295⟩,(R u63 Z3140 63)⟩,⟨⟨Z482,(R Z4950 u76 76),Z482,Z482⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5529 u90 90),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2478,(R (R Z7118 u34 34) u98 98),Z2478,Z2478⟩,(R u63 (R u32 Z3273 32) 63)⟩,⟨⟨(R u79 Z748 79),Z5068,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5787 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2682,(R Z7313 u88 88),Z2682,Z2682⟩,Z3686⟩,⟨⟨(R u28 Z981 28),(R Z5223 u90 90),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u38 Z2044 38),(R (R Z6195 u34 34) u98 98),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u49 Z2920 49),(R (R Z7690 u34 34) u98 98),(R u49 Z2920 49),(R u49 Z2920 49)⟩,(R (R Z4068 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4200 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5275 u100 100),Z1023,Z1023⟩,⟨Z2121,(R (R Z6396 u88 88) u118 118),Z2121,Z2121⟩,⟨Z2988,(R (R (R Z7746 u34 34) u98 98) u118 118),Z2988,Z2988⟩⟩,⟨⟨(R u72 (R u70 Z284 70) 72),(R Z4578 u100 100),(R u72 (R u70 Z284 70) 72),(R u72 (R u70 Z284 70) 72)⟩,⟨Z1280,Z5403,Z1280,Z1280⟩,⟨Z2352,(R (R Z6783 u34 34) u98 98),Z2352,Z2352⟩,Z3209⟩,⟨⟨(R Z562 u76 76),(R (R Z4977 u76 76) u90 90),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1492,(R Z5575 u90 90),Z1492,Z1492⟩,⟨(R u113 Z2532 113),Z7181,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3456⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5111 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R Z1840 u34 34) u44 44),Z5850,(R (R Z1840 u34 34) u44 44),(R (R Z1840 u34 34) u44 44)⟩,⟨(R u38 Z2756 38),(R (R Z7446 u34 34) u98 98),(R u38 Z2756 38),(R u38 Z2756 38)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4290,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1075,Z5308,Z1075,Z1075⟩,⟨Z2169,Z6530,Z2169,Z2169⟩,⟨(R Z3017 u90 90),Z7776,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),(R Z4914 u76 76),(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨(R u28 Z1299 28),(R Z5428 u90 90),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2377,(R (R (R Z6846 u34 34) u98 98) u118 118),Z2377,Z2377⟩,(R u63 Z3235 63)⟩,⟨⟨Z671,(R (R Z5019 u76 76) u100 100),Z671,Z671⟩,⟨(R u32 Z1514 32),Z5630,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u113 Z2576 113),(R Z7212 u88 88),(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3542⟩,⟨⟨(R Z912 u90 90),Z5179,(R Z912 u90 90),(R Z912 u90 90)⟩,⟨(R u38 Z1938 38),Z5903,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u127 Z2846 127),(R (R Z7520 u88 88) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4344,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1119 70),(R Z5327 u90 90),(R u70 Z1119 70),(R u70 Z1119 70)⟩,⟨Z2229,(R (R Z6556 u34 34) u98 98),Z2229,Z2229⟩,(R u28 Z3086 28)⟩,⟨⟨(R u65 Z447 65),(R Z4936 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1387,Z5504,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7082 u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u127 Z3259 127)⟩,⟨⟨Z720,(R Z5053 u76 76),Z720,Z720⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5771 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2645,(R (R Z7251 u34 34) u98 98),Z2645,Z2645⟩,Z3644⟩,⟨⟨Z962,Z5204,Z962,Z962⟩,⟨Z2027,(R (R Z6130 u34 34) u98 98),Z2027,Z2027⟩,⟨Z2884,(R (R Z7564 u88 88) u118 118),Z2884,Z2884⟩,Z3878⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4408 u90 90),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u32 Z1184 32),Z5361,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2326,Z6741,Z2326,Z2326⟩,(R u127 Z3154 127)⟩,⟨⟨Z492,(R Z4958 u76 76),Z492,Z492⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5544 u90 90) u100 100),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u108 Z2493 108),(R (R Z7128 u34 34) u98 98),(R u108 Z2493 108),(R u108 Z2493 108)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u79 Z753 79),(R Z5074 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1787,Z5824,Z1787,Z1787⟩,⟨Z2691,(R (R Z7356 u34 34) u98 98),Z2691,Z2691⟩,Z3697⟩,⟨⟨(R u28 Z985 28),(R Z5230 u90 90),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u72 Z2065 72),Z6252,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨(R u49 Z2932 49),(R Z7710 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4254,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1048,Z5291,Z1048,Z1048⟩,⟨Z2134,(R (R Z6410 u34 34) u98 98),Z2134,Z2134⟩,⟨Z2992,(R (R (R Z7752 u34 34) u98 98) u118 118),Z2992,Z2992⟩⟩,⟨⟨Z300,Z4678,Z300,Z300⟩,⟨(R Z1286 u90 90),Z5412,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u38 Z2357 38),(R Z6799 u88 88),(R u38 Z2357 38),(R u38 Z2357 38)⟩,Z3216⟩,⟨⟨(R u15 Z622 15),(R Z4986 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1496,(R Z5581 u90 90),Z1496,Z1496⟩,⟨(R u113 Z2536 113),Z7191,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3467⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5131,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1873 38),Z5855,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2769 38),Z7470,(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3764⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4298,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1080,Z5312,Z1080,Z1080⟩,⟨(R u108 Z2178 108),(R (R Z6536 u34 34) u98 98),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3042,Z7804,Z3042,Z3042⟩⟩,⟨⟨(R u72 (R u70 Z394 70) 72),(R Z4920 u76 76),(R u72 (R u70 Z394 70) 72),(R u72 (R u70 Z394 70) 72)⟩,⟨(R u28 Z1303 28),(R Z5468 u100 100),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2384,(R Z6881 u118 118),Z2384,Z2384⟩,(R u63 (R Z3247 u31 31) 63)⟩,⟨⟨(R Z695 u6 6),(R Z5033 u76 76),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1519,Z5643,Z1519,Z1519⟩,⟨(R u49 Z2598 49),(R (R Z7217 u34 34) u98 98),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3555⟩,⟨⟨Z917,Z5187,Z917,Z917⟩,⟨Z2001,Z5943,Z2001,Z2001⟩,⟨(R u127 Z2852 127),(R (R (R Z7524 u34 34) u88 88) u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4360,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1141,(R Z5333 u90 90),Z1141,Z1141⟩,⟨(R u108 Z2271 108),(R (R (R Z6562 u34 34) u98 98) u118 118),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3108⟩,⟨⟨Z455,(R Z4940 u76 76),Z455,Z455⟩,⟨(R Z1392 u92 92),(R Z5515 u90 90),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7091 u88 88),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z734 15),Z5058,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5775 u100 100),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2666,(R (R Z7256 u34 34) u98 98),Z2666,Z2666⟩,Z3656⟩,⟨⟨Z967,(R Z5208 u90 90),Z967,Z967⟩,⟨(R u38 Z2031 38),Z6144,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R Z2906 u118 118),(R (R Z7590 u34 34) u98 98),(R Z2906 u118 118),(R Z2906 u118 118)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4414 u90 90),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u32 Z1193 32),(R Z5378 u100 100),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2330,(R Z6750 u88 88),Z2330,Z2330⟩,(R u127 Z3165 127)⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4963 u76 76),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5549 u90 90) u100 100),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2504,(R (R Z7133 u34 34) u98 98),Z2504,Z2504⟩,(R Z3316 u96 96)⟩,⟨⟨Z758,Z5084,Z758,Z758⟩,⟨Z1808,Z5828,Z1808,Z1808⟩,⟨(R Z2698 u100 100),Z7363,(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3706⟩,⟨⟨Z989,(R Z5234 u90 90),Z989,Z989⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u113 Z2947 113),Z7717,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4106 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4262,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1057,Z5295,Z1057,Z1057⟩,⟨Z2143,(R (R Z6494 u34 34) u98 98),Z2143,Z2143⟩,⟨Z3003,(R (R Z7758 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4710,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u28 Z1291 28),Z5416,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u38 Z2363 38),Z6817,(R u38 Z2363 38),(R u38 Z2363 38)⟩,(R Z3225 u118 118)⟩,⟨⟨(R u79 Z647 79),(R Z4990 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u32 Z1501 32),(R Z5585 u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2541,Z7198,Z2541,Z2541⟩,Z3493⟩,⟨⟨Z886,(R Z5151 u100 100),Z886,Z886⟩,⟨(R Z1918 u102 102),Z5865,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,(R (R (R Z7491 u34 34) u88 88) u98 98),Z2806,Z2806⟩,Z3774⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4308,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1087,(R Z5317 u100 100),Z1087,Z1087⟩,⟨(R Z2212 u44 44),(R (R Z6542 u34 34) u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3051 127),(R Z7830 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4924 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1307,Z5485,Z1307,Z1307⟩,⟨Z2393,Z7042,Z2393,Z2393⟩,(R u127 Z3251 127)⟩,⟨⟨(R u70 Z705 70),(R Z5040 u76 76),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1536,Z5692,Z1536,Z1536⟩,⟨(R u113 Z2622 113),(R (R Z7238 u34 34) u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3602⟩,⟨⟨Z940,(R Z5194 u90 90),Z940,Z940⟩,⟨Z2007,(R (R Z5992 u34 34) u98 98),Z2007,Z2007⟩,⟨Z2871,(R (R (R (R Z7529 u34 34) u88 88) u98 98) u118 118),Z2871,Z2871⟩,Z3849⟩⟩,⟨⟨⟨Z141,(R Z4376 u90 90),Z141,Z141⟩,⟨Z1167,(R Z5337 u90 90),Z1167,Z1167⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6567 u34 34) u98 98),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,(R Z3119 u92 92)⟩,⟨⟨Z472,(R Z4946 u76 76),Z472,Z472⟩,⟨(R u28 Z1397 28),(R Z5519 u90 90),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2454,(R (R Z7097 u34 34) u98 98),Z2454,Z2454⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z744 79),(R Z5063 u100 100),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5781 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2672,Z7275,Z2672,Z2672⟩,Z3680⟩,⟨⟨(R u28 Z972 28),Z5218,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2036,(R Z6178 u88 88),Z2036,Z2036⟩,⟨(R Z2910 u88 88),Z7614,(R Z2910 u88 88),(R Z2910 u88 88)⟩,(R Z4060 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),(R Z4420 u90 90),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1235,Z5390,Z1235,Z1235⟩,⟨Z2342,Z6757,Z2342,Z2342⟩,Z3182⟩,⟨⟨Z512,(R (R Z4967 u76 76) u90 90),Z512,Z512⟩,⟨(R Z1468 u31 31),(R Z5564 u90 90),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R u49 Z2524 49),Z7141,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3351⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z5092 u100 100),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z1814 u100 100),Z5834,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2707 49),(R Z7404 u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3719⟩,⟨⟨Z1006,Z5243,Z1006,Z1006⟩,⟨Z2107,(R (R Z6312 u34 34) u98 98),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R (R Z7733 u34 34) u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z4116 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4194,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1020 u92 92),(R Z5270 u100 100),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2113,(R Z6374 u88 88),Z2113,Z2113⟩,⟨Z2978,(R (R Z7740 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z239 65),Z4502,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,Z5400,Z1273,Z1273⟩,⟨Z2348,Z6776,Z2348,Z2348⟩,Z3200⟩,⟨⟨(R u79 Z555 79),(R (R Z4974 u76 76) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1481,(R Z5571 u90 90),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z7170 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3418⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R (R Z5105 u90 90) u100 100),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨Z1828,Z5845,Z1828,Z1828⟩,⟨(R u113 Z2744 113),Z7436,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1071,Z5304,Z1071,Z1071⟩,⟨(R u108 Z2165 108),Z6520,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3014 u90 90),(R (R Z7767 u34 34) u98 98),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4907 u76 76) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1296,(R Z5423 u90 90),Z1296,Z1296⟩,⟨(R u38 Z2368 38),(R (R Z6841 u34 34) u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,(R u63 Z3232 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5016 u76 76) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u32 Z1511 32),Z5625,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R u49 Z2550 49),(R Z7206 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3517⟩,⟨⟨Z903,Z5174,Z903,Z903⟩,⟨(R u38 Z1926 38),Z5870,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u127 Z2837 127),(R Z7514 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4320,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,Z5324,Z1107,Z1107⟩,⟨(R u108 Z2223 108),(R (R Z6548 u34 34) u98 98),(R u108 Z2223 108),(R u108 Z2223 108)⟩,(R u127 Z3063 127)⟩,⟨⟨(R u65 Z440 65),(R Z4933 u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5501,Z1381,Z1381⟩,⟨(R Z2399 u102 102),Z7052,(R Z2399 u102 102),(R Z2399 u102 102)⟩,(R u127 Z3256 127)⟩,⟨⟨(R u70 Z715 70),(R Z5049 u76 76),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1550 u96 96),(R Z5765 u100 100),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2634 113),(R (R Z7248 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3619⟩,⟨⟨Z952,Z5201,Z952,Z952⟩,⟨Z2019,(R Z6114 u88 88),Z2019,Z2019⟩,⟨Z2881,(R (R Z7550 u88 88) u118 118),Z2881,Z2881⟩,Z3868⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4400 u90 90),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1179 u88 88),Z5349,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2317,Z6731,Z2317,Z2317⟩,(R u127 Z3151 127)⟩,⟨⟨Z483,(R Z4951 u76 76),Z483,Z483⟩,⟨(R u28 Z1402 28),(R Z5530 u90 90),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R Z2479 u44 44),Z7121,(R Z2479 u44 44),(R Z2479 u44 44)⟩,(R u63 (R u32 Z3274 32) 63)⟩,⟨⟨(R u79 Z749 79),Z5069,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1765,Z5817,Z1765,Z1765⟩,⟨Z2684,(R Z7317 u88 88),Z2684,Z2684⟩,Z3688⟩,⟨⟨Z982,(R (R Z5225 u90 90) u100 100),Z982,Z982⟩,⟨Z2047,(R (R Z6196 u34 34) u98 98),Z2047,Z2047⟩,⟨(R u49 Z2921 49),(R (R Z7693 u34 34) u98 98),(R u49 Z2921 49),(R u49 Z2921 49)⟩,(R Z4070 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4202,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1025,(R Z5276 u100 100),Z1025,Z1025⟩,⟨Z2125,(R Z6398 u88 88),Z2125,Z2125⟩,⟨Z2989,(R (R Z7748 u34 34) u98 98),Z2989,Z2989⟩⟩,⟨⟨(R u72 (R u70 Z285 70) 72),(R Z4586 u100 100),(R u72 (R u70 Z285 70) 72),(R u72 (R u70 Z285 70) 72)⟩,⟨(R Z1282 u90 90),Z5406,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u38 Z2353 38),(R Z6791 u118 118),(R u38 Z2353 38),(R u38 Z2353 38)⟩,Z3210⟩,⟨⟨(R u28 Z579 28),(R (R Z4978 u76 76) u90 90),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1493,(R Z5577 u90 90),Z1493,Z1493⟩,⟨(R u113 Z2533 113),Z7185,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3458⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5112 u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1843 u44 44),Z5851,(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u38 Z2761 38),(R (R Z7450 u34 34) u98 98),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4292,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,Z5309,Z1076,Z1076⟩,⟨Z2172,Z6532,Z2172,Z2172⟩,⟨Z3018,Z7783,Z3018,Z3018⟩⟩,⟨⟨(R u72 Z386 72),(R Z4917 u76 76),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u28 Z1300 28),(R Z5429 u90 90),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2378,(R (R Z6847 u34 34) u98 98),Z2378,Z2378⟩,(R u63 Z3238 63)⟩,⟨⟨Z683,(R Z5029 u76 76),Z683,Z683⟩,⟨(R u32 Z1515 32),Z5634,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z7213 u88 88) u118 118),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3543⟩,⟨⟨Z913,Z5183,Z913,Z913⟩,⟨(R u38 (R Z1948 u6 6) 38),Z5911,(R u38 (R Z1948 u6 6) 38),(R u38 (R Z1948 u6 6) 38)⟩,⟨(R u127 Z2847 127),(R Z7521 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4348,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5328 u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2230,(R (R Z6558 u34 34) u98 98),Z2230,Z2230⟩,Z3099⟩,⟨⟨(R u65 Z449 65),(R Z4937 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1388 u92 92),Z5506,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7084 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z726 15),(R Z5054 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5772 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2647,(R (R Z7253 u34 34) u98 98),Z2647,Z2647⟩,Z3645⟩,⟨⟨Z964,Z5205,Z964,Z964⟩,⟨Z2028,(R (R Z6131 u34 34) u98 98),Z2028,Z2028⟩,⟨Z2885,Z7581,Z2885,Z2885⟩,Z3879⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z4410 u90 90),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨Z1186,Z5362,Z1186,Z1186⟩,⟨Z2327,Z6747,Z2327,Z2327⟩,(R u127 Z3162 127)⟩,⟨⟨Z503,(R Z4959 u76 76),Z503,Z503⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5546 u90 90) u100 100),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2494,(R (R Z7129 u34 34) u98 98),Z2494,Z2494⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z754 79),Z5076,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,Z5825,Z1788,Z1788⟩,⟨(R Z2694 u100 100),(R (R Z7359 u34 34) u98 98),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3699⟩,⟨⟨Z986,(R Z5231 u90 90),Z986,Z986⟩,⟨(R u72 Z2066 72),(R (R Z6254 u34 34) u98 98),(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨(R u113 Z2940 113),Z7714,(R u113 Z2940 113),(R u113 Z2940 113)⟩,(R Z4096 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4256,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,Z5292,Z1051,Z1051⟩,⟨Z2135,(R (R Z6411 u34 34) u98 98),Z2135,Z2135⟩,⟨Z2994,(R (R Z7753 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u15 Z320 15),Z4680,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,Z5413,Z1287,Z1287⟩,⟨Z2358,(R Z6802 u88 88),Z2358,Z2358⟩,Z3219⟩,⟨⟨(R u15 Z634 15),(R Z4987 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,(R Z5582 u90 90),Z1497,Z1497⟩,⟨(R u113 Z2537 113),(R (R Z7192 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3488⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5135,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1897,Z5857,Z1897,Z1897⟩,⟨(R u38 Z2770 38),(R Z7472 u118 118),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4300,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1081,(R Z5313 u90 90),Z1081,Z1081⟩,⟨Z2181,(R (R Z6538 u34 34) u98 98),Z2181,Z2181⟩,⟨(R u127 Z3045 127),(R Z7813 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u72 Z397 72),(R Z4921 u76 76),(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R u28 Z1304 28),(R Z5469 u100 100),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2386,Z7038,Z2386,Z2386⟩,(R u127 Z3248 127)⟩,⟨⟨(R Z696 u6 6),(R Z5037 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1525,Z5647,Z1525,Z1525⟩,⟨(R u49 Z2608 49),Z7218,(R u49 Z2608 49),(R u49 Z2608 49)⟩,Z3561⟩,⟨⟨Z934,Z5189,Z934,Z934⟩,⟨Z2002,(R Z5974 u88 88),Z2002,Z2002⟩,⟨Z2855,(R (R (R Z7525 u34 34) u88 88) u98 98),Z2855,Z2855⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4370 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1142,(R Z5334 u90 90),Z1142,Z1142⟩,⟨(R u108 Z2274 108),(R (R (R Z6563 u34 34) u98 98) u118 118),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u108 Z3109 108)⟩,⟨⟨Z459,(R (R Z4942 u76 76) u100 100),Z459,Z459⟩,⟨Z1393,(R Z5516 u90 90),Z1393,Z1393⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7093 u88 88) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3266 63)⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5059 u90 90),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨(R u32 (R u28 Z1624 28) 32),(R Z5778 u100 100),(R u32 (R u28 Z1624 28) 32),(R u32 (R u28 Z1624 28) 32)⟩,⟨Z2667,(R Z7263 u118 118),Z2667,Z2667⟩,Z3661⟩,⟨⟨Z969,Z5209,Z969,Z969⟩,⟨(R u38 Z2032 38),Z6156,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7596 u34 34) u98 98),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩,Z3885⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),(R Z4415 u90 90),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u32 Z1197 32),(R Z5379 u100 100),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2331,Z6751,Z2331,Z2331⟩,(R u127 Z3166 127)⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4964 u76 76),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R (R Z5550 u90 90) u100 100),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u49 Z2509 49),(R (R Z7134 u34 34) u98 98),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3317⟩,⟨⟨(R u15 Z759 15),Z5086,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,Z5830,Z1809,Z1809⟩,⟨(R Z2699 u100 100),(R Z7400 u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3710⟩,⟨⟨(R u28 Z990 28),(R Z5237 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2084,(R Z6294 u88 88),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z7728 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4266,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1058,Z5296,Z1058,Z1058⟩,⟨Z2146,(R (R Z6495 u34 34) u98 98),Z2146,Z2146⟩,⟨Z3005,(R (R Z7763 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4720,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u28 Z1292 28),Z5417,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2364,(R (R Z6829 u34 34) u98 98),Z2364,Z2364⟩,Z3226⟩,⟨⟨(R u79 Z648 79),(R Z5001 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 Z1502 32),(R Z5586 u90 90),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u49 Z2542 49),Z7199,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3495⟩,⟨⟨Z887,(R Z5153 u100 100),Z887,Z887⟩,⟨(R Z1919 u102 102),Z5866,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),(R Z7494 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4310,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1089,Z5319,Z1089,Z1089⟩,⟨(R Z2214 u44 44),(R (R Z6543 u34 34) u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3056 127),(R Z7849 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4927 u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1308,Z5490,Z1308,Z1308⟩,⟨(R Z2395 u102 102),(R (R Z7043 u34 34) u98 98),(R Z2395 u102 102),(R Z2395 u102 102)⟩,(R u127 Z3252 127)⟩,⟨⟨(R u70 Z706 70),(R Z5041 u76 76),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1546,Z5702,Z1546,Z1546⟩,⟨(R u113 Z2623 113),Z7241,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3613⟩,⟨⟨Z948,Z5195,Z948,Z948⟩,⟨Z2009,Z5994,Z2009,Z2009⟩,⟨Z2872,(R (R (R Z7530 u34 34) u88 88) u98 98),Z2872,Z2872⟩,Z3854⟩⟩,⟨⟨⟨Z161,(R (R Z4384 u90 90) u100 100),Z161,Z161⟩,⟨Z1168,(R Z5338 u90 90),Z1168,Z1168⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6568 u34 34) u98 98),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,Z3124⟩,⟨⟨Z475,(R Z4947 u76 76),Z475,Z475⟩,⟨(R u28 Z1398 28),(R Z5520 u90 90),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2475 u44 44),Z7098,(R Z2475 u44 44),(R Z2475 u44 44)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u79 Z745 79),Z5065,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5783 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2673,(R Z7276 u118 118),Z2673,Z2673⟩,Z3682⟩,⟨⟨(R u28 Z975 28),Z5219,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2038,Z6184,Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u118 118),Z7617,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4462,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,Z5391,Z1236,Z1236⟩,⟨Z2343,Z6761,Z2343,Z2343⟩,Z3194⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4969 u76 76) u90 90) u100 100),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1470 u31 31),(R Z5567 u90 90),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u113 Z2525 113),Z7144,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3352⟩,⟨⟨(R u15 Z765 15),Z5098,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1815 u100 100),Z5839,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2719 49),(R Z7407 u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3733⟩,⟨⟨Z1012,Z5244,Z1012,Z1012⟩,⟨Z2108,(R (R (R Z6362 u34 34) u88 88) u98 98),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R Z7734 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z4128⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4196,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1021 u88 88) u92 92),(R Z5273 u100 100),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2115,(R Z6388 u88 88),Z2115,Z2115⟩,⟨Z2984,(R (R Z7741 u34 34) u98 98),Z2984,Z2984⟩⟩,⟨⟨(R u72 (R u70 Z275 70) 72),(R Z4562 u100 100),(R u72 (R u70 Z275 70) 72),(R u72 (R u70 Z275 70) 72)⟩,⟨Z1274,Z5401,Z1274,Z1274⟩,⟨(R u38 Z2350 38),(R Z6777 u118 118),(R u38 Z2350 38),(R u38 Z2350 38)⟩,Z3201⟩,⟨⟨(R u79 Z556 79),(R (R Z4975 u76 76) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1482,(R Z5573 u90 90),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z7174 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5108 u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1837,Z5847,Z1837,Z1837⟩,⟨(R u113 Z2745 113),(R Z7442 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1072,Z5306,Z1072,Z1072⟩,⟨(R u108 Z2166 108),(R Z6526 u118 118),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R Z3015 u90 90),(R (R (R Z7768 u34 34) u98 98) u118 118),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4909 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1297,(R Z5424 u90 90),Z1297,Z1297⟩,⟨Z2371,(R (R Z6842 u34 34) u98 98),Z2371,Z2371⟩,(R u63 Z3233 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5017 u76 76) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u32 Z1512 32),Z5628,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2569 113),(R Z7208 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3528⟩,⟨⟨Z906,Z5175,Z906,Z906⟩,⟨(R u38 Z1927 38),Z5871,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u127 Z2840 127),(R Z7515 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4332 u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u70 Z1108 70),Z5325,(R u70 Z1108 70),(R u70 Z1108 70)⟩,⟨(R u108 Z2224 108),(R (R Z6554 u34 34) u98 98),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3071⟩,⟨⟨(R u65 Z441 65),(R Z4934 u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,Z5502,Z1382,Z1382⟩,⟨(R Z2400 u102 102),(R (R Z7058 u34 34) u98 98),(R Z2400 u102 102),(R Z2400 u102 102)⟩,(R u127 Z3257 127)⟩,⟨⟨Z716,(R Z5051 u76 76),Z716,Z716⟩,⟨(R Z1551 u90 90),(R Z5768 u100 100),(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2635 113),(R (R Z7249 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3620⟩,⟨⟨Z960,Z5202,Z960,Z960⟩,⟨Z2024,Z6126,Z2024,Z2024⟩,⟨Z2882,(R Z7551 u88 88),Z2882,Z2882⟩,Z3874⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z4404 u90 90),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1180 u88 88),Z5350,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2318,Z6735,Z2318,Z2318⟩,(R u127 Z3152 127)⟩,⟨⟨Z484,(R (R Z4952 u76 76) u90 90),Z484,Z484⟩,⟨(R u28 Z1404 28),(R Z5531 u90 90),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u108 Z2491 108),(R Z7126 u118 118),(R u108 Z2491 108),(R u108 Z2491 108)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z750 79),Z5070,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1770,Z5819,Z1770,Z1770⟩,⟨Z2686,Z7345,Z2686,Z2686⟩,Z3690⟩,⟨⟨Z983,(R Z5227 u90 90),Z983,Z983⟩,⟨(R Z2055 u8 8),Z6232,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u49 Z2927 49),(R (R Z7694 u34 34) u98 98),(R u49 Z2927 49),(R u49 Z2927 49)⟩,(R Z4072 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4242,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1045,Z5285,Z1045,Z1045⟩,⟨Z2130,(R Z6400 u88 88),Z2130,Z2130⟩,⟨Z2990,(R (R Z7750 u34 34) u98 98),Z2990,Z2990⟩⟩,⟨⟨(R u72 (R u70 Z287 70) 72),Z4636,(R u72 (R u70 Z287 70) 72),(R u72 (R u70 Z287 70) 72)⟩,⟨(R Z1283 u90 90),Z5408,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2354,(R Z6795 u88 88),Z2354,Z2354⟩,Z3213⟩,⟨⟨Z618,(R (R Z4981 u76 76) u100 100),Z618,Z618⟩,⟨Z1494,(R Z5579 u90 90),Z1494,Z1494⟩,⟨(R u113 Z2534 113),(R Z7186 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5113 u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1844 u34 34) u44 44),Z5853,(R (R Z1844 u34 34) u44 44),(R (R Z1844 u34 34) u44 44)⟩,⟨(R u38 Z2767 38),(R (R (R Z7451 u34 34) u98 98) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4294,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,Z5310,Z1077,Z1077⟩,⟨(R u108 Z2174 108),(R (R Z6534 u34 34) u98 98),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u63 Z3024 63),(R Z7792 u118 118),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u72 (R u70 Z390 70) 72),(R Z4918 u76 76),(R u72 (R u70 Z390 70) 72),(R u72 (R u70 Z390 70) 72)⟩,⟨(R u28 Z1301 28),(R Z5430 u90 90),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2380,Z6866,Z2380,Z2380⟩,(R u63 Z3239 63)⟩,⟨⟨Z690,(R Z5031 u76 76),Z690,Z690⟩,⟨(R u32 Z1516 32),Z5635,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2594,(R Z7214 u88 88),Z2594,Z2594⟩,Z3551⟩,⟨⟨(R Z914 u90 90),Z5184,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1977,(R (R Z5915 u34 34) u98 98),Z1977,Z1977⟩,⟨(R u127 Z2849 127),(R (R (R Z7522 u34 34) u88 88) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4352,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1129,(R (R Z5330 u90 90) u100 100),Z1129,Z1129⟩,⟨Z2241,(R (R Z6559 u34 34) u98 98),Z2241,Z2241⟩,(R u108 Z3100 108)⟩,⟨⟨(R u65 Z450 65),(R (R Z4938 u76 76) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1389 u92 92),(R (R Z5511 u90 90) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z7085 u34 34) u88 88) u98 98),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z730 15),(R Z5055 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5773 u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2664,(R (R Z7254 u34 34) u98 98),Z2664,Z2664⟩,Z3652⟩,⟨⟨Z965,Z5206,Z965,Z965⟩,⟨Z2029,(R (R Z6132 u34 34) u98 98),Z2029,Z2029⟩,⟨Z2891,(R Z7586 u118 118),Z2891,Z2891⟩,Z3880⟩⟩,⟨⟨⟨Z194,(R Z4412 u90 90),Z194,Z194⟩,⟨(R u32 Z1187 32),(R Z5374 u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2328,Z6748,Z2328,Z2328⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4961 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u28 Z1408 28),(R (R Z5547 u90 90) u100 100),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u108 Z2497 108),(R (R Z7130 u34 34) u98 98),(R u108 Z2497 108),(R u108 Z2497 108)⟩,(R u127 Z3296 127)⟩,⟨⟨(R u79 Z755 79),(R Z5078 u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1789,Z5826,Z1789,Z1789⟩,⟨(R Z2696 u100 100),(R (R (R Z7360 u34 34) u98 98) u118 118),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3701⟩,⟨⟨(R u28 Z987 28),(R Z5232 u90 90),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u72 Z2076 72),(R (R Z6255 u34 34) u98 98),(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨(R u113 Z2943 113),Z7715,(R u113 Z2943 113),(R u113 Z2943 113)⟩,(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4258 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1052,Z5293,Z1052,Z1052⟩,⟨Z2136,(R (R Z6412 u34 34) u98 98),Z2136,Z2136⟩,⟨Z2997,(R (R Z7755 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4708,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u28 Z1289 28),Z5414,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u38 Z2359 38),(R Z6803 u88 88),(R u38 Z2359 38),(R u38 Z2359 38)⟩,Z3222⟩,⟨⟨(R u79 Z645 79),(R Z4988 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,(R Z5583 u90 90),Z1499,Z1499⟩,⟨(R u113 Z2538 113),Z7193,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3489⟩,⟨⟨Z864,Z5137,Z864,Z864⟩,⟨Z1911,Z5859,Z1911,Z1911⟩,⟨(R u38 Z2773 38),(R Z7486 u118 118),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3771⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4302,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1083,Z5314,Z1083,Z1083⟩,⟨(R Z2187 u98 98),(R (R Z6539 u34 34) u98 98),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3049 127),(R Z7828 u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R Z4922 u76 76),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1305,(R Z5470 u100 100),Z1305,Z1305⟩,⟨Z2387,(R Z7039 u88 88),Z2387,Z2387⟩,(R u127 Z3249 127)⟩,⟨⟨(R Z697 u6 6),(R Z5038 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1534,Z5650,Z1534,Z1534⟩,⟨(R u49 Z2610 49),Z7220,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3589⟩,⟨⟨Z935,Z5190,Z935,Z935⟩,⟨Z2004,(R (R Z5990 u34 34) u98 98),Z2004,Z2004⟩,⟨Z2859,(R (R (R Z7527 u34 34) u88 88) u98 98),Z2859,Z2859⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4372 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1153 u31 31),(R Z5335 u90 90),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u108 Z2280 108),(R (R (R Z6564 u34 34) u98 98) u118 118),(R u108 Z2280 108),(R u108 Z2280 108)⟩,(R u108 Z3111 108)⟩,⟨⟨Z470,(R Z4944 u76 76),Z470,Z470⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5517 u90 90),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7094 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u79 Z742 79),Z5060,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u32 (R Z1630 u31 31) 32),(R Z5779 u100 100),(R u32 (R Z1630 u31 31) 32),(R u32 (R Z1630 u31 31) 32)⟩,⟨Z2669,Z7264,Z2669,Z2669⟩,Z3665⟩,⟨⟨Z970,(R Z5212 u100 100),Z970,Z970⟩,⟨(R u38 Z2033 38),(R Z6164 u118 118),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R (R Z2908 u88 88) u118 118),Z7604,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩,(R Z4056 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4416 u90 90),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1200 32),(R Z5380 u100 100),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2338,Z6753,Z2338,Z2338⟩,Z3175⟩,⟨⟨(R Z510 u90 90),(R Z4965 u76 76),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5562 u90 90),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨(R u49 Z2511 49),(R (R (R Z7135 u34 34) u98 98) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3318⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5087,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1812 u100 100),Z5832,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,(R (R (R Z7401 u34 34) u88 88) u98 98),Z2700,Z2700⟩,Z3716⟩,⟨⟨Z999,Z5240,Z999,Z999⟩,⟨Z2104,(R (R Z6310 u34 34) u98 98),Z2104,Z2104⟩,⟨(R u113 Z2953 113),(R Z7730 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩,(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4274 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1063,Z5297,Z1063,Z1063⟩,⟨Z2155,(R (R Z6496 u34 34) u98 98),Z2155,Z2155⟩,⟨Z3008,(R (R (R Z7764 u34 34) u98 98) u118 118),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z340 79),(R Z4904 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1293,(R Z5418 u90 90),Z1293,Z1293⟩,⟨(R u38 Z2365 38),Z6836,(R u38 Z2365 38),(R u38 Z2365 38)⟩,(R Z3227 u118 118)⟩,⟨⟨(R u79 Z656 79),(R (R Z5013 u76 76) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 Z1503 32),(R Z5612 u100 100),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2545 49),(R Z7202 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3496⟩,⟨⟨Z888,(R Z5154 u100 100),Z888,Z888⟩,⟨(R Z1920 u102 102),Z5867,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),(R Z7500 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3794⟩⟩,⟨⟨⟨Z88,Z4312,Z88,Z88⟩,⟨Z1091,Z5320,Z1091,Z1091⟩,⟨(R u108 Z2217 108),(R (R Z6544 u34 34) u98 98),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u127 Z3057 127),(R Z7851 u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4929 u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,Z5491,Z1341,Z1341⟩,⟨(R Z2396 u102 102),Z7044,(R Z2396 u102 102),(R Z2396 u102 102)⟩,(R u127 Z3253 127)⟩,⟨⟨(R u70 Z711 70),(R Z5042 u76 76),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨(R (R Z1547 u90 90) u96 96),Z5706,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2624 113),Z7245,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3615⟩,⟨⟨Z949,Z5196,Z949,Z949⟩,⟨Z2013,Z6104,Z2013,Z2013⟩,⟨Z2875,(R (R Z7537 u88 88) u118 118),Z2875,Z2875⟩,Z3855⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4392 u90 90),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1174,(R Z5339 u90 90),Z1174,Z1174⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6696 u118 118),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,(R u63 Z3127 63)⟩,⟨⟨Z478,(R Z4948 u76 76),Z478,Z478⟩,⟨(R u32 (R u28 Z1399 28) 32),(R (R Z5522 u90 90) u100 100),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2476 u44 44),Z7100,(R Z2476 u44 44),(R Z2476 u44 44)⟩,(R u63 (R u32 Z3271 32) 63)⟩,⟨⟨(R u79 Z746 79),Z5066,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5785 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2678,Z7277,Z2678,Z2678⟩,Z3683⟩,⟨⟨(R u28 Z978 28),Z5220,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u38 Z2041 38),Z6192,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2912,(R (R Z7688 u34 34) u98 98),Z2912,Z2912⟩,(R Z4064 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4482,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1256,Z5393,Z1256,Z1256⟩,⟨Z2344,(R Z6762 u118 118),Z2344,Z2344⟩,Z3195⟩,⟨⟨(R u15 Z531 15),(R (R Z4971 u76 76) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1471 u31 31),(R Z5568 u90 90),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u113 Z2526 113),Z7155,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3355⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5099,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1817,Z5840,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z7408 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3735⟩,⟨⟨(R (R Z1017 u88 88) u92 92),Z5245,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2109,(R (R (R Z6363 u34 34) u88 88) u98 98),Z2109,Z2109⟩,⟨Z2961,(R (R Z7735 u34 34) u98 98),Z2961,Z2961⟩,(R Z4134 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4198 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1022 u88 88) u92 92),(R Z5274 u100 100),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2116,(R (R Z6394 u88 88) u118 118),Z2116,Z2116⟩,⟨Z2987,(R (R Z7745 u34 34) u98 98),Z2987,Z2987⟩⟩,⟨⟨(R u72 (R u70 Z276 70) 72),(R Z4574 u100 100),(R u72 (R u70 Z276 70) 72),(R u72 (R u70 Z276 70) 72)⟩,⟨Z1277,Z5402,Z1277,Z1277⟩,⟨Z2351,(R Z6779 u88 88),Z2351,Z2351⟩,Z3203⟩,⟨⟨(R u79 Z557 79),(R (R Z4976 u76 76) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1490,(R Z5574 u90 90),Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z7177,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5110 u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R Z1839 u34 34) u44 44),Z5849,(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R Z2750 u118 118),(R (R Z7444 u34 34) u98 98),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1074,Z5307,Z1074,Z1074⟩,⟨Z2168,(R Z6528 u118 118),Z2168,Z2168⟩,⟨(R Z3016 u90 90),Z7769,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u72 (R u70 Z380 70) 72),(R (R Z4911 u76 76) u100 100),(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨Z1298,(R Z5427 u90 90),Z1298,Z1298⟩,⟨Z2375,(R (R Z6845 u34 34) u98 98),Z2375,Z2375⟩,(R u63 Z3234 63)⟩,⟨⟨Z669,(R (R Z5018 u76 76) u100 100),Z669,Z669⟩,⟨(R u32 Z1513 32),Z5629,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2571 113),(R Z7211 u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3536⟩,⟨⟨(R Z911 u90 90),Z5177,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u38 Z1932 38),Z5872,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2841 127),(R Z7519 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4340,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u70 Z1110 70),Z5326,(R u70 Z1110 70),(R u70 Z1110 70)⟩,⟨(R u108 Z2225 108),(R (R Z6555 u34 34) u98 98),(R u108 Z2225 108),(R u108 Z2225 108)⟩,(R u28 Z3075 28)⟩,⟨⟨(R u65 Z446 65),(R Z4935 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5503,Z1383,Z1383⟩,⟨Z2401,(R Z7080 u118 118),Z2401,Z2401⟩,(R u127 Z3258 127)⟩,⟨⟨(R u70 Z717 70),(R Z5052 u76 76),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5770 u100 100),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2636 113),(R (R Z7250 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3642⟩,⟨⟨Z961,Z5203,Z961,Z961⟩,⟨Z2025,Z6128,Z2025,Z2025⟩,⟨Z2883,(R (R Z7562 u88 88) u118 118),Z2883,Z2883⟩,Z3875⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4406 u90 90),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1181,Z5356,Z1181,Z1181⟩,⟨Z2319,(R (R Z6738 u34 34) u98 98),Z2319,Z2319⟩,(R u127 Z3153 127)⟩,⟨⟨Z485,(R (R Z4956 u76 76) u100 100),Z485,Z485⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5543 u90 90) u100 100),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u108 Z2492 108),Z7127,(R u108 Z2492 108),(R u108 Z2492 108)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z751 79),Z5072,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z5823,Z1786,Z1786⟩,⟨Z2688,(R (R Z7355 u34 34) u98 98),Z2688,Z2688⟩,Z3691⟩,⟨⟨(R u28 Z984 28),(R Z5228 u90 90),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2064,Z6244,Z2064,Z2064⟩,⟨(R u49 Z2930 49),(R (R (R Z7695 u34 34) u98 98) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,(R (R Z4084 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4244,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,Z5289,Z1046,Z1046⟩,⟨Z2133,Z6408,Z2133,Z2133⟩,⟨Z2991,(R (R Z7751 u34 34) u98 98),Z2991,Z2991⟩⟩,⟨⟨(R (R u70 Z298 70) u102 102),Z4658,(R (R u70 Z298 70) u102 102),(R (R u70 Z298 70) u102 102)⟩,⟨(R Z1285 u90 90),Z5410,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u38 Z2356 38),(R (R (R Z6796 u34 34) u88 88) u98 98),(R u38 Z2356 38),(R u38 Z2356 38)⟩,Z3215⟩,⟨⟨(R u15 Z621 15),(R Z4984 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1495,(R Z5580 u90 90),Z1495,Z1495⟩,⟨(R u113 Z2535 113),(R Z7188 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5114 u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1871,Z5854,Z1871,Z1871⟩,⟨Z2768,(R Z7459 u118 118),Z2768,Z2768⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4296,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1078,Z5311,Z1078,Z1078⟩,⟨(R u108 Z2175 108),(R (R Z6535 u34 34) u98 98),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u63 Z3037 63),Z7799,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u72 (R u70 Z392 70) 72),(R Z4919 u76 76),(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨(R u28 Z1302 28),Z5431,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2381,(R Z6867 u118 118),Z2381,Z2381⟩,(R u63 Z3241 63)⟩,⟨⟨Z694,(R Z5032 u76 76),Z694,Z694⟩,⟨Z1518,Z5636,Z1518,Z1518⟩,⟨(R u49 Z2597 49),Z7216,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3553⟩,⟨⟨(R Z915 u90 90),Z5186,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1998,Z5931,Z1998,Z1998⟩,⟨(R u127 Z2850 127),(R (R (R Z7523 u34 34) u88 88) u98 98),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3831⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4356,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1130,(R Z5332 u90 90),Z1130,Z1130⟩,⟨(R u108 Z2269 108),(R (R Z6560 u34 34) u98 98),(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u108 Z3105 108)⟩,⟨⟨(R u65 Z452 65),(R Z4939 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1390 u92 92),(R Z5514 u90 90),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7088 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3262 127)⟩,⟨⟨(R u15 Z732 15),(R Z5056 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5774 u100 100),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨Z2665,(R (R (R Z7255 u34 34) u98 98) u118 118),Z2665,Z2665⟩,Z3654⟩,⟨⟨Z966,Z5207,Z966,Z966⟩,⟨Z2030,Z6140,Z2030,Z2030⟩,⟨Z2902,Z7587,Z2902,Z2902⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4413 u90 90),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u32 Z1191 32),(R Z5375 u100 100),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2329,Z6749,Z2329,Z2329⟩,(R u127 Z3164 127)⟩,⟨⟨(R Z507 u76 76),(R Z4962 u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u28 Z1410 28),(R (R Z5548 u90 90) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u108 Z2498 108),(R (R Z7131 u34 34) u98 98),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u79 Z757 79),Z5081,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,Z5827,Z1791,Z1791⟩,⟨(R Z2697 u100 100),(R (R Z7361 u34 34) u98 98),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3704⟩,⟨⟨(R u28 Z988 28),(R Z5233 u90 90),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R (R Z2077 u100 100) u102 102),(R (R Z6256 u34 34) u98 98),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2946 113),(R Z7716 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩,(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4260 u90 90),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1053,Z5294,Z1053,Z1053⟩,⟨Z2142,Z6448,Z2142,Z2142⟩,⟨Z3002,(R (R Z7756 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4709,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u28 Z1290 28),Z5415,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u38 Z2362 38),(R (R Z6804 u88 88) u118 118),(R u38 Z2362 38),(R u38 Z2362 38)⟩,(R Z3224 u118 118)⟩,⟨⟨(R u79 Z646 79),(R Z4989 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,(R Z5584 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2540 113),Z7195,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3491⟩,⟨⟨Z885,(R Z5150 u100 100),Z885,Z885⟩,⟨Z1912,Z5863,Z1912,Z1912⟩,⟨Z2775,(R Z7490 u88 88),Z2775,Z2775⟩,Z3773⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4306,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1085,Z5315,Z1085,Z1085⟩,⟨Z2189,(R (R Z6540 u34 34) u98 98),Z2189,Z2189⟩,⟨(R u127 Z3050 127),Z7829,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z406,(R (R Z4923 u76 76) u90 90),Z406,Z406⟩,⟨Z1306,Z5484,Z1306,Z1306⟩,⟨Z2390,Z7040,Z2390,Z2390⟩,(R u127 Z3250 127)⟩,⟨⟨(R u70 Z702 70),(R Z5039 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1535,(R Z5669 u100 100),Z1535,Z1535⟩,⟨(R u113 Z2621 113),Z7226,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3595⟩,⟨⟨Z939,Z5193,Z939,Z939⟩,⟨Z2006,(R (R Z5991 u34 34) u98 98),Z2006,Z2006⟩,⟨Z2863,(R (R (R Z7528 u34 34) u88 88) u98 98),Z2863,Z2863⟩,Z3848⟩⟩,⟨⟨⟨Z139,(R Z4374 u90 90),Z139,Z139⟩,⟨(R Z1154 u31 31),(R Z5336 u90 90),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R (R Z6566 u34 34) u98 98),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,(R u108 Z3114 108)⟩,⟨⟨Z471,(R Z4945 u76 76),Z471,Z471⟩,⟨(R u28 Z1396 28),(R Z5518 u90 90),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7096,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 (R u32 Z3268 32) 63)⟩,⟨⟨(R u79 Z743 79),Z5061,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5780 u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2670,Z7265,Z2670,Z2670⟩,Z3672⟩,⟨⟨Z971,Z5215,Z971,Z971⟩,⟨Z2035,Z6168,Z2035,Z2035⟩,⟨(R (R Z2909 u88 88) u118 118),Z7612,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,(R Z4058 u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4419 u90 90),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1205 u8 8),(R Z5381 u100 100),(R Z1205 u8 8),(R Z1205 u8 8)⟩,⟨Z2340,(R (R Z6754 u34 34) u98 98),Z2340,Z2340⟩,Z3177⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4966 u76 76) u90 90),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1452,(R Z5563 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2515 49),(R (R Z7136 u34 34) u98 98),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3320⟩,⟨⟨(R u15 Z762 15),(R Z5088 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1813 u100 100),Z5833,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2706 49),(R Z7402 u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3718⟩,⟨⟨Z1000,Z5241,Z1000,Z1000⟩,⟨Z2105,(R (R Z6311 u34 34) u98 98),Z2105,Z2105⟩,⟨(R u113 Z2955 113),(R Z7732 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩,(R Z4114 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4276 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1064,Z5302,Z1064,Z1064⟩,⟨(R (R Z2157 u34 34) u44 44),Z6506,(R (R Z2157 u34 34) u44 44),(R (R Z2157 u34 34) u44 44)⟩,⟨Z3012,(R (R Z7765 u34 34) u98 98),Z3012,Z3012⟩⟩,⟨⟨(R u79 Z341 79),(R Z4905 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1294,(R Z5419 u90 90),Z1294,Z1294⟩,⟨(R u38 Z2366 38),(R (R Z6839 u34 34) u98 98),(R u38 Z2366 38),(R u38 Z2366 38)⟩,(R Z3228 u118 118)⟩,⟨⟨(R u79 Z657 79),(R (R Z5014 u76 76) u100 100),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 Z1504 32),(R Z5614 u100 100),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2546 49),(R Z7204 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3498⟩,⟨⟨Z889,(R Z5156 u100 100),Z889,Z889⟩,⟨(R Z1922 u102 102),Z5868,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2826 63),(R (R (R Z7512 u34 34) u88 88) u98 98),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3799⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4314 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1094,Z5321,Z1094,Z1094⟩,⟨(R u108 Z2218 108),(R (R Z6546 u34 34) u98 98),(R u108 Z2218 108),(R u108 Z2218 108)⟩,(R u127 Z3061 127)⟩,⟨⟨(R u65 Z434 65),(R Z4930 u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1343 28),Z5495,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2397,Z7046,Z2397,Z2397⟩,(R u127 Z3254 127)⟩,⟨⟨(R u70 Z712 70),(R Z5043 u76 76),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5762 u100 100),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2632 113),(R Z7246 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3617⟩,⟨⟨Z950,(R Z5198 u100 100),Z950,Z950⟩,⟨Z2015,Z6108,Z2015,Z2015⟩,⟨Z2878,(R Z7539 u88 88),Z2878,Z2878⟩,Z3861⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4394 u90 90),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1176 u88 88),(R Z5342 u100 100),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),Z6700,(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,(R u63 Z3128 63)⟩,⟨⟨Z480,(R Z4949 u76 76),Z480,Z480⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5525 u90 90),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2477 u44 44),Z7106,(R Z2477 u44 44),(R Z2477 u44 44)⟩,(R u63 Z3272 63)⟩,⟨⟨(R u79 Z747 79),Z5067,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5786 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,(R Z7290 u118 118),Z2680,Z2680⟩,Z3684⟩,⟨⟨(R u28 Z979 28),(R Z5222 u90 90),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u38 Z2042 38),(R (R Z6194 u34 34) u98 98),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u49 Z2914 49),(R (R Z7689 u34 34) u98 98),(R u49 Z2914 49),(R u49 Z2914 49)⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4494,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1259,Z5394,Z1259,Z1259⟩,⟨Z2345,Z6763,Z2345,Z2345⟩,Z3196⟩,⟨⟨(R u79 Z550 79),(R (R Z4972 u76 76) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1478,(R Z5569 u90 90),Z1478,Z1478⟩,⟨(R u113 Z2527 113),(R Z7156 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3357⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5100,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨Z1824,Z5843,Z1824,Z1824⟩,⟨(R u113 Z2739 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3739⟩,⟨⟨(R (R Z1018 u88 88) u92 92),Z5250,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2110,(R (R (R Z6364 u34 34) u88 88) u98 98),Z2110,Z2110⟩,⟨Z2965,(R (R Z7738 u34 34) u98 98),Z2965,Z2965⟩,(R Z4136 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27985 ok27985)
