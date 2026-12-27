import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s37678 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162407) (lf 127556167499880) (lf 90117)) (node (lf 778263) (lf 117660831875158) (lf 882798991627550762) (lf 778263)) (node (lf 98531217821735768159698950) (lf 15033860192) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1126030764498567338) (lf 860280996443275272) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9740205138888510980100) (lf 3457359) (lf 7748479262460251439112) (lf 9740205138888510980100)) (node (lf 1908921) (lf 1080987066810892384) (lf 1098979471933538360) (lf 1908921)) (node (lf 8781650092016033906830) (lf 138553498501216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724936103172250681444) (lf 105015306240020) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 3449251) (lf 9002839847275296391180) (lf 13892968591)) (node (lf 134153036562613) (lf 10201071640) (lf 1044950569250947154) (lf 134153036562613)) (node (lf 120410684874907) (lf 927841584031465526) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255332411) (lf 105014769844266) (lf 8255332411) (lf 8255332411))) (node (node (lf 1253401) (lf 10940022812) (lf 1044938474622779412) (lf 1253401)) (node (lf 9224227824150619963546) (lf 8264925057125391384604) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 1080983764853276744) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034785) (lf 107758515617860) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335435) (lf 3227955) (lf 7748263089678137262088) (lf 1335435)) (node (lf 8191210140627507527822) (lf 1080971125167358006) (lf 7231952437086679138354) (lf 8191210140627507527822)) (node (lf 1663051) (lf 12482838586) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 105012488011784) (lf 7449927727) (lf 7449927727))) (node (node (lf 9597722763) (lf 3391835) (lf 9002902895471056437256) (lf 9597722763)) (node (lf 25841409253391) (lf 8264843985735028801552) (lf 8560199080687033729084) (lf 25841409253391)) (node (lf 1728595) (lf 1080959575597252654) (lf 1728595) (lf 1728595)) (node (lf 139104664461493) (lf 115455096930324) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 9731940489) (lf 3506559) (lf 8560181039900245147660) (lf 9731940489)) (node (lf 135802102669463) (lf 1080962876816883736) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057693) (lf 9150666024534118629430) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 1044940128856637490) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 828750302635278472) (lf 11677491246) (lf 1098989367538040852) (lf 828750302635278472)) (node (lf 138551150198940) (lf 1134992876326354972) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 9298167931624653324364) (lf 1892455) (lf 1892455)) (node (lf 3260675) (lf 1004418178912763974) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9463472261) (lf 3375425) (lf 74774038609928) (lf 9463472261)) (node (lf 15100813457) (lf 113260637044808) (lf 945853784457363506) (lf 15100813457)) (node (lf 120410416439435) (lf 13690830920) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657386792662171752) (lf 860280996711710732) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887797105876965343236) (lf 3539297) (lf 801717702841499660) (lf 9887797105876965343236)) (node (lf 1433745) (lf 98965710766096) (lf 9002902928456405270596) (lf 1433745)) (node (lf 16376283332) (lf 1008906384169500726) (lf 16376283332) (lf 16376283332)) (node (lf 16577880279) (lf 860285396503117862) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161207443) (lf 927831143100301328) (lf 9003056020057410568204) (lf 14161207443)) (node (lf 1405189058262908952) (lf 7896125281440327368728) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1843297) (lf 1135019264605519936) (lf 1843297) (lf 1843297)) (node (lf 140754468946108) (lf 945860937456959544) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 14698111123) (lf 13691543628) (lf 7231952430489609371686) (lf 14698111123)) (node (lf 1597507) (lf 8265105201110486532124) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 9298239994716249522262) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 111057050501194) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 7453286321284087955464) (lf 10134560903)) (node (lf 12282355879) (lf 981897981551394894) (lf 882806688208945208) (lf 12282355879)) (node (lf 59929625468941) (lf 119860592590926) (lf 59929625468941) (lf 59929625468941)) (node (lf 8255332435) (lf 105012756447244) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 3285391) (lf 7231889365801174908940) (lf 1171471)) (node (lf 102816619585683) (lf 9298122862643030704144) (lf 1044943972181180486) (lf 102816619585683)) (node (lf 16711950551) (lf 131953475846216) (lf 16711950551) (lf 16711950551)) (node (lf 16712130805) (lf 105014501408806) (lf 16712130805) (lf 16712130805))) (node (node (lf 3691192343) (lf 89620398735384) (lf 97863783038996) (lf 3691192343)) (node (lf 67623924949035) (lf 9150666008041444212760) (lf 67623924949035) (lf 67623924949035)) (node (lf 876611) (lf 1117015860944044096) (lf 876611) (lf 876611)) (node (lf 2105535) (lf 105015977672764) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663781805736280084) (lf 107214464729134) (lf 945847188461338662) (lf 85837127663781805736280084)) (node (lf 15369609413) (lf 11677532206) (lf 15369609413) (lf 15369609413)) (node (lf 1117024664621465828) (lf 122608834625599) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3522841) (lf 115461539594322) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 155659) (lf 3162411) (lf 1099005860212703327) (lf 155659)) (node (lf 1319063) (lf 131954483036272) (lf 7453376411968333201450) (lf 1319063)) (node (lf 963883583311200390) (lf 102266795671606) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 68727060930637) (lf 1004403881100640264) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268844169) (lf 3195219) (lf 9002857859474782650376) (lf 10268844169)) (node (lf 32438747488267) (lf 1117024659922944112) (lf 7305793462074738245692) (lf 32438747488267)) (node (lf 16175079631) (lf 819754099905314862) (lf 16175079631) (lf 16175079631)) (node (lf 1675407239156768868) (lf 105015977410580) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 18143082815497) (lf 3187075) (lf 846753701934104588) (lf 18143082815497)) (node (lf 65424767508531) (lf 117657945423896) (lf 9003056058540317540434) (lf 65424767508531)) (node (lf 999919527894007962) (lf 1135007169977516086) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599019) (lf 1004403883919212594) (lf 16980599019) (lf 16980599019))) (node (node (lf 31338296188949) (lf 107214464581660) (lf 107758314094612) (lf 31338296188949)) (node (lf 68723839311931) (lf 918833290499686428) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 1135030259721961544) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 1044942872669577284) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3424567) (lf 9002641686692668473352) (lf 7158066364012550996100)) (node (lf 4362346525) (lf 927848738104918074) (lf 846774593728774194) (lf 4362346525)) (node (lf 58829979639883) (lf 131953878499386) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 1044909887320743944) (lf 16175194319) (lf 16175194319))) (node (node (lf 11476787339) (lf 3178845) (lf 909801898767892488) (lf 11476787339)) (node (lf 11142328850567594852390) (lf 102264245534736) (lf 8560235109484052758588) (lf 11142328850567594852390)) (node (lf 12470512453668972421186) (lf 927837185985019950) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2023543) (lf 14966030356) (lf 2023543) (lf 2023543))) (node (node (lf 1187977) (lf 10939924496) (lf 909804096717406220) (lf 1187977)) (node (lf 135801968320663) (lf 7527091320773662916632) (lf 135801968320663) (lf 135801968320663)) (node (lf 12839492374438441861148) (lf 8265069188806141919290) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70926889492541) (lf 1098976173398417458) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 3959660571) (lf 1597620) (lf 1098993765584617492) (lf 3959660571)) (node (lf 516155) (lf 1080949679992668188) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 8265105228598277226574) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 1044943978019749958) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3506497) (lf 747672311108517896) (lf 1105927)) (node (lf 1466531) (lf 123158389325896) (lf 1044932977333436466) (lf 1466531)) (node (lf 8634058123378647646346) (lf 15033172040) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175194345) (lf 1004403881369075724) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321394720907) (lf 3260771) (lf 909804095509004300) (lf 86321394720907)) (node (lf 16107552912) (lf 1008885487811166224) (lf 945863680062013508) (lf 16107552912)) (node (lf 12618104422856248672326) (lf 102266661503034) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16577650871) (lf 882810541465698342) (lf 16577650871) (lf 16577650871))) (node (node (lf 945853788618670227) (lf 981891930814890000) (lf 91265639432212) (lf 945853788618670227)) (node (lf 12416639129) (lf 9298077831044803428376) (lf 12416639129) (lf 12416639129)) (node (lf 12987084341976450695200) (lf 1117005965339246656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056879) (lf 1044957721445335096) (lf 1056879) (lf 1056879))) (node (node (lf 8043618171440365453450) (lf 14362894422) (lf 9002839861568947552294) (lf 8043618171440365453450)) (node (lf 680003) (lf 8855419025868775440412) (lf 680003) (lf 680003)) (node (lf 66527500755017) (lf 9298239996915272777818) (lf 66527500755017) (lf 66527500755017)) (node (lf 3457297) (lf 111063493083210) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 9002812823478508863496) (lf 13355835527)) (node (lf 15503646887) (lf 1117005970372755534) (lf 891813887463702584) (lf 15503646887)) (node (lf 13758931085) (lf 138552290541646) (lf 13758931085) (lf 13758931085)) (node (lf 16577896691) (lf 1044957718492545036) (lf 16577896691) (lf 16577896691))) (node (node (lf 3154239499) (lf 3457393) (lf 7305712370893166362636) (lf 3154239499)) (node (lf 8929061901273753084066) (lf 9298167898639304491024) (lf 9003056051943247773766) (lf 8929061901273753084066)) (node (lf 1843353) (lf 981896881033134156) (lf 1843353) (lf 1843353)) (node (lf 16712114409) (lf 1098969576328912934) (lf 16712114409) (lf 16712114409))) (node (node (lf 5838659591) (lf 918841536568459288) (lf 891813885987192852) (lf 5838659591)) (node (lf 103916399648923) (lf 102265050841116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990885) (lf 927853678659469384) (lf 1990885) (lf 1990885)) (node (lf 2056383) (lf 105015977803836) (lf 2056383) (lf 2056383))) (node (node (lf 846764701413228684) (lf 918841538044854318) (lf 1098969576329019430) (lf 846764701413228684)) (node (lf 1026932878448541828) (lf 123156980039726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7315742795) (lf 14966030399) (lf 7315742795) (lf 7315742795)) (node (lf 3359007) (lf 1098993765584724050) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 134155384815724) (lf 1204357)) (node (lf 1269911) (lf 107214598111286) (lf 8560199070791429079082) (lf 1269911)) (node (lf 57729259987013) (lf 113261912113206) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408012) (lf 891817738707189768) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1812045835) (lf 3342675) (lf 882780299929878536) (lf 1812045835)) (node (lf 102816082649227) (lf 5756068777307456864272) (lf 8560172059089269456956) (lf 102816082649227)) (node (lf 15101173905) (lf 819750794525327406) (lf 15101173905) (lf 15101173905)) (node (lf 16443662517) (lf 122608700391444) (lf 16443662517) (lf 16443662517))) (node (node (lf 1224996691971784712) (lf 3441021) (lf 7305793435686459179020) (lf 1224996691971784712)) (node (lf 65424633258023) (lf 136349643374616) (lf 134148204101724) (lf 65424633258023)) (node (lf 53332555817037) (lf 9150503894947532996662) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846315707) (lf 891817741525762098) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330428896601853558792) (lf 927848736091652124) (lf 108857825738772) (lf 10330428896601853558792)) (node (lf 1423205656265465884) (lf 9150404801462079504412) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 893029) (lf 8043744298613848326220) (lf 893029) (lf 893029)) (node (lf 17249018097) (lf 122608700719172) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 73733) (lf 3277113) (lf 828737101985120264) (lf 73733)) (node (lf 6509830169) (lf 1080971125435793466) (lf 882803390747803698) (lf 6509830169)) (node (lf 99740291233316286277107722) (lf 13690830912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 122604674187272) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 3342685) (lf 945830695786921992) (lf 13624500363)) (node (lf 11745452175) (lf 113259361976336) (lf 103361341521980) (lf 11745452175)) (node (lf 14698602707) (lf 8265069182209072152622) (lf 14698602707) (lf 14698602707)) (node (lf 8121147447) (lf 7248273428) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812111379) (lf 819744752043212816) (lf 945832893736435724) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 83567716073496) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794719) (lf 123151745351744) (lf 794719) (lf 794719)) (node (lf 68726792364093) (lf 860290895269298232) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959644171) (lf 12483584058) (lf 127550597431316) (lf 3959644171)) (node (lf 1564855) (lf 8043699236229295472668) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 9298140911126400680014) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 108858899685446) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 7305676339897124077576) (lf 4764803079)) (node (lf 19596607492) (lf 138551552344136) (lf 7305757431078695960632) (lf 19596607492)) (node (lf 59928551710789) (lf 113263388508236) (lf 59928551710789) (lf 59928551710789)) (node (lf 2105585) (lf 1004410478438940684) (lf 2105585) (lf 2105585))) (node (node (lf 112710479126669) (lf 3211625) (lf 76973061865484) (lf 112710479126669)) (node (lf 63225610002451) (lf 918813493921644560) (lf 1044942872938086468) (lf 63225610002451)) (node (lf 16577650887) (lf 117659824472128) (lf 16577650887) (lf 16577650887)) (node (lf 66528440295481) (lf 1004413778718703654) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10182728842672787832836) (lf 1116982327450206224) (lf 846770192460890132) (lf 10182728842672787832836)) (node (lf 136901614280857) (lf 9298086838244058185752) (lf 136901614280857) (lf 136901614280857)) (node (lf 17248821409) (lf 1080981565829988416) (lf 17248821409) (lf 17248821409)) (node (lf 974959) (lf 1098983324787834936) (lf 974959) (lf 974959))) (node (node (lf 51129237069845) (lf 15033983072) (lf 882796792604295206) (lf 51129237069845)) (node (lf 1728707) (lf 9150593952646429409308) (lf 1728707) (lf 1728707)) (node (lf 13282160193960349040712) (lf 9298276029010826690656) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195157) (lf 1098989367538212938) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3162443) (lf 7453313342881852227592) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 1080981569252753494) (lf 909828285973217336) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 136353804124246) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880275) (lf 1098983321835044876) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 3424627) (lf 6936804511016068513804) (lf 5301985295)) (node (lf 103916265447603) (lf 8043483061248158040088) (lf 945866979670638666) (lf 103916265447603)) (node (lf 1794139) (lf 981897980544761934) (lf 1794139) (lf 1794139)) (node (lf 17249018041) (lf 1004410480452206634) (lf 17249018041) (lf 17249018041))) (node (node (lf 12282175639) (lf 963877532842246168) (lf 1044936275599491092) (lf 12282175639)) (node (lf 138001394393243) (lf 113260167282716) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990887) (lf 1080976068271767624) (lf 1990887) (lf 1990887)) (node (lf 1958111) (lf 1004411581708681284) (lf 1958111) (lf 1958111))) (node (node (lf 103364630364300) (lf 1116999921649516590) (lf 7231952432688632627242) (lf 103364630364300)) (node (lf 56630687899719) (lf 12215287862) (lf 56630687899719) (lf 56630687899719)) (node (lf 8255266891) (lf 860264503768612872) (lf 8255266891) (lf 8255266891)) (node (lf 3490079) (lf 127558314950748) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3506479) (lf 6936606350433440595976) (lf 1204359)) (node (lf 1237135) (lf 963877534855512118) (lf 1044928579018391594) (lf 1237135)) (node (lf 1477237857281687620) (lf 131953610063926) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 7584211023) (lf 945860934235734024) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033287691) (lf 3473751) (lf 7453376393276635529224) (lf 5033287691)) (node (lf 1053937981793255562) (lf 7526956208386795044880) (lf 8560181066288524214332) (lf 1053937981793255562)) (node (lf 131955221430416) (lf 918829986595995694) (lf 131955221430416) (lf 131955221430416)) (node (lf 16712114405) (lf 111063492804628) (lf 16712114405) (lf 16712114405))) (node (node (lf 9731956873) (lf 3383707) (lf 882782500026875916) (lf 9731956873)) (node (lf 93696104730988573316399126) (lf 98966247571480) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398229021) (lf 8855401025763917086774) (lf 51133398229021) (lf 51133398229021)) (node (lf 9298289549712696230074) (lf 1004418177570586674) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12416393367) (lf 1080971123422527516) (lf 945866977925742612) (lf 12416393367)) (node (lf 139100905971869) (lf 963856087936139292) (lf 139100905971869) (lf 139100905971869)) (node (lf 16443580645) (lf 8265123241897275113548) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 909835989198389318) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 909801896485748744) (lf 4630618117)) (node (lf 10805813401) (lf 123156241842240) (lf 891810590002561074) (lf 10805813401)) (node (lf 113813212455051) (lf 15033172032) (lf 113813212455051) (lf 113813212455051)) (node (lf 1974385) (lf 105012755857420) (lf 1974385) (lf 1974385))) (node (node (lf 42333143932939) (lf 3440993) (lf 1044909887589253128) (lf 42333143932939)) (node (lf 16040452239) (lf 136349106503696) (lf 1098981670956924988) (lf 16040452239)) (node (lf 1728709) (lf 837769598329110582) (lf 1728709) (lf 1728709)) (node (lf 7986667575) (lf 134153237331988) (lf 7986667575) (lf 7986667575))) (node (node (lf 3422773267) (lf 79169334018064) (lf 1044912086343974924) (lf 3422773267)) (node (lf 66524816023607) (lf 1008889885857677336) (lf 66524816023607) (lf 66524816023607)) (node (lf 1843423) (lf 981896874993221696) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 1004410481391730744) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537361547) (lf 548928) (lf 7231925408891845099558) (lf 10537361547)) (node (lf 11806492703664705601592) (lf 9298077833243826683932) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911047) (lf 9298140915524447191126) (lf 16040911047) (lf 16040911047)) (node (lf 3178765) (lf 945866977925742655) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4764917767) (lf 3342661) (lf 765686710691774472) (lf 4764917767)) (node (lf 56628540203047) (lf 1008918479804039244) (lf 9002857885863061717048) (lf 56628540203047)) (node (lf 59928551710733) (lf 131955086458956) (lf 59928551710733) (lf 59928551710733)) (node (lf 7852679251) (lf 945860934504169484) (lf 7852679251) (lf 7852679251))) (node (node (lf 918813498284261508) (lf 3178861) (lf 7231871351402665394188) (lf 918813498284261508)) (node (lf 100617462112403) (lf 9150503874056812068880) (lf 8560199086184591867974) (lf 100617462112403)) (node (lf 9076798001593970114710) (lf 136351522422848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 105014501277734) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1243008891927830532) (lf 10939990040) (lf 828760191729549332) (lf 1243008891927830532)) (node (lf 33539064487979) (lf 9298140881439586730008) (lf 33539064487979) (lf 33539064487979)) (node (lf 827459) (lf 1080983764853276736) (lf 827459) (lf 827459)) (node (lf 2105595) (lf 909832140706365500) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 16643981379) (lf 891803991859052582) (lf 33537050976269)) (node (lf 11953832472922519257092) (lf 12081020974) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 136905372803303) (lf 122606687084582) (lf 136905372803303) (lf 136905372803303)) (node (lf 3326229) (lf 122609640112210) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 9002839845076273135624) (lf 13745036271621)) (node (lf 12416508041) (lf 1008926176385433690) (lf 945857084065988664) (lf 12416508041)) (node (lf 16040714443) (lf 136354072559706) (lf 16040714443) (lf 16040714443)) (node (lf 16309182643) (lf 91265840758804) (lf 16309182643) (lf 16309182643))) (node (node (lf 11745222795) (lf 3342709) (lf 7748461250260765179916) (lf 11745222795)) (node (lf 103366442524850) (lf 95667712540696) (lf 1098989367538188362) (lf 103366442524850)) (node (lf 50033349713947) (lf 1080987067951743072) (lf 50033349713947) (lf 50033349713947)) (node (lf 8389615731) (lf 105014769713194) (lf 8389615731) (lf 8389615731))) (node (node (lf 12282159239) (lf 1080953530968047640) (lf 891816085010481172) (lf 12282159239)) (node (lf 138001260044443) (lf 131951865233436) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 1008919572671742024) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 945863686705791044) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 12080930880) (lf 8560136020396645777450) (lf 270351)) (node (lf 98531217821735768226848834) (lf 13691682892) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943787) (lf 105012487421960) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 134148203970623) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 155653) (lf 3211559) (lf 127550597431391) (lf 155653)) (node (lf 778255) (lf 119859855130714) (lf 8560172049193664806954) (lf 778255)) (node (lf 127008023109831) (lf 16107602032) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129722712141) (lf 1004396184519131144) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9740205143286557491204) (lf 3490127) (lf 846751502910849032) (lf 9740205143286557491204)) (node (lf 1908873) (lf 1080987068958376032) (lf 1044936275868319800) (lf 1908873)) (node (lf 15101190349) (lf 136355548954736) (lf 15101190349) (lf 15101190349)) (node (lf 1675407239156768882) (lf 122607492284436) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 7600842263877932630150) (lf 3473785) (lf 7231970430594467725324) (lf 7600842263877932630150)) (node (lf 1499191) (lf 10201137176) (lf 115455969427538) (lf 1499191)) (node (lf 138003407855771) (lf 1008906378532094006) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255266875) (lf 93465736896554) (lf 8255266875) (lf 8255266875))) (node (node (lf 13745439023113) (lf 10469531676) (lf 103361341259796) (lf 13745439023113)) (node (lf 9224227823600260169882) (lf 9297942725255005323292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 1135026961187029064) (lf 1876069) (lf 1876069)) (node (lf 8658034753) (lf 122608700588100) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597579) (lf 3277107) (lf 630578720796672008) (lf 1597579)) (node (lf 1318945) (lf 1135014320695902262) (lf 828760194145517618) (lf 1318945)) (node (lf 50033081294923) (lf 112162668904506) (lf 50033081294923) (lf 50033081294923)) (node (lf 7449731119) (lf 74773166784520) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403029131) (lf 3440987) (lf 7748542312855034740744) (lf 10403029131)) (node (lf 61026049810471) (lf 95667175669776) (lf 909830486070214716) (lf 61026049810471)) (node (lf 63228026216531) (lf 1116988373153087534) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980549813) (lf 122609640030228) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805715085) (lf 3539327) (lf 891789699281633292) (lf 10805715085)) (node (lf 100617327796375) (lf 1116991673835913240) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718491165) (lf 918836583665762362) (lf 68725718491165) (lf 68725718491165)) (node (lf 70926889558125) (lf 1044957721042681906) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 13087653934) (lf 115454895603732) (lf 1269787)) (node (lf 138551150149788) (lf 918820090991411228) (lf 138551150149788) (lf 138551150149788)) (node (lf 7449944167) (lf 9150666036628746534988) (lf 7449944167) (lf 7449944167)) (node (lf 3285391) (lf 108864469696582) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 1098953083653881864) (lf 13221568645)) (node (lf 1008894837687255184) (lf 113262784528456) (lf 945853785531105330) (lf 1008894837687255184)) (node (lf 8634058124478226456770) (lf 13825065032) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1657395039200723052) (lf 860285394758287372) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9887797112474236461066) (lf 3162467) (lf 828739301008375820) (lf 9887797112474236461066)) (node (lf 1974447) (lf 1008905282241953808) (lf 909834883042984004) (lf 1974447)) (node (lf 1761367) (lf 1080963978207559734) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 1004400584578973734) (lf 16577880247) (lf 16577880247))) (node (node (lf 12013756563) (lf 927848735286345744) (lf 1098955282677858316) (lf 12013756563)) (node (lf 12416639157) (lf 8043699234030272217112) (lf 12416639157) (lf 12416639157)) (node (lf 70925010313249) (lf 963883575726948416) (lf 70925010313249) (lf 70925010313249)) (node (lf 139105000128700) (lf 1004418177973239864) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 12550627467) (lf 13825761358) (lf 7453313359374526644262) (lf 12550627467)) (node (lf 565315) (lf 8855401011470265925660) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 8855446081551400173658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 122609103241290) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 801715506637062152) (lf 11208302727)) (node (lf 11745419399) (lf 1008919579315667022) (lf 8560172056890246201400) (lf 11745419399)) (node (lf 13758980293) (lf 123159127523406) (lf 13758980293) (lf 13758980293)) (node (lf 8255332403) (lf 76972190040076) (lf 8255332403) (lf 8255332403))) (node (node (lf 1140973579) (lf 3375473) (lf 7305676342096147333132) (lf 1140973579)) (node (lf 133603213631667) (lf 8265123208911926280208) (lf 108858899660870) (lf 133603213631667)) (node (lf 15101255833) (lf 138550545711176) (lf 15101255833) (lf 15101255833)) (node (lf 16712130793) (lf 91266713640998) (lf 16712130793) (lf 16712130793))) (node (node (lf 5838675991) (lf 89620398800920) (lf 1098976173398310932) (lf 5838675991)) (node (lf 94905178124558541550665754) (lf 95667980976156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13060808272824844976194) (lf 1135030259721961536) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056439) (lf 122608163717180) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280076) (lf 878301994572759086) (lf 1044926379995136038) (lf 85837127663781805736280076)) (node (lf 13758931077) (lf 112161863598126) (lf 13758931077) (lf 13758931077)) (node (lf 1925227) (lf 108864469721158) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 115455969452114) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 9518817189505810874372) (lf 3195179) (lf 1099005867393450088) (lf 9518817189505810874372)) (node (lf 1319055) (lf 138551552802940) (lf 8560181056392919564330) (lf 1319055)) (node (lf 1035941177349128326) (lf 12214337590) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824881924623630630988) (lf 882810539452432392) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 684626317392527492) (lf 3227987) (lf 7305793433487435923464) (lf 684626317392527492)) (node (lf 58827831894059) (lf 1117024662070427760) (lf 7453367414664683094076) (lf 58827831894059)) (node (lf 15101190289) (lf 98967723966510) (lf 15101190289) (lf 15101190289)) (node (lf 139104933028083) (lf 122608163454996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10035172900632860393480) (lf 3219847) (lf 8560136003903971360780) (lf 10035172900632860393480)) (node (lf 31339772698647) (lf 119856968712216) (lf 1098993765584830546) (lf 31339772698647)) (node (lf 1126021967331868826) (lf 918834384642572342) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980599003) (lf 860290894866645042) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 878301993364799516) (lf 1044942872669356052) (lf 31337759285257)) (node (lf 68723570860061) (lf 1008905283047260188) (lf 68723570860061) (lf 68723570860061)) (node (lf 860261) (lf 1117024657037197384) (lf 860261) (lf 860261)) (node (lf 17249050873) (lf 1044957722250641476) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1089541) (lf 3473719) (lf 747672307484491784) (lf 1089541)) (node (lf 6509830173) (lf 963877535123947578) (lf 7305793456577180106802) (lf 6509830173)) (node (lf 99740291233317385855918146) (lf 136351925076026) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16175194287) (lf 1044957718224109576) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3244381) (lf 9002920909869565952008) (lf 13624270987)) (node (lf 11142328850567594852366) (lf 9664200720) (lf 945859283089244220) (lf 11142328850567594852366)) (node (lf 12470404365078690807826) (lf 1008901980485648430) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8121147507) (lf 127556167467028) (lf 8121147507) (lf 8121147507))) (node (node (lf 1319057) (lf 13087408144) (lf 8560199054298754662412) (lf 1319057)) (node (lf 7010591510958326464662) (lf 7600878297068635340824) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839492372788972978204) (lf 112155286896704) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 68727329366109) (lf 1098983324385181746) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6107144219) (lf 12215148598) (lf 127550328897556) (lf 6107144219)) (node (lf 516151) (lf 1134992876326420508) (lf 516151) (lf 516151)) (node (lf 7449927719) (lf 8855401038958056620110) (lf 7449927719) (lf 7449927719)) (node (lf 3350935) (lf 1044943972181205062) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 747672312182259720) (lf 1006706695)) (node (lf 2392068) (lf 131952334995528) (lf 9003056040948131495986) (lf 2392068)) (node (lf 8634058124478159274122) (lf 16107044936) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1974511) (lf 860290892316508172) (lf 1974511) (lf 1974511))) (node (node (lf 112709673787531) (lf 3309923) (lf 945832893064839180) (lf 112709673787531)) (node (lf 1466419) (lf 1080943082922835984) (lf 1044942872669552708) (lf 1466419)) (node (lf 12618104422856248672278) (lf 12080185408) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9150697582724241866934) (lf 882796792805621798) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15944596496403) (lf 1008913528579162128) (lf 91266713174036) (lf 15944596496403)) (node (lf 16711622839) (lf 7896134288639582126104) (lf 16711622839) (lf 16711622839)) (node (lf 1585337444088922144) (lf 1135020364117164096) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056863) (lf 105015709368376) (lf 1056863) (lf 1056863))) (node (node (lf 1286173) (lf 14631067738) (lf 7231970444888118886438) (lf 1286173)) (node (lf 1614019) (lf 9150566931048665137180) (lf 1614019) (lf 1614019)) (node (lf 66528037642341) (lf 9298276025712291807322) (lf 66528037642341) (lf 66528037642341)) (node (lf 3490065) (lf 111057922941002) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 6936804508817045258248) (lf 11208417415)) (node (lf 100617059360903) (lf 1135020368882270286) (lf 8560181064089500958776) (lf 100617059360903)) (node (lf 112713499443340) (lf 119861129461846) (lf 112713499443340) (lf 112713499443340)) (node (lf 16846332147) (lf 105012756578316) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 3482023) (lf 7748434228663000907788) (lf 5301723147)) (node (lf 8929043885775664726162) (lf 85772107743256) (lf 1098987168515063878) (lf 8929043885775664726162)) (node (lf 2039961) (lf 1008918478797406284) (lf 2039961) (lf 2039961)) (node (lf 136905641238713) (lf 1099000915765919782) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 927831143637172248) (lf 909828284765110292) (lf 5838921751)) (node (lf 138001394393267) (lf 10469507100) (lf 138001394393267) (lf 138001394393267)) (node (lf 1876163) (lf 963882476215304264) (lf 1876163) (lf 1876163)) (node (lf 2023663) (lf 1098983325056270396) (lf 2023663) (lf 2023663))) (node (node (lf 87971467575436) (lf 927848737299611694) (lf 801734198334734378) (lf 87971467575436)) (node (lf 1630279) (lf 131953073193006) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 127558314950719) (lf 7315742763) (lf 7315742763)) (node (lf 3408159) (lf 1099000918718709842) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 630578715964833800) (lf 1335429)) (node (lf 1269903) (lf 918841538581725238) (lf 909820590465564714) (lf 1269903)) (node (lf 40136939708425) (lf 117659958689846) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429788191944845590604) (lf 1004411577682149384) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 2885787659) (lf 3359063) (lf 8560172030501967134728) (lf 2885787659)) (node (lf 129205167055019) (lf 83572547584016) (lf 882808888305942588) (lf 129205167055019)) (node (lf 16175079569) (lf 7600878309163263246382) (lf 16175079569) (lf 16175079569)) (node (lf 139104933028069) (lf 108864469516308) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1224996691971768328) (lf 3506557) (lf 7453367388276404027404) (lf 1224996691971768328)) (node (lf 93694038668630720082395158) (lf 138548666662936) (lf 1099005860212736104) (lf 93694038668630720082395158)) (node (lf 68725987057755) (lf 9298077847537477845046) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598984) (lf 963877533110681628) (lf 1044943972181000212) (lf 10330428900450345598984)) (node (lf 103916399665309) (lf 85766739329052) (lf 103916399665309) (lf 103916399665309)) (node (lf 7852564549) (lf 8265105227498765598796) (lf 7852564549) (lf 7852564549)) (node (lf 17249018081) (lf 1098986074036666436) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 846751500763037704) (lf 4630585349)) (node (lf 4362346513) (lf 1116999922454822970) (lf 9002893911361545863218) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 13825065024) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911023) (lf 1098983321566609416) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 3318163) (lf 1044909887320719368) (lf 7453250302387237781643)) (node (lf 16040452267) (lf 117657408552976) (lf 1098981670956793916) (lf 16040452267)) (node (lf 14430134419) (lf 8265105211006091182126) (lf 14430134419) (lf 14430134419)) (node (lf 7986896983) (lf 12818677780) (lf 7986896983) (lf 7986896983))) (node (node (lf 3422724115) (lf 878301992559493136) (lf 8560235083095773691916) (lf 3422724115)) (node (lf 9076653868811560468630) (lf 918817891968090136) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778331) (lf 138546787188800) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 882806686598291512) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107127819) (lf 12482797626) (lf 1099005860212703252) (lf 6107127819)) (node (lf 1564847) (lf 8265060165114212745244) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 8855446074954330406990) (lf 16577798375) (lf 16577798375)) (node (lf 3260681) (lf 1098987173548294214) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 7453250292487068925960) (lf 2617368583)) (node (lf 19596607492) (lf 927853686511222860) (lf 7748479288848530505784) (lf 19596607492)) (node (lf 42336231399437) (lf 117661435084876) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990771) (lf 891817738975625228) (lf 1990771) (lf 1990771))) (node (node (lf 112710479093893) (lf 3260777) (lf 1098955282677137420) (lf 112710479093893)) (node (lf 1378164161762451474) (lf 7896125277042280857616) (lf 9003056050843736145988) (lf 1378164161762451474)) (node (lf 14430036119) (lf 119858847760448) (lf 14430036119) (lf 14430036119)) (node (lf 70926621122665) (lf 945860936248999974) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1243008891927830546) (lf 1116999919636250640) (lf 882798990016725012) (lf 1243008891927830546)) (node (lf 16711622809) (lf 8855401009271242670104) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 1117010363385823296) (lf 843877) (lf 843877)) (node (lf 974943) (lf 1099000916973879352) (lf 974943) (lf 974943))) (node (node (lf 18143888187405) (lf 16107462768) (lf 8560172046994641551398) (lf 18143888187405)) (node (lf 1613893) (lf 9298167905236374257692) (lf 1613893) (lf 1613893)) (node (lf 13282196222757368004680) (lf 105012756471820) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227925) (lf 115454895603775) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3244363) (lf 828737104401334280) (lf 1122313)) (node (lf 1515687) (lf 1080981571400237142) (lf 909828287046959160) (lf 1515687)) (node (lf 12322920488879339945998) (lf 138552827412566) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577880243) (lf 1098955282677751820) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 3178869) (lf 7231952416195958210572) (lf 9731956875)) (node (lf 134702591025331) (lf 8264843990133075312664) (lf 9002956974950468698186) (lf 134702591025331)) (node (lf 51133398278219) (lf 1008923976355545174) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712016057) (lf 891817740988891178) (lf 16712016057) (lf 16712016057))) (node (node (lf 14429659287) (lf 981891931351760920) (lf 101162317971476) (lf 14429659287)) (node (lf 102816351084699) (lf 117658213859356) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892547) (lf 1117004865827602504) (lf 1892547) (lf 1892547)) (node (lf 1958079) (lf 909834889686761540) (lf 1958079) (lf 1958079))) (node (node (lf 103364831715468) (lf 1135014320159031342) (lf 7453313361573549899818) (lf 103364831715468)) (node (lf 47833655336967) (lf 12483723322) (lf 47833655336967) (lf 47833655336967)) (node (lf 8255266859) (lf 630578720997998600) (lf 8255266859) (lf 8255266859)) (node (lf 3522847) (lf 12818677852) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1335431) (lf 3522863) (lf 7231754255613330292744) (lf 1335431)) (node (lf 1564823) (lf 981891933365026870) (lf 93465736871978) (lf 1564823)) (node (lf 1477220814650114056) (lf 136351656640566) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584210991) (lf 945830694914506760) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885902347) (lf 3490135) (lf 7748524298456525225992) (lf 2885902347)) (node (lf 1053944578863022218) (lf 8264825971336519286800) (lf 891816087560699964) (lf 1053944578863022218)) (node (lf 1080987069697327248) (lf 927837185984954414) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 136905641205941) (lf 111057050353684) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1187983) (lf 3408255) (lf 9002893890470824935436) (lf 1187983)) (node (lf 101717107957911) (lf 98966247637016) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 8265123229802647207990) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 97862709403698) (lf 2072701) (lf 2072701))) (node (node (lf 10805780617) (lf 1116999920441557020) (lf 111056849027092) (lf 10805780617)) (node (lf 103916332548252) (lf 981870486714056732) (lf 103916332548252) (lf 103916332548252)) (node (lf 15638241477) (lf 9150566957436944203852) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 909835982755938374) (lf 3187075) (lf 3187075)))) (node (node (node (lf 172037) (lf 3178813) (lf 945830694041583624) (lf 172037)) (node (lf 10805813393) (lf 131952334995520) (lf 9002902918560800620594) (lf 10805813393)) (node (lf 120410282221707) (lf 16107044928) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129856946281) (lf 76972189450252) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 42333143965709) (lf 3473761) (lf 9003056017858387312648) (lf 42333143965709)) (node (lf 131403384971431) (lf 138548129792016) (lf 7453376426261984362564) (lf 131403384971431)) (node (lf 2007251) (lf 100067638247478) (lf 2007251) (lf 2007251)) (node (lf 16712130803) (lf 134148203995156) (lf 16712130803) (lf 16712130803))) (node (node (lf 5570256915) (lf 89619861930000) (lf 76973062455308) (lf 5570256915)) (node (lf 66524279136281) (lf 1080947480969347096) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827035) (lf 1008918473160097856) (lf 1827035) (lf 1827035)) (node (lf 140754468946164) (lf 891817741928415288) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 12550643867) (lf 1597504) (lf 801731999311478822) (lf 12550643867)) (node (lf 96718788228421268288241696) (lf 7896134290838605381660) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911015) (lf 8855446079352376918102) (lf 16040911015) (lf 16040911015)) (node (lf 3195149) (lf 945866985240674378) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4765048839) (lf 3162439) (lf 6936777487219280986120) (lf 4765048839)) (node (lf 56628003266567) (lf 1117004870861127756) (lf 7305793459875714990136) (lf 56628003266567)) (node (lf 59929625468997) (lf 136353133035596) (lf 59929625468997) (lf 59929625468997)) (node (lf 7852679219) (lf 945832893937762316) (lf 7852679219) (lf 7852679219))) (node (node (lf 918820095555379338) (lf 3244397) (lf 747674510131773452) (lf 918820095555379338)) (node (lf 133602945179827) (lf 9298077826646756917264) (lf 945864779573641286) (lf 133602945179827)) (node (lf 1843415) (lf 138550545711168) (lf 1843415) (lf 1843415)) (node (lf 13872496543863466164280) (lf 122606687322150) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1237015) (lf 10201096216) (lf 882803388063301652) (lf 1237015)) (node (lf 67624059232307) (lf 8855446045267516456984) (lf 67624059232307) (lf 67624059232307)) (node (lf 876647) (lf 1117012562409111616) (lf 876647) (lf 876647)) (node (lf 2105591) (lf 945860937725395004) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 16644595832) (lf 891803992932794406) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 100067235512366) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712016103) (lf 105014769737770) (lf 16712016103) (lf 16712016103)) (node (lf 3375385) (lf 1044950575089516626) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209157) (lf 3359055) (lf 7231970428395444469768) (lf 40133852209157)) (node (lf 15637880999) (lf 1080983770423492698) (lf 9002956965054864048184) (lf 15637880999)) (node (lf 13893197967) (lf 138553095848026) (lf 13893197967) (lf 13893197967)) (node (lf 2007157) (lf 122606686879764) (lf 2007157) (lf 2007157))) (node (node (lf 13892706443) (lf 3252619) (lf 828739303424589836) (lf 13892706443)) (node (lf 1098981675520925874) (lf 12080840728) (lf 1044946171472969802) (lf 1098981675520925874)) (node (lf 104576584825608357357961242) (lf 1135030263480287328) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389615723) (lf 122606955757610) (lf 8389615723) (lf 8389615723))) (node (node (lf 14429642887) (lf 1080971123154092056) (lf 909830483788398612) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 136349911810076) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 981902372551442504) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 945863680263340100) (lf 8658067553) (lf 8658067553))) (node (node (lf 778273) (lf 13087703112) (lf 9002857878166480322602) (lf 778273)) (node (lf 98530627489893313900199942) (lf 13825900622) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16846250187) (lf 74773166194696) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 134153237332060) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 127558314983528) (lf 90119)) (node (lf 86441664369572614215221262) (lf 123157383241824) (lf 882798992701292586) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 16644472952) (lf 118211393151111) (lf 118211393151111)) (node (lf 68726792478797) (lf 860285394489851912) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10268778631) (lf 3539279) (lf 8560136001704948105224) (lf 10268778631)) (node (lf 127555698213000) (lf 1117015865977405536) (lf 9003056044246666379320) (lf 127555698213000)) (node (lf 16174932173) (lf 138554572243056) (lf 16174932173) (lf 16174932173)) (node (lf 1675405039932162148) (lf 105015708942356) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1187857) (lf 3506553) (lf 7453331359479384997900) (lf 1187857)) (node (lf 31339772796967) (lf 112160387203096) (lf 1098993765584699474) (lf 31339772796967)) (node (lf 138003407790235) (lf 1080963973643763766) (lf 138003407790235) (lf 138003407790235)) (node (lf 8255135803) (lf 1098983323848310826) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759301653) (lf 13087506460) (lf 891820483057057812) (lf 31337759301653)) (node (lf 1548349) (lf 819754098697355292) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1080987063388209224) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 1044942872669356095) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3326259) (lf 8559919828922833928200) (lf 1335443)) (node (lf 2214830105) (lf 102265520652346) (lf 9002839868166017318962) (lf 2214830105)) (node (lf 58829979623499) (lf 113262180548666) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194347) (lf 122604674056200) (lf 16175194347) (lf 16175194347))) (node (node (lf 11476770955) (lf 3490139) (lf 909801897694150664) (lf 11476770955)) (node (lf 61026049777679) (lf 12080775184) (lf 9002920938456868274236) (lf 61026049777679)) (node (lf 50033618214931) (lf 1135002771931004974) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443547829) (lf 12818546708) (lf 16443547829) (lf 16443547829))) (node (node (lf 1187981) (lf 734170311808974864) (lf 9002902897670079692812) (lf 1187981)) (node (lf 135801968418983) (lf 1135006072345427992) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861196) (lf 963872580610555962) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 70926889558109) (lf 105015306715186) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1946378259) (lf 1474723) (lf 1044950569250865172) (lf 1946378259)) (node (lf 1564735) (lf 981870486714122268) (lf 1564735) (lf 1564735)) (node (lf 7986815079) (lf 9298239989218691383372) (lf 7986815079) (lf 7986815079)) (node (lf 3293443) (lf 108858027245638) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 7231871349203642138632) (lf 13221601413)) (node (lf 1368227) (lf 117660831105096) (lf 1044932977064902706) (lf 1368227)) (node (lf 8043708269824413548682) (lf 14362001480) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1657395039200723048) (lf 1004400582834143244) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887797112474035109892) (lf 3195235) (lf 846753699786293260) (lf 9887797112474035109892)) (node (lf 16174669969) (lf 918813493921579024) (lf 8560199085085080240196) (lf 16174669969)) (node (lf 65426781003847) (lf 1116992775226589238) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 1004403883113906214) (lf 16577781975) (lf 16577781975))) (node (node (lf 14161240211) (lf 963859940119330832) (lf 828753594659684372) (lf 14161240211)) (node (lf 101717107974297) (lf 8265060162915189489688) (lf 101717107974297) (lf 101717107974297)) (node (lf 1585337444088922204) (lf 1008919572671742016) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 140754468896956) (lf 105015709237304) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 14698111115) (lf 13826023502) (lf 7748461264554416341030) (lf 14698111115)) (node (lf 581699) (lf 9298122869240100470812) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 9150593986731289870426) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 1044946177043005514) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 8560090965708674318344) (lf 13355786375)) (node (lf 15503581351) (lf 1080977171206242382) (lf 882806689282687032) (lf 15503581351)) (node (lf 13758980237) (lf 131955220676686) (lf 13758980237) (lf 13758980237)) (node (lf 7718199347) (lf 122604942491660) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 3408241) (lf 7453250294686092181516) (lf 3154255887)) (node (lf 133602945163411) (lf 9298140877041540218896) (lf 1098987168514932806) (lf 133602945163411)) (node (lf 16711868569) (lf 927853685504589900) (lf 16711868569) (lf 16711868569)) (node (lf 16712130745) (lf 122606687453222) (lf 16712130745) (lf 16712130745))) (node (node (lf 3691175955) (lf 107212584845336) (lf 846777889042399252) (lf 3691175955)) (node (lf 94905178124558541550600218) (lf 12080873500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 1117024657037197376) (lf 1892581) (lf 1892581)) (node (lf 2056431) (lf 1044938474622804028) (lf 2056431) (lf 2056431))) (node (node (lf 103914386186381) (lf 878304193596047406) (lf 91266713616422) (lf 103914386186381)) (node (lf 125907840311429) (lf 113261375242286) (lf 125907840311429) (lf 125907840311429)) (node (lf 7449976939) (lf 111063492976714) (lf 7449976939) (lf 7449976939)) (node (lf 3490077) (lf 122609640243282) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 134153237332076) (lf 1106053)) (node (lf 1564833) (lf 878304194132918326) (lf 7748542331546732412970) (lf 1564833)) (node (lf 1035945575395639430) (lf 12214403126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 13429788193594314408036) (lf 882780300131205128) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1138699) (lf 3277139) (lf 7453367386077380771848) (lf 1138699)) (node (lf 1342130966160039946) (lf 1135039060579942512) (lf 7748515319844572790844) (lf 1342130966160039946)) (node (lf 16174932113) (lf 918833291707645998) (lf 16174932113) (lf 16174932113)) (node (lf 136905641320629) (lf 107764957872148) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1224988445433233416) (lf 3391869) (lf 846753703007846412) (lf 1224988445433233416)) (node (lf 65424767508503) (lf 123155503644696) (lf 127550597431388) (lf 65424767508503)) (node (lf 1126021967331803290) (lf 7896125297933001785398) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16980598971) (lf 882810542271004722) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330320810210796666888) (lf 107212853280796) (lf 107759387836436) (lf 10330320810210796666888)) (node (lf 68723839311901) (lf 1135006072613863452) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 7896134317226884448332) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 107764958199876) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 872488965) (lf 3506487) (lf 765686706262409224) (lf 872488965)) (node (lf 2214797329) (lf 981891933633462330) (lf 882803389674061874) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 138550948364346) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040943823) (lf 105012488142856) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3277149) (lf 945830694713180168) (lf 11476885643)) (node (lf 11142328850567594819598) (lf 9664266256) (lf 9002956967253887303740) (lf 11142328850567594819598)) (node (lf 12470512451469747699730) (lf 7896125293534955274286) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8121147495) (lf 127550328922132) (lf 8121147495) (lf 8121147495))) (node (node (lf 1204243) (lf 878297594512916496) (lf 909804097791148044) (lf 1204243)) (node (lf 9076653869361651925158) (lf 8264961083723387158552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12839492374438441746460) (lf 113254932742208) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 68727329366077) (lf 1098976173398679602) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 3959644179) (lf 12214362166) (lf 7248510996) (lf 3959644179)) (node (lf 516143) (lf 7600977378459460927516) (lf 516143) (lf 516143)) (node (lf 7986798631) (lf 9298122896727891165262) (lf 7986798631) (lf 7986798631)) (node (lf 3408135) (lf 1044957722384859206) (lf 3408135) (lf 3408135)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 9002758780282980319240) (lf 1543577607)) (node (lf 2392164) (lf 131954482479176) (lf 1098976173398786098) (lf 2392164)) (node (lf 1679437) (lf 16643981384) (lf 1679437) (lf 1679437)) (node (lf 17248952553) (lf 882810539720867852) (lf 17248952553) (lf 17248952553))) (node (node (lf 112710479093899) (lf 3342691) (lf 76971988123660) (lf 112710479093899)) (node (lf 32439284424723) (lf 1116971880478670864) (lf 107759388033092) (lf 32439284424723)) (node (lf 12618104422856248573974) (lf 112162266251328) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2039929) (lf 1004410480183771174) (lf 2039929) (lf 2039929))) (node (node (lf 15944596496389) (lf 1080953530431176720) (lf 1098969576328445972) (lf 15944596496389)) (node (lf 12416622745) (lf 8265069170114444247064) (lf 12416622745) (lf 12416622745)) (node (lf 2105569) (lf 981902372551442496) (lf 2105569) (lf 2105569)) (node (lf 1007735) (lf 101162318291000) (lf 1007735) (lf 1007735))) (node (node (lf 15944730714125) (lf 14631329882) (lf 846767995585265702) (lf 15944730714125)) (node (lf 1630403) (lf 9298140883638609985564) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 9150666047623862812768) (lf 66528037642313) (lf 66528037642313)) (node (lf 3522833) (lf 122609103372362) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3490121) (lf 7231952413996934955016) (lf 13355901063)) (node (lf 127005875364007) (lf 981902379597906006) (lf 891813888537444408) (lf 127005875364007)) (node (lf 1695823) (lf 123159664394326) (lf 1695823) (lf 1695823)) (node (lf 16443662547) (lf 76973062479884) (lf 16443662547) (lf 16443662547))) (node (node (lf 3154239495) (lf 3506545) (lf 801717705660317708) (lf 3154239495)) (node (lf 8929061900174174208146) (lf 6715317487938654404632) (lf 945866978596896842) (lf 8929061900174174208146)) (node (lf 16711950489) (lf 1080976072835465292) (lf 16711950489) (lf 16711950489)) (node (lf 16712114361) (lf 882810541734133802) (lf 16712114361) (lf 16712114361))) (node (node (lf 10268893331) (lf 927848735823216664) (lf 945857082320945172) (lf 10268893331)) (node (lf 103916399583387) (lf 10469572636) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876131) (lf 981896874993221704) (lf 1876131) (lf 1876131)) (node (lf 2023647) (lf 891820491177246788) (lf 2023647) (lf 2023647))) (node (node (lf 103364831715482) (lf 1008913530592428078) (lf 9002812842170206535722) (lf 103364831715482)) (node (lf 47834058006599) (lf 136351119769646) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960523) (lf 127556167467103) (lf 7449960523) (lf 7449960523)) (node (lf 3440927) (lf 127556167467100) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597573) (lf 3440943) (lf 6567671468958578475016) (lf 1597573)) (node (lf 1564827) (lf 927841589735833654) (lf 9002920928561263624234) (lf 1564827)) (node (lf 57729259986953) (lf 119858981978166) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314358860) (lf 909832137216704520) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5033271307) (lf 3408215) (lf 882780301003620360) (lf 5033271307)) (node (lf 837765199679471754) (lf 810731505474273296) (lf 9002893916859104002108) (lf 837765199679471754)) (node (lf 131956429406412) (lf 8264961095818015064110) (lf 131956429406412) (lf 131956429406412)) (node (lf 16980582645) (lf 108858027065364) (lf 16980582645) (lf 16980582645))) (node (node (lf 9731956877) (lf 3539325) (lf 882782498953134092) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 783709902341521432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555816989) (lf 8265069186607118663734) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 909832140035276850) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428900450345582600) (lf 981891931620196380) (lf 108858899480596) (lf 10330428900450345582600)) (node (lf 139100906021045) (lf 918820090991345692) (lf 139100906021045) (lf 139100906021045)) (node (lf 958565) (lf 9150548943038434689100) (lf 958565) (lf 958565)) (node (lf 17248952545) (lf 1098986069003329604) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 882780298318872584) (lf 1409392645)) (node (lf 6509830161) (lf 10939334720) (lf 891810588928819250) (lf 6509830161)) (node (lf 120410416455883) (lf 14362001472) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040714415) (lf 1098953083654496264) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 3375457) (lf 74774039199752) (lf 1155085)) (node (lf 11745419407) (lf 123154966773776) (lf 1044938474891575356) (lf 11745419407)) (node (lf 16309248211) (lf 8855446057362144362542) (lf 16309248211) (lf 16309248211)) (node (lf 7986896951) (lf 7248535572) (lf 7986896951) (lf 7986896951))) (node (node (lf 5570207763) (lf 878304191582781456) (lf 945832894810177548) (lf 5570207763)) (node (lf 1515577) (lf 927825091357048856) (lf 1515577) (lf 1515577)) (node (lf 778327) (lf 927853678659469376) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 882810542673657912) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 6107389979) (lf 13087752250) (lf 134148204101652) (lf 6107389979)) (node (lf 35738222010401) (lf 8855355975473992138780) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257863) (lf 9150593980134220103758) (lf 15638257863) (lf 15638257863)) (node (lf 3293449) (lf 1098987168514957382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764852231) (lf 3260741) (lf 765686709618032648) (lf 4764852231)) (node (lf 1368103) (lf 963882483530252364) (lf 846777891189915704) (lf 1368103)) (node (lf 59929625469003) (lf 119860458373196) (lf 59929625469003) (lf 59929625469003)) (node (lf 7986913395) (lf 909832137485139980) (lf 7986913395) (lf 7986913395))) (node (node (lf 702640716170477700) (lf 3309929) (lf 6789149493632830849036) (lf 702640716170477700)) (node (lf 1378164162030886930) (lf 8043699229632225706000) (lf 1098986069003436100) (lf 1378164162030886930)) (node (lf 16577650839) (lf 123157382692928) (lf 16577650839) (lf 16577650839)) (node (lf 66528306077753) (lf 945847187588923430) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1243006692703223812) (lf 1135014318145765392) (lf 909820588183601172) (lf 1243006692703223812)) (node (lf 1116994424628740248) (lf 9298122867041077215256) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 876645) (lf 1135024762163740736) (lf 876645) (lf 876645)) (node (lf 909407) (lf 882810542942093372) (lf 909407) (lf 909407))) (node (node (lf 51129505521685) (lf 16107724912) (lf 882796793678037030) (lf 51129505521685)) (node (lf 55530505183301) (lf 9298239962830412316700) (lf 55530505183301) (lf 55530505183301)) (node (lf 13282196226605860044872) (lf 14965792788) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3277077) (lf 115461539463250) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3260747) (lf 8560117987306438590472) (lf 13745036271623)) (node (lf 1368201) (lf 1117010368419266646) (lf 9002920936257845018680) (lf 1368201)) (node (lf 12322920488879339913230) (lf 123159932829786) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315731) (lf 1099000914021089292) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 3277173) (lf 7305739392490930634764) (lf 9731956871)) (node (lf 134702859460787) (lf 9150287705672744402968) (lf 1044946171204436042) (lf 134702859460787)) (node (lf 67626206978123) (lf 1135024765922148438) (lf 67626206978123) (lf 67626206978123)) (node (lf 9445854497302812360888) (lf 909832139498405930) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282159251) (lf 1008895936929988632) (lf 1098979471933243412) (lf 12282159251)) (node (lf 138001260109995) (lf 119857237147676) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892515) (lf 1135019264605519944) (lf 1892515) (lf 1892515)) (node (lf 9445859000902036996286) (lf 909834883244310596) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 270363) (lf 107214598996022) (lf 828755796099006506) (lf 270363)) (node (lf 47834057990151) (lf 1474624) (lf 47834057990151) (lf 47834057990151)) (node (lf 7181262891) (lf 1004379691844468744) (lf 7181262891) (lf 7181262891)) (node (lf 3178789) (lf 7248535644) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597575) (lf 3162419) (lf 7305541231908302716936) (lf 1597575)) (node (lf 1826967) (lf 1008913531129298998) (lf 9003056036550084984874) (lf 1826967)) (node (lf 1477237857281687560) (lf 138550679928886) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449960527) (lf 1004418174752014344) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033385995) (lf 3539287) (lf 891787499184635912) (lf 5033385995)) (node (lf 8633913991695749628042) (lf 85771570872336) (lf 7748542341442337062972) (lf 8633913991695749628042)) (node (lf 131956429406352) (lf 963865983540789294) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712114357) (lf 122609103093780) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520417976457) (lf 3441023) (lf 7748524300655548481548) (lf 88520417976457)) (node (lf 135802102669491) (lf 918833290231250968) (lf 135802102669491) (lf 135802102669491)) (node (lf 68725987057741) (lf 8855446061760190873654) (lf 68725987057741) (lf 68725987057741)) (node (lf 68727732084845) (lf 105015306584114) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12416458905) (lf 1135014318951071772) (lf 1044946171204288532) (lf 12416458905)) (node (lf 138551150198964) (lf 1008892084880932892) (lf 138551150198964) (lf 138551150198964)) (node (lf 16443547845) (lf 9298140910026889052236) (lf 16443547845) (lf 16443547845)) (node (lf 3219847) (lf 945864786217418822) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 74772964868104) (lf 4630683653)) (node (lf 15100813469) (lf 131948912074816) (lf 909824987438334002) (lf 15100813469)) (node (lf 129206375243915) (lf 16643981376) (lf 129206375243915) (lf 129206375243915)) (node (lf 70926084186217) (lf 122604941901836) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 42333143932933) (lf 3490145) (lf 1098953083654602760) (lf 42333143932933)) (node (lf 131403384971407) (lf 819754097892048912) (lf 891820484533469252) (lf 131403384971407)) (node (lf 16443400389) (lf 100067638313014) (lf 16443400389) (lf 16443400389)) (node (lf 16712130791) (lf 134155384815636) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570453523) (lf 107212047974416) (lf 1098955282677727244) (lf 5570453523)) (node (lf 66524816023577) (lf 918817891968155672) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 1080976068271767616) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975676) (lf 1004411580903374904) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14698127515) (lf 1335368) (lf 801732000385220646) (lf 14698127515)) (node (lf 11806492703664705601568) (lf 8043708243428550230044) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781959) (lf 9150593984532266614870) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 945866978798223434) (lf 3244301) (lf 3244301)))) (node (node (node (lf 79187223900077411688054791) (lf 3211591) (lf 7231925392399170682888) (lf 79187223900077411688054791)) (node (lf 1324114368627269638) (lf 1135019269370642508) (lf 7453367412465659838520) (lf 1324114368627269638)) (node (lf 51132458639373) (lf 138552156323916) (lf 51132458639373) (lf 51132458639373)) (node (lf 7986896979) (lf 1004418175020449804) (lf 7986896979) (lf 7986896979))) (node (node (lf 918820095354028164) (lf 3260781) (lf 747674511205515276) (lf 918820095354028164)) (node (lf 102816485367955) (lf 7896134284241535614992) (lf 8560235114981610897478) (lf 102816485367955)) (node (lf 2040023) (lf 112162266251336) (lf 2040023) (lf 2040023)) (node (lf 13872528070710259417144) (lf 1044926379995160614) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1677910035) (lf 13087473688) (lf 909824986230177812) (lf 1677910035)) (node (lf 33539064422427) (lf 9150593950447406153752) (lf 33539064422427) (lf 33539064422427)) (node (lf 942183) (lf 1135026961187029056) (lf 942183) (lf 942183)) (node (lf 2105583) (lf 1004418178241675324) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 16912769148) (lf 909818390368567334) (lf 51131384569877)) (node (lf 11953940559313576148996) (lf 102266258800686) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016101) (lf 105015306608690) (lf 16712016101) (lf 16712016101)) (node (lf 3424537) (lf 1044950569250971730) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 7305757404690416893960) (lf 40133852274697)) (node (lf 15637733513) (lf 1117012567442522202) (lf 1044936275599786040) (lf 15637733513)) (node (lf 16040714439) (lf 131956428636256) (lf 16040714439) (lf 16040714439)) (node (lf 68727597867123) (lf 105014769303572) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 11745222791) (lf 3375481) (lf 8560117989505461846028) (lf 11745222791)) (node (lf 134152768102578) (lf 100065759117336) (lf 9003056054142271029322) (lf 134152768102578)) (node (lf 104576584825608357357895706) (lf 100060390490166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 1044940128319766570) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 1116999920173121560) (lf 945859281344233492) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 138548935098396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 1080981565829988424) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 1004418178778546244) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 112163273736268) (lf 7305793452179133595690) (lf 221199)) (node (lf 98531217785703672605851654) (lf 14362771542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846250155) (lf 122604673466376) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 134148203995228) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 155655) (lf 3326247) (lf 1099005865245966440) (lf 155655)) (node (lf 1319067) (lf 123158390014048) (lf 9002893906963499352106) (lf 1319067)) (node (lf 1035945575865442498) (lf 16912908412) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 68727060930661) (lf 1004400582565707784) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10268778629) (lf 3162451) (lf 846751503984590856) (lf 10268778629)) (node (lf 1400875) (lf 1135030264486920288) (lf 1098979471933669432) (lf 1400875)) (node (lf 13893214353) (lf 138555109113976) (lf 13893214353) (lf 13893214353)) (node (lf 1675407238955417700) (lf 122607894986772) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 9346855575561) (lf 3539321) (lf 7748479264659274694668) (lf 9346855575561)) (node (lf 31339772796951) (lf 113259898847256) (lf 1044950569519480914) (lf 31339772796951)) (node (lf 1126021967331868874) (lf 1116992771199598646) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599027) (lf 860288695843356722) (lf 16980599027) (lf 16980599027))) (node (node (lf 18143619751945) (lf 878297595318222876) (lf 909834881834975252) (lf 18143619751945)) (node (lf 35738222026781) (lf 98966516006940) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1117015860944044104) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 1044942878508122180) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3359031) (lf 630578721870413832) (lf 1597587)) (node (lf 2214830097) (lf 107214866546746) (lf 8560136024794692288562) (lf 2214830097)) (node (lf 50032947060747) (lf 123157785346106) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194343) (lf 1044940126038065160) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624254603) (lf 3539291) (lf 8560199052099731406856) (lf 13624254603)) (node (lf 11142112669538808283150) (lf 100065222246416) (lf 945859282015502396) (lf 11142112669538808283150)) (node (lf 63227757748243) (lf 918829986596061230) (lf 63227757748243) (lf 63227757748243)) (node (lf 9298276040563618513076) (lf 6376095764) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10805715081) (lf 878287698908119056) (lf 7748542315054057996300) (lf 10805715081)) (node (lf 135801968418967) (lf 819738699360550936) (lf 135801968418967) (lf 135801968418967)) (node (lf 12839366271999406604316) (lf 918836583665827898) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 70926889492573) (lf 122607492759602) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 1946378251) (lf 1474627) (lf 115455969345556) (lf 1946378251)) (node (lf 532543) (lf 1008892084880998428) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 9298276018015710412876) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 122608834805830) (lf 3318163) (lf 3318163)))) (node (node (node (lf 107761535877253) (lf 3473729) (lf 7748380183268449107976) (lf 107761535877253)) (node (lf 1400995) (lf 119859854393416) (lf 1098976173398655026) (lf 1400995)) (node (lf 8634004080183119200394) (lf 14630469704) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1657395039200706664) (lf 860288693293219852) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797112474236461060) (lf 3228003) (lf 882782497342128140) (lf 9887797112474236461060)) (node (lf 1974417) (lf 981863889644290064) (lf 909834884116725828) (lf 1974417)) (node (lf 47834326425623) (lf 1135007173736103990) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 860290894061338662) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161436819) (lf 963877532305375248) (lf 882796790993436692) (lf 14161436819)) (node (lf 136901614297269) (lf 9150503878454858579992) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585320401457348640) (lf 1080977167783411776) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1056887) (lf 1044940129259290680) (lf 1056887) (lf 1056887))) (node (node (lf 14698373275) (lf 14362632278) (lf 828753597075750950) (lf 14698373275)) (node (lf 614467) (lf 8265123215508996046876) (lf 614467) (lf 614467)) (node (lf 66528037642343) (lf 9298167939321234718810) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 1044957722653294666) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208351879) (lf 3375433) (lf 801715507710803976) (lf 11208351879)) (node (lf 12282290311) (lf 1080977173353726030) (lf 9002893914660080746552) (lf 12282290311)) (node (lf 112713566560397) (lf 136353267253326) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395719213236274) (lf 1044940126306500620) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5301739535) (lf 3441009) (lf 6936777489418304241676) (lf 5301739535)) (node (lf 6863008549520194945170) (lf 9150593946049359642640) (lf 1044943972449714246) (lf 6863008549520194945170)) (node (lf 2040033) (lf 963882482523619404) (lf 2040033) (lf 2040033)) (node (lf 17249018101) (lf 1098983323579875366) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659603) (lf 918823944382414872) (lf 882806686598234132) (lf 5838659603)) (node (lf 103916399648939) (lf 100066027552796) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 1135039055815114816) (lf 1925349) (lf 1925349)) (node (lf 2056415) (lf 1044940129527726140) (lf 2056415) (lf 2056415))) (node (node (lf 103914654638221) (lf 107214061240366) (lf 1098969576328888358) (lf 103914654638221)) (node (lf 15369543813) (lf 117659421818926) (lf 15369543813) (lf 15369543813)) (node (lf 8255283307) (lf 115461539487826) (lf 8255283307) (lf 8255283307)) (node (lf 3522845) (lf 1098993770618060882) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 134148204101727) (lf 1138821)) (node (lf 1826977) (lf 100066497462326) (lf 909820589391822890) (lf 1826977)) (node (lf 8486466157489704943750) (lf 112162400469046) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13429734148749317144652) (lf 1004410478170505224) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1006739467) (lf 3293523) (lf 7748515291257270468616) (lf 1006739467)) (node (lf 1342130966965346314) (lf 1135043458626453624) (lf 882808887232200764) (lf 1342130966965346314)) (node (lf 16175079629) (lf 1008905284255219758) (lf 16175079629) (lf 16175079629)) (node (lf 16980549875) (lf 107758515421204) (lf 16980549875) (lf 16980549875))) (node (node (lf 1224996691971784716) (lf 3416479) (lf 9002857861673805905932) (lf 1224996691971784716)) (node (lf 30239992635415) (lf 131951596797976) (lf 1099005860212703324) (lf 30239992635415)) (node (lf 9224371956382669815962) (lf 8265060179407863906358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315739) (lf 1004410480989077554) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345598996) (lf 918841536836894748) (lf 1098986069003108372) (lf 10330428900450345598996)) (node (lf 1423205656064114716) (lf 819740898383806492) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315693637) (lf 8043708269816829296716) (lf 7315693637) (lf 7315693637)) (node (lf 17249050849) (lf 107759388057668) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1409359877) (lf 3522871) (lf 801715503818244104) (lf 1409359877)) (node (lf 4362346521) (lf 1008913531397734458) (lf 8560172053591711318066) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 589888) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 74774039224328) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3293533) (lf 8560235080896750436360) (lf 13624369291)) (node (lf 11745452199) (lf 112159850332176) (lf 1044938474623041596) (lf 11745452199)) (node (lf 12470512453668770955282) (lf 9150503890549486485550) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8121147479) (lf 127558314950676) (lf 8121147479) (lf 8121147479))) (node (node (lf 1543675923) (lf 107214464483344) (lf 9002920912068589207564) (lf 1543675923)) (node (lf 9076653869361651925142) (lf 8855256894083166552088) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 119852807815232) (lf 1826911) (lf 1826911)) (node (lf 68727329235005) (lf 1099000916571226162) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6107127827) (lf 13087719478) (lf 134148203970580) (lf 6107127827)) (node (lf 1564859) (lf 7896125283639350624284) (lf 1564859) (lf 1564859)) (node (lf 6912794663) (lf 8265123242996786741326) (lf 6912794663) (lf 6912794663)) (node (lf 3457287) (lf 108864469827654) (lf 3457287) (lf 3457287)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 7231889363602151653384) (lf 2617319431)) (node (lf 19596607492) (lf 136352529055816) (lf 7231970454783723536440) (lf 19596607492)) (node (lf 51132458688581) (lf 16912449608) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974505) (lf 882782499154460684) (lf 1974505) (lf 1974505))) (node (node (lf 86321394720901) (lf 3178857) (lf 1044912086343385100) (lf 86321394720901)) (node (lf 63225878470707) (lf 1134986279256588304) (lf 1098986069003305028) (lf 63225878470707)) (node (lf 14430134471) (lf 113261777895488) (lf 14430134471) (lf 14430134471)) (node (lf 66528440393833) (lf 1004411579695415334) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10182728842672787832836) (lf 1080971122617221136) (lf 828755793682972692) (lf 10182728842672787832836)) (node (lf 16711622837) (lf 9150512885654113337368) (lf 16711622837) (lf 16711622837)) (node (lf 1843361) (lf 1008923970718318656) (lf 1843361) (lf 1843361)) (node (lf 1007727) (lf 122607895412792) (lf 1007727) (lf 1007727))) (node (node (lf 33537051025429) (lf 15033720928) (lf 846767996659007526) (lf 33537051025429)) (node (lf 1663171) (lf 8855446047466539712540) (lf 1663171) (lf 1663171)) (node (lf 13282196226605860044900) (lf 9298240000213807661152) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178773) (lf 1098989372571549770) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 7305739390291907379208) (lf 13356032135)) (node (lf 127005338427527) (lf 1008923977362178134) (lf 9002902921859335503928) (lf 127005338427527)) (node (lf 61028197556295) (lf 131955757547606) (lf 61028197556295) (lf 61028197556295)) (node (lf 16443662515) (lf 122604942622732) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 3539313) (lf 9002812825677532119052) (lf 5301723143)) (node (lf 8929061901273685835922) (lf 702645109048705048) (lf 8560235117180634153034) (lf 8929061901273685835922)) (node (lf 136354475983000) (lf 1135019268364009548) (lf 136354475983000) (lf 136354475983000)) (node (lf 17249018089) (lf 882798991828877354) (lf 17249018089) (lf 17249018089))) (node (node (lf 10268893319) (lf 963859940656201752) (lf 101161244229652) (lf 10268893319)) (node (lf 138001394393259) (lf 112160655638556) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925351) (lf 1008918473160097864) (lf 1925351) (lf 1925351)) (node (lf 2023615) (lf 891820484734795844) (lf 2023615) (lf 2023615))) (node (node (lf 846764701413228684) (lf 1080971124630487086) (lf 6936804527508742930474) (lf 846764701413228684)) (node (lf 43435608825863) (lf 138550143057966) (lf 43435608825863) (lf 43435608825863)) (node (lf 7449960491) (lf 134153237332063) (lf 7449960491) (lf 7449960491)) (node (lf 3473695) (lf 127550328922204) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3457327) (lf 6789032397843495747592) (lf 1138823)) (node (lf 1826971) (lf 927848737836482614) (lf 945849386410852394) (lf 1826971)) (node (lf 57729259970569) (lf 123157516910646) (lf 57729259970569) (lf 57729259970569)) (node (lf 1957999) (lf 1004413776705437704) (lf 1957999) (lf 1957999))) (node (node (lf 2885804043) (lf 3424599) (lf 9002893888271801679880) (lf 2885804043)) (node (lf 1053944579064422562) (lf 684626312492679184) (lf 891816086486958140) (lf 1053944579064422562)) (node (lf 123159128408208) (lf 95662343979054) (lf 123159128408208) (lf 123159128408208)) (node (lf 139104933028021) (lf 122608834625556) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 9731956877) (lf 3359103) (lf 8560172032700990390284) (lf 9731956877)) (node (lf 93696104730989123407757334) (lf 819754098428919832) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 9150512902146787754038) (lf 68725718605901) (lf 68725718605901)) (node (lf 16846119099) (lf 945860937054306354) (lf 16846119099) (lf 16846119099))) (node (node (lf 10268893321) (lf 1008913529384468508) (lf 1098987168514752532) (lf 10268893321)) (node (lf 139100906021021) (lf 927827290380304412) (lf 139100906021021) (lf 139100906021021)) (node (lf 827461) (lf 9298122895628379537484) (lf 827461) (lf 827461)) (node (lf 1157563659344281824) (lf 1099000917779185732) (lf 1157563659344281824) (lf 1157563659344281824)))) (node (node (node (lf 106501) (lf 3506491) (lf 891787497707831304) (lf 106501)) (node (lf 6510092321) (lf 113260637044800) (lf 8560181060790966075442) (lf 6510092321)) (node (lf 129206509478091) (lf 14630469696) (lf 129206509478091) (lf 129206509478091)) (node (lf 8855513644349823500462) (lf 1099000913752653832) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 42332338626571) (lf 3408225) (lf 1098953083654471688) (lf 42332338626571)) (node (lf 16040452263) (lf 131951059927056) (lf 9003056046445689634876) (lf 16040452263)) (node (lf 8929206034056095482002) (lf 9150593962542034059310) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986798679) (lf 14966161428) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570224147) (lf 89619861864464) (lf 9002956940865608237068) (lf 5570224147)) (node (lf 35737953558553) (lf 963853888912883736) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 963882476215304256) (lf 778319) (lf 778319)) (node (lf 139105067245757) (lf 882806688410271800) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10537361555) (lf 1335360) (lf 7453250308979743342630) (lf 10537361555)) (node (lf 11806208975238779568160) (lf 9150503880653881835548) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257831) (lf 8265123247394833252438) (lf 15638257831) (lf 15638257831)) (node (lf 3326217) (lf 1099000917913403462) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 8560054936911655288840) (lf 2617434119)) (node (lf 30239724199943) (lf 981896882039767116) (lf 846777892263657528) (lf 30239724199943)) (node (lf 51132458688525) (lf 123158993305676) (lf 51132458688525) (lf 51132458688525)) (node (lf 8255348851) (lf 1004413776973873164) (lf 8255348851) (lf 8255348851))) (node (node (lf 7526974222789667537028) (lf 3342697) (lf 6936723446222775697420) (lf 7526974222789667537028)) (node (lf 102816619602099) (lf 8265060158517142978576) (lf 909835982554611782) (lf 102816619602099)) (node (lf 135804116066455) (lf 131953475846208) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710259515496) (lf 1004418176765280294) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1243008891726479364) (lf 878287699444989976) (lf 1098971775351734292) (lf 1243008891726479364)) (node (lf 1531963) (lf 8265123213309972791320) (lf 1531963) (lf 1531963)) (node (lf 942181) (lf 1008926169741606976) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 1004410481660166204) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129505521677) (lf 16644333688) (lf 9002893904764476096550) (lf 51129505521677)) (node (lf 11953940561512800755778) (lf 9298275991627431346204) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 13282196226605860028488) (lf 12818571284) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3293461) (lf 115455097012306) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852209159) (lf 3293515) (lf 828737105475076104) (lf 40133852209159)) (node (lf 1908903) (lf 1135024766928781398) (lf 945857082992246840) (lf 1908903)) (node (lf 13893198023) (lf 131956025983066) (lf 13893198023) (lf 13893198023)) (node (lf 16846315699) (lf 105014500835348) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892722831) (lf 3309941) (lf 7453313345080875483148) (lf 13892722831)) (node (lf 134702859493557) (lf 9297861658262689251352) (lf 111057922916426) (lf 134702859493557)) (node (lf 51133398212635) (lf 1008926175378800730) (lf 51133398212635) (lf 51133398212635)) (node (lf 2056315) (lf 945860936517435434) (lf 2056315) (lf 2056315))) (node (node (lf 14429642899) (lf 1008913529116033048) (lf 882808885621522452) (lf 14429642899)) (node (lf 138001260109979) (lf 123155772080156) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990891) (lf 963883575726948424) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 1004413780731969604) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 107214867431482) (lf 9002839863767970807850) (lf 270359)) (node (lf 56630687883271) (lf 1474632) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 74771018711048) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 14966161500) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204363) (lf 3195187) (lf 7453115184498247565320) (lf 1204363)) (node (lf 1564815) (lf 1080963977066709046) (lf 6936804531906789441586) (lf 1564815)) (node (lf 1477237857281671176) (lf 12482773050) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 7449960495) (lf 74772965220360) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033517067) (lf 3359067) (lf 891787500258377736) (lf 5033517067)) (node (lf 1433647) (lf 702640711002193936) (lf 909830484996472892) (lf 1433647)) (node (lf 131956429389968) (lf 1008901980485582894) (lf 131956429389968) (lf 131956429389968)) (node (lf 16980549861) (lf 115461539381268) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731940489) (lf 3473791) (lf 891789698207891468) (lf 9731940489)) (node (lf 101717107859607) (lf 1008905282778824728) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332555702301) (lf 9150593966940080570422) (lf 53332555702301) (lf 53332555702301)) (node (lf 68727732084829) (lf 122607492628530) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12416393353) (lf 11678277678) (lf 111057922768916) (lf 12416393353)) (node (lf 1135011022429913244) (lf 1116978477548437532) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 134155989721284) (lf 8855446073854818779212) (lf 134155989721284) (lf 134155989721284)) (node (lf 3227907) (lf 945864779774967878) (lf 3227907) (lf 3227907)))) (node (node (node (lf 565253) (lf 3350935) (lf 1044909887320129544) (lf 565253)) (node (lf 10805780625) (lf 112163272884296) (lf 9002920932959310135346) (lf 10805780625)) (node (lf 129207314800843) (lf 16912449600) (lf 129207314800843) (lf 129207314800843)) (node (lf 13577380161132323242088) (lf 1004393985764278284) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 747674506507747340) (lf 81000833945388945089052676)) (node (lf 8781505959233624260750) (lf 98965710700560) (lf 891820485607211076) (lf 8781505959233624260750)) (node (lf 2007237) (lf 918834391621926966) (lf 2007237) (lf 2007237)) (node (lf 16712130743) (lf 1004396186532397094) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 1044912086612508684) (lf 12013723795)) (node (lf 1405158271937331224) (lf 1134990677303164952) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1827023) (lf 1117004865827602496) (lf 1827023) (lf 1827023)) (node (lf 1153060609606975676) (lf 1004413779926663224) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550627475) (lf 1597512) (lf 9002812839971183280166) (lf 12550627475)) (node (lf 11806492703664705568800) (lf 8043744272225569259548) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781927) (lf 9150666042126304673878) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 111063492952138) (lf 3260685) (lf 3260685)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 7305712368694143107080) (lf 9597689991)) (node (lf 1324114369164140550) (lf 963883583041880142) (lf 7748515317645549535288) (lf 1324114369164140550)) (node (lf 59928551661581) (lf 117661569302606) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986896947) (lf 76971988475916) (lf 7986896947) (lf 7986896947))) (node (node (lf 918820095555379332) (lf 3342701) (lf 9002758782482003574796) (lf 918820095555379332)) (node (lf 133603213615283) (lf 8855401004873196158992) (lf 945864780647383110) (lf 133603213615283)) (node (lf 1761433) (lf 123157382692936) (lf 1761433) (lf 1761433)) (node (lf 13872528070710125199416) (lf 1044957720237375526) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 1677910023) (lf 878304192119652376) (lf 97862709297172) (lf 1677910023)) (node (lf 32439015923739) (lf 9298167903037351002136) (lf 32439015923739) (lf 32439015923739)) (node (lf 942187) (lf 1080987063388209216) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 103360267542588) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 16913031292) (lf 9002920926362240368678) (lf 51131384569869)) (node (lf 11953940561512599404548) (lf 11677466670) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16712081641) (lf 107764958093380) (lf 16712081641) (lf 16712081641)) (node (lf 3490073) (lf 1044957723190165586) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3440975) (lf 7453331357280361742344) (lf 9739988966106397196292)) (node (lf 1515657) (lf 1135026965952036954) (lf 101162318266424) (lf 1515657)) (node (lf 13893165199) (lf 136354475212896) (lf 13893165199) (lf 13893165199)) (node (lf 13724936103172250681444) (lf 122606955347988) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706439) (lf 3424633) (lf 828739304498331660) (lf 13892706439)) (node (lf 134153036538034) (lf 102264782405656) (lf 1098989367538319434) (lf 134153036538034)) (node (lf 138003407855819) (lf 918834384642506806) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615675) (lf 1044957720505810986) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 1135014318682636312) (lf 103360267517972) (lf 7896026202252887867526)) (node (lf 9224227824150620029082) (lf 783712101364776988) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 1008926169741606984) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 107764958068804) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 113262785364046) (lf 7453367404769078444074) (lf 188431)) (node (lf 98531217821732469624815622) (lf 14631207002) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15772246187) (lf 1004393985495842824) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 134155384815708) (lf 3326245) (lf 3326245)))))))
set_option maxRecDepth 524288 in
private def p37678 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x509e1239426a84308dca10541b875e506a9a5c53b269550161d79404a75b1e249d653f18bea4fc2137c0fd04dd4f0e1e793c2a78b0f3c9e253cb8cf24f2a9d8c3cf27614d9e1e19366a86b16449c3536584924d929d5c3a927554ee61e793b8a6ab0f2c9aa5337808a4cda15fc3b3057d120629f8480852b091c14a4299848e0a6214bc247052d0fa61e583e88a0f14ec283444b879e112a222c3cf0889110e1e78442865b0ec4196433187620cc2199c3b106650e0e1d7838286fb0ebc1be437b875e0dea138c24504e10a6e123829a85cf092417342eb84920baa25bc3d1096d10361e6840c89b314f426c432b87620caa197c3b1065d0bbe12482ee85d3092417442ed84920bb214ec2470539102e1e6840a880f0f342034409879a1022223c3cf088d11261e784488a1f14ec287450b8a76142a284c53b0a11143629d850ca64f0f3c993440f879a103a9fdc24727f507ce12481f2a6e30ec49b8533b808a4ceaa19c5990d4d50c645c87dd92021f723f5c7eb040950be01e83dca85b4fac1ee542b8ae21a9a44dc8bf113520a64808828a8531a141ee885711ed509e15880a9053150963eb88f68b7f16fc2db86f4881f01bc2e0840ea84703f407c802887bb0f0c1ee54218a621e242a447e7909a1f9aa0fc2372821507611f81a0a8371c341be454b8a62152a312c6270c4a1602a0cc3b102e20caaa0bc8b911ff240447f5019a032505c0ee81df2025505e81e81d920454066819901903b6420aa0ac75b0ec61ceaa09c3c3007a05549f583dca81f503c5bd54118a621e242a493af0779503e61e838718550dfe1d7837ea81b081c10881a0902320fc408540b841e08740d05409a80e08e410881ec8b7716fc2dd8774a80f08e40d054058e1a0dfa9d3c78d274d500e46a87b591661ed29a1c64510274d0c409540181ca0ab21c0c3af07014ffe1d7870d07014ff60dd81eea7f717fc058829a96472c8c88953f98b12174a9fbc6330c5e1602889c093051d33166629113222a114489d5113998a444c2279118a25b105c2c483dca22711546624cd988f2112a662d12d2252116c8894b2390121ee258bcb17164632ec19e8cc496470cdc19d8cd8962f2c8c58b833916314fd622b845325994fce01c83dea7e3027c14743df8b1e0f7a42bc8b310ad4fbe09a803b26c24fb69ac81548faf22cc3eb53eb90b21f6641f87d8a7d3116c22e9026a7cf15bc2b88718a7cb159c2b4871884df1da43b2826f057d4f8e30d83ad01ca0aaa472c7790dfa182428b87350c86243448788e4a7c31df41dd53df8b1a4f760188252a7b716343968612a7b316442f58093270e0a349ebc8090fe94f569dd878b0ee94f4e15f80ab0202111a9e8c09f05192076484881ca79f315c3048c80a79b16542c892d4a797051c25b431587560c529e4c7b110a14eb61d393aca78f00cc1ed42e580524cc4172832ea78b029c22253c3837a06e422253c18a7a4ccc01481b704414efe48c88128fc7243c3f153bda68621ea9ddc7090e0e160206fc51518a9036e06d800f01bd4ee60538446a76f1c2c3a053b5835613f29d9c61b0c894ec60538448a75f212445ec8bf11794eb611b83bea7571c140da8362a7530ebc38a93a78c4a1dd29d2c53b075e1c5c3ba53a38d2a1cfa0f9c679028e0baa0f8c1f1040e07ca9d0c13302ad09462c58250a73f093c9cec08112171fdc3d8c90b0f614e6e09080d6a733049406c5397909e0f729cac70d0ee94e4e3c6873aa723236c3fc538f912624643ed538d8e561184309538b8f36213a1ebc3c307ad4e263958686a70f00dc12953858bd2183a9bcc04126f14e0e1e183dea70317ac307537f830205529bec44d26f14dee030805f001a04741b68220a6f3048406c537790a6236e47d88da823b079c08e80d4a6eb1cb434347a790ae1e9c9b9c7fd049d1e8e3d188f50d0d4dc6364817d065d21c64388909109d4dbe0928498a6db076c062536b90e224243fa53698072165c12753678b2600f41ef53658cee1c5c1765363826a055a9b0c59504a54d7e11582050a921fa448c88b4a6bb0f2432c8135095d4d6e0ab93598ff61f5647087d4a6af21c448487b8a6ab01141f4535382c61abc0c993518dba4d3e3ef88bf12094d361d581610d620c5c36e8827123223f29a5c70b0a154d1e05280d48c2b1b8c37787748c230f3c9a345558c2a155430853498bd2115430953478bfe02c422347458a7e18d424047438e861d643a2480782e20d140d047ab8f56201a431c8b310c54d163ab8645122e4d0e48c88e290b72424438479b8f36216a404c90910114d06000933f8bd60a320b9c17304414cf62f585e923fd22363d1888c91a3169c1fe479d8f3a234299dc59b266d208e3d1882290bb1e7442e53398ef21912401c90b10054cde1e5846907d121de3d388769017200c485880a90431dfc36c480192122002406c82111f6203299ac8bb0f9323ac3e4533382ee05ec014533182f205d4014532f82de05b4014532d8e1606f4285532b81ca04421dec3a707794ca6104821103dd4c9e0dc81bd08914c963af875d079a0f3c2405323a64649cc22f925ca64711642299264a643117c945531fa63e443422e92b0a63f117c22d9108a63b09142b882e304e14c6e3b0875903760dfa98cc06700d608821ecc3c307b14c5e018803b006e404a98ac2370775) (ReplayFast.packedGroup 6 0x1df437e85172969539e1d781bb04414c7603e94e686474c74191552b84c20afaa31c0fb28c554a62f08284a7ff0e5c9ff544f846e513aa93c7490779549611e93fc8a1b14340e389150701538e46394e2aa4705ac35c8205105a0c52a90c88d095d547e3f6810eaa3b08d4a518110aa37010406a5513aa2607041735519809e097aa8bc07d0325544e0f9951305d154562fe829aa98308aca6054fd8dfa1cd23efc1930fbe20b20f0d4fd03c1544e33b850aaa2305d4195550f88e6543644088baaa1706dc0f553f38a924fcc3995509896e13029fac77b27e9541e1e883cf0a1152c60dd81ec8a1b10ec0e2850c90ff52c443f55058fd22212a81c1c1044154060398110a9ff50dc08847e78fce078aa7ec7e5106d53ee02785a9276953e63e18858a9ef0a3c02787a5101d53d63ce8850a9e71f7442283bea9e316f4206491585320a542ff8914a9df225c45c54c5a98a11ca45bc8a1116d53b61de81e30fca2122a75c0e7021d529ea5383dc8ce719cc36553c1819e4f02a5cc1a9297153a60db81b9005152e61c594b8a9cf05840c941ef837a07ba191c32305d553961108323057d1fb63e487eca77b4ef4239487d914221f2a71c8e30c854ffe0dd93fea9c308d42a554df8eb61d8c3a054dd8f1e532a360c6c10ee9536e21194d98c4611caa6bc6730ee9535631182aaa9a7174ca68c79d0fed533e9938480a99b00e406254cb8e1a1d02a64c799298f1fd41295475871a51d2a62d437021d530e072810ea9831484a5fc77b0a9152f61c69492a97706a4a5cc6ff06c905ce29e8172a96f1df4a5ac3bd0e6a23d442154b3919252c644b84cca95f01f408847bb8f3a1eeaa1fd43f0c8552b611a807d2863152ca188192a957186ca40c787290152a63ee87c6a94f1ffc42c54a580fa044ca51d3350a9552869f1949fa77e1f12a4ec2190341526e382842309f952661dd943d0325525e9988330a92b03c423a549384521484a0854918e2e143aa47c3ed291b1ae4a45c16b099952260b8832ea90f039c23a84150c8952160729483877a515c0875481a8ba51fea208642a8db18243bc852303561bf4211873528da13f248ac1c70a191f8e3f187ea8fcf1f9c48a5459a77e20cca2c82aaa8fb1a3c39d547b82e20cc2a3cc299070551de0b18192a8eb1df41de5473837a1432a38c5c1081951be0d5851b0dfa13f2a36c86d122551ae2c89469a86a519e9c88612a8cb08e40f55463887202caa30d3bf0555517e0e387170a19191e3f088a68c83191c3a48640a8bb08a4a2dc787077951663a78364a8af1f2c4245455846e514e3c483bd28a3212445e854aa89f1e241de544d8d3e1ceaa25c7c9022151263c28619287e1912a23c8e90c895116385850ca88718641f68474a883212c477543fa872152aa1ec7df109110761f6841ca8771524a1cc8bd11d94e8e9d18110a86f21ec3e254018c460ab29fac5490e6a4fce47a88b6a7c34cd408853d381a207aa9e8c8570fdd4f1e02f806104414ed63d287eea74f081446553a38f9a23ba9d0c6fd11f54e7e0738110a72f14842a4538d828e19e417653898b264e5a66cc3cf19b10b961d882e4a6bf14c49af537b802e4dea9a6c3cf27a54c56018939ea25b0cec9a649238b1a4e22490c59526e9247e2c6938c923b11649fa491b88be4fca48cc0332259245e38493a6921f0eb4a00490d874e4f821efc3c307bd24261e193c6920317d49e848fb8a664ed2468c3c511a123ae01d9360823b010408e48bf807a4e82459c78b27450efe1d383be85570eb41554433878e10ca452c23326550fe61e283f887ff0f141ff431787560c5a156c3ad05590a9e1d682a6885f0f1c217431987560c62189c3ab06250aa61d682a8909b0e9c98a43bb874e0eea1dcc3a707710ede1d383b687b70f0c1ed44ad879212b21fdc3c507f50ff61e283fc88030f1420044a9879212a2255c3c9095513f629984fc88e714dc23947e9909a1fa2425c84d109520e64268838905f2134417481b909a206a3f0c84d0fc11f3642687cc840b22fc10247e5917e1f92441c8bf110521b645f88a48f9722fc3e5483f917e21b23efc8bf0fbd002e41f800a8fff20fc3ff47c3907e1f0a3dbc83f0f6d209641f88248f4b22cc3d248af916622ba3e0c8b30f81223e459888e8f5323ac3d448e991d623a2440c8eb110121ae475886a902f23ac40b46679202199a44bc901112d21a6480886891eb243c48648a1921e228241ac90f1069231e48c88c68f5b24643d6489f9232227a449c919112521ee48c887a9067246441948279232209a470c8e111e922b647088ac907b238441e483191c220c2455c8fb115521ce47d88728f7b23ec3de47f392121fca3ccc9090f31221e48488868eaf247c3ab48f192461d5a466c91b0ead232e4908756919324743ab48c7922e1d5a333c8f10ccd158e4648562918b231c2b148c3918a158a3f9c8c30ac51fc646685628fdf232c2b142058fe208123f6c7ef04091fa63f982048f5f1fb410247ad8fd2081202ec7ad00b91ea63d7805c80171ea400547a58f4a002a3d0c7a100151e7e3cf800a8f331e64005436387520d8a1b2c3a906c913ee29984fa899314d426444cb8a6a132a266c535099911d629b8474885b0f1c2164431878e10c2215c3c7085512be1e484ae8a9314c42a445458a6215122a3c5310a8d)) (q (ReplayFast.packedGroup 6 0x93aa62c033082a1ff442b890908be1144a62421f8b4e105402883c52bb61dcc10f83a5006258146ef8f8d049e552c3fe87f71dda1ed43ce95f70102174424095f2ac0b00c41e287a7123153162d3841500a21fd43fe87f70f361ed43ce88d1010602042e8822d01ce18eca6255fd80621fd412855f7875e0eccae1c5ff01620a72aa5c5a700a217ac12787f50ffa1fdc3cd87f30f6a1e7446883ff0cca198c32f80830ba2174c30c954d0efe226c4654b419cee576c5a085830b3616741d983b10aca09c403183af0ace005c14e856900320bbcafb80492b86552c7d98faf2bbe00c47d184490e5654b47cc55c3a00e3c8425c8fdb2b863aaaaa5c3af07660a74aa58f051e0200c4afe8ef904a2580eabf8922aa9710542d383c50062580c795900d097217ac7f3824f0cca552ab01c5a7078a57f412887f50f361fcc46885f50bd611b42238fc8abfb196c32c84b91e2d57de7198e2d1c22389c7008e050bd60f142d3865b0fe61fd412655f18bd61fcaaf3c2771ced2d0673b83b107662d042db82712bcb00341f44b4196824d541f4802b008612e47138df91be238647108251026a076c9ad55e38bea10ba79dcb471e0f3cec6884d698d9a0d547834d0b8ade111a5a0cb4100e6579c73b95db075e1dcc10f83a5041a08541d883b326aa0fa4006800f002200ac25c95df04e207ac2b785710b6e0a7422482ef2bc61204af295f72be234ac6938ca71a1635b45d18d6902d606d4114862301e257b440c82acabef083410a81eb1f463e747a884f3176157c61f684151b1e3f6c2798fec9683579c73b95db041a08545a093552bbe137c27481eb1b2235ac6c98277175e3d4428a95f09e770cdc19d8d3e9683579c73b95db04360ec43b784b9097e136469b8d0d16820cdc13b82731e753d4672995f71d253cee7a38f411d0a3cec7a884150b4e04d402886592bf95806138857105dd579e73b95e707d157fe09a8659095957f61ff84ad2bf7223443054d38b16534c12855f980620942af6c53701e20812accc1332b31579eaed83af07620ecc006800f002200ac021804504e215bc2b885a10b6e0bbcaf695e71f523a4c788858b0266093c3fe87d702ae57de0ed8fa2abcf579c7558df90b161054028824f0fea1ff43fb879b0f6a1e741fe80810ba257d623695f3820a18e424c55e7875e0ec417795e71c0a04cc12587fd0fae055c0ed8e20abcf0ebc1d882ef07660a74aef84492bca115c04a95e72be310547f655e780a20f141d783b105de579c3cd879907fe04d409984c3096e3c5aaf7c595200d57b61d783b3053a399c7298df12bc61054028844704a211b43fa879b11a157ae25795e9911e1ff2af3c7f52ad5579674c8f991dea385478a83c50126014409995e12ad5578e7338e391ca6390c72a8df11c820f140998051013e0944af0c7a50ff9577e3b482152bbb12e428555db87620eccaecc5c100de09c2aebc03b03165662aeac71b0d0d54b62c8825327224d22760c0952a5a031273bcec11ced574e04595d1802e035aae7c7a7270557363ff8252ab970254773c7fd0f820312770c4770c210fe62d383f89db3133c769c06508193b2604f85f508613b1e04a80c49d833b6401d8ec91dce16541298ec91dce3b042ca8ed300761ff43fd87d711c23b1a764c03b097e3b242cb93730b2e00ec42b938308b63b82763c1570d0e1c6c76355c98242022aadec1cb2b79571e1c58c1eab8b1fec340c8e10d0156e6094808a9d8f072c1d781dd07423b1a760c65b2b723b02769c13502663b4cae08ec0ab87196c01d82530fea207409982d30ff623849f786870d0a1ddc89655c1875e0ec40a3c1470cf20bbaadfc04307d156f638d83a0ab77166c9aa55b9875e0ec4329865905de051c76955b791b61832adac24b2b435684060480d8002000c147880d05a935966b2833b1a0956ce1d995b18c9e0b22ad7c3af07665672ad6cc3d066e306aad5c155284a1a12ad4c66f05d1569e04980c4ab4b0d64ad1c5eb222556863de87f8ab3f1bb41aa559d814a0a52acdc1db02ad56660aa935904a1565e20a85a700a20ffaacac03b2b270554ac8d35904a5563e3b0876f2b1b12fc37a558b8822169c9fc5547807e551aac4c4cf2b0f16d42064cbd997a2c6c19b8ccaab0b2384342558384a65606342957f91c21feaabec65b0d0955ee99a94e0aaf3186c321557787521bfc4635575904e2102ab9c787290708cca415571807e55be3d383d6a9af19dca6b556d8dfe1cd2ab5c03b049555a62ce9354aacf1a3c34f93f6aacb1abc36b556381e25362a87c23501ce543c2a555618106242e4858252aabf013c019808327920f62aaec1c70e2e142a9f9c77b27e503ce07980f50051556ea2b83beaab302e40d381e2aaaf06a4aaac6ff06c5554e3638332aaa31dec2898548aa9f1e24a7054eb846a53aaaa6c1630d5e132aaa5c7ff0fe15526165867b05fd551e2cb83dc9b37144c6cd5545a66200a416c832eaa874f3c63e5537867654daaa0c83329750c5e19d81610d620c5aa9fd53f18f614545be553f8a2614845ba553d82fa136257bc51315ed54ee37e93f4aa731abc36c4c1382c2058c609553782c254baa9accc5123a4b0c22f92f6828305140a08220aa6718246434bcd8a3a147c2888bccaa632c4c3048b0eaa5f1e04a18c231286154b628d8430a96b) (q (ReplayFast.packedGroup 6 0x3f142c5821f089a3dcc20b8909268721647d1c7ff04a13c567808e050062041c7e2858b1cee576c04a8f151e223c94b118f0c9e2b0f1c7808e05006201cc7e2858b1cee576cae082510fea1ff43cd88571f523db4b1f963d1f1a3de42d383ff0f3217a4253c4a70fe53c067028031020e3f142c5821f089a11a42318f011e4a390c78a8f1d0bd2025412787f50ffa1fe442d87c11ea3236cb244f01843e118c2348e0500623f142268e772bb60ebc1d883b32b8209443fa87fd10b61f0478082ef025a007c00c82710ade0a749a18fa3078e02543d280c500a23d427d1c21f089a11a423195c11c0a00c47e28e7704a21fd442d83af07623c04177801f07660064138856f053a4d0c3fe87c11dea3efcb128e989e0338140188fc51cee09443fc88db0fea216cae0821f08c611a422683af07620ecc2b886530aee19bc1388017053a4d0c7808fa31dea3efc7e795e78bd6247a780cfe11f923fcc78080950bea58427d1c7f911b61ff43e087f510b638140188fc50b16087c2268e772bb60f1c2f480950862184c3f980c50a36169c7d153439cd6396472a8e611c8217a404f96109c0b4d0c73b96052b823f1410f844d04a21fd442d95e708d2118c702960104ea38646f88e151c420254b08c4f3086158062f496109c0b087caf384691f8a09443fe87c11c0a1134b008eb31cd63fccb12c1db2b4d581608396251ced38160838e77075e0ec41d9856f0aee09c400c806305de3812b00c1071cee0ebc1d883b31e4a3c04716829d00c6007cb004ec1849a32469c8860e820f087c08384691922041c9a18fc50b16087c2268e772bb6118c12796050fea1ff43fc8e531f323e8c42d87c111b63b02b24c431018a584e28d9348ac0b39dc13a8c9126863f142c5824f2c2658146f85613a6863f142c5824f0fee1e743fe87b50b4e105402885d10c7255e404056058ff2236c3fe87c10fea216c10f810708c64d0c7e2858b089a388470a8ec1a69217a47605579820a3d2e1d982c899234d0c7e2858b1cee576c1d883b31f5e169c13a8e2d082a0144afe824f0f361ff43fb83fd0f6a1e7404085d30ba21dfc30c957904e6324464b83391e95041eb0293431f8a162c73b95db074a584c039824f0fea1ff43fb879b0f6a215c3ce8fa91bbe3db4726963f2c7a0f142d3960f2c560ffc04085d3045a058c3cc8107027204f43f4889d2a99584e9a195e79f8a162c12793431f8a162c10f844d1cee576c3fe88572bce584c73b5605a68639dcb0296132c8f3f1473b95db1eda169c6ef80b50b16087c22683a5082a014412787f50ffa1e6c42d87b507fe0ff4b078081045a058c07384651f1a3dcc7bf951f0bd213dc04e8430ac0b4d0c7e2858b049e3f142c5821f089a39dcaed87fd10ae579eb0283daa68739dc13a8031006e00fc10f8e0b08d237c27e2ce7704ea579c71393431f8a3e1c7d488590ffe4f727e2cfc508d2087a9a1d5e70b2240027e2d5e71f8a40027d4c031043e11347d44fc5abce399c7138031043e11342c8964326863f1404a96450fea1ff43fc885b0f82236c21880c50c26146c7f64fa99f520f6ab22c59127b94d0eaf396431cce16447138031043e1134afb8efd049e024c3fa87fd0ff220243e088db051a030430786130c361de49a1890eac8717ac2f48efd2bee3f12406c359101959062d385d0ac7f382c0288f6cac7b382c20a8f6c9f53579c73b95db082e104c7d4563b807600c46fc4b418bd22d02b1cc72b2a5958de398952cac6b0cdc553421f9cee09dc10f56338dd21782b18c1352c5f0ebc1d895c105de19bc7f3562d89de19643668684ac57024c04a8eed2bee3dcab13c0b90f31588619d833d18152d0631c860e843f2d0410f961d8b16165c7c3421f9682087c73b561991022262b0bc79d0b9d58560b19539269f4d3c0c75579aaf2204c487560f80a2020ab06c6d51809582601d818b2ac157ce2bb86a6843f087caed95f31eda3e1c2d382751c16105401882530fee1e742e986d504e63cd2b03c6d5049a53442e755f3843e582432d96172c1e57ccaed8faf2c0e5834b0885eb2bee3bcab07d60f2c2d582610f9609200200fc12987fd10ae58541ef56098786576cb078f111f5e00fcae08f9d0cb2094c3fa87fd0ff6215c470891907be1a1cb0486050fe5583e01f960e9e43180c3f9421f843e3c84b0c961d2c42576cb138f931eda3a34179824d00763cd43fe87b504ea382cb14c0510316020ab13c03f294e0942b10d5db1e1a589c788561dabb65874b0f96212c4f3c9401f824f298a589613a8e04ac4753141275621875e0ec41d982e905ce15c400c8270ac3f0ebc1d88f932b523c32b0ec3af07623c44ad48fb2ac370bd47aa5619abb658647b684152c255866aed96058822105cb024f21875e0ec47c3900720023c841e1803f0cde0ba417782f3002204b400f8eab1e8e094c3fe87d710ae055c0aa891b0396062c73380d70242389a10fc21f1f0e585e80082751c4e576c7d48413007e093c3fe88571212585622d8fec9c23024c060421f843e3844b09c2751c15584613a8e149c2300fcaed82751c22583e208954aac1b00fc1e196092c1757343f85609abb60ec41d985a10b4e09c40318e10ac0f114401f95db04a61ff442b83db0822581613a8e10843f576c10f95f31ed955be228956eabe7105c01f954ba94e) (ReplayFast.packedGroup 6 0xeec48386d88b5b56bc19a8597007e0f0c08383a51ba61e9c7408dd71cfa3acc75c85eb0cb6094c32387f50ff61fcc47085ad0b561a1c342871d0e46231c47e86dc8f4f374cad783850b2e00fc1e18107074a595c099965d1e0a37bc80682530fea1ff43eb885702ae05549c181cb03020894226845b0f4e013c0c18799012e026c3f19558acbb04ccb2e56578b2e00fc7928f2b11d61ff442b938308b63c726f6c7ff2cb5374e2cb803f04a61ff43eb8857270639dc48c81332cae3c9248cc2f7075e0ec40ab815503960604b314823843e041c1d783b11e1a3a3401d813310460c1479a8dd31bda094c3fe87d702ae05540e5818112323e4c17b9663873e1a541aa49198076087c786813304a6196c48c565d8cb659726e9ce8d0076598c7aa8f0d1d1a04cc01d8dd2904700ec09996611f2612ec7bc866505a6208c3fd96639bda094ab30c5950cb6094c169965f903a1fd2b2ec03b0b2a246412955bda8ea1eb442054ed845253b2702c12501b524661d787fd0ff61f5c47081572b7a1a1a3d3ce331c0a574a323c597007e1e9c2cb83c31232191c6fc5655827a5952b2dc5972cb300fc12756578b2e00fc78e845b2b9d595633284aeaca757b4465565188a217a43094259820e0ebc1d9825904ae1fc43cc85e32c9f023414e564d97e62fd41c38b64ac970c141a0564987122fd2483c84b120d591e47088dc904b0b5441287f0ac7f1e0c36c89072c7b212c1df56318f060efa616c38d185958be22d83deac4b1da43b0873a80a7025c029800a970b0ebc1d88cb919760e1c5c2539b89e612ba9bfc2332a3d4df62ae82d29fb71a8c1d04fc58f321f3a7d4c47709313e763b487610e7d3d1e0c58f469eff200412e4f47882e504a10fc21f0b2e37b62c88f8c9ba71ff43eb815703ba3dfa10fd5c1075e0ec410f8f9d007e374c6f68e591c7204d49be8e710cde3ea41778e470022006412987fd0fae05540c0818b011637c26f6d5c127364dfc7ed8f47026a37b401f82531f8a1ff43eb885702aa055c9b381810316072c22695d31c4d3d1eae08fdb026a00fc1d783b1200e19bc7d482ef1e8e004400c82530ffa1f5c0aa81810316022c71356238022007c06c537f807e5704140937f04a61ff43eb885726ce1134b0081cb26c605647a0818103163864b0fc0410116581600b80d8a6ff00fc9bf82530ffa1f5c42b81572706072cb00c44d01b5574e02095d2abb7004400f80d6a6ef4e0c9bb860ea98b0a04742539b807e4dd612987fd10ae4e0c73bceb308b63a926e9cdd3024a38e26e9cdd31f3a087c9ba937d020e00fc08282530ffa1ed478a88570fae39dc9c1537f825a58c273bc44d007e047cae083af0762386471981350cde055c17781cb1ced4df633d95c109814dd6083803f020a094c3fe87b51e2a399c1418df09ba73e7401f821f2b8204946e98e591c72391c7e28fa91ce14da62da88fa9f530ebc1d8866f05e60ba27cec21f2b823e1c6ef8e4d1ef23a3401d95b31f523e747e2c2530cb204d41e48107074a1fd43fe87fb110e1f5c47084ad095e4d8c0aa86850d0e1abc0b186fd0a3606ac11287770dba4d4c482804f10da08143cc809909f93e76082803b1c9a3e740834fa9820a0b2c01d81072c3e3e4c1798f351f3b094c3fe87b51e2a047c7054f15809e062c03f4f118cb24dd2780d5cd11f123ee32785e0894f1b54342421f843e129c71c803f078623ec6fc9343123123ee01f83af0762010447d8eb90cde0bbc00f82510ffa215c9be938291f7570474f86590c8f010401f82510ffa1fec42b88e107ba1a1420886d51d263a140908065033e022a253c21f007e0f0c08385a92b820ebc1d882510fea1ff43fd87d710ae2384253936712320f742088f010c8e38647ce8041024201940458181033e05547a0812d0daa0bbc32986848c8f221c09a865926c605543f984ad095e1a14343822502c6109437e851911f61b5432381929e03221c72c8df11ca604d432c80650fe612b425784c3084a102423b8e54894f00fc12887fd10ae1f5c1e195c1075e0ec42538e591ce204d4337891902aa0bbc6f881811def004400c95b8894f00fc12887fd10ae1f5c25395af078657041d783b11dee3c1409a866f02ae4e0c48c82ef039611347008011003e4e6a253c03f04a21ff442b87d7094e58bc09681572706072c2268e76894f1ff442b87d7020e16a41d783b1026a055c9c181cb089a129c1778e778022007c09280d69c0b048471944a78ca619bc1e187f50fe617ac806421fab823de41e481070b520ebc1d883b3043e0b9c174801f1d1a194c2bb803b053a094477687f50fe617ac7c6421f849a39341d987fd0ff61fdc3eb88e10f3a129c705821f0c72381210fcf8d2b823de408385a9075e0ec42e7821f1f2619bc74682ef0076006409a8041023e4dfc0454e05823e0b22253cf8d020e16a403987f70f3a1fec4708e4d094e173c31c81251e95129e2e2810704aa087c7c982f30509087eae08f790daa196479a82f112423d52083cfc50b1638140188f01020e09443fe88571f52591c72641079e0238140838fc50b1639dcaed821f1e223c9478694c526d1087e78a821f2bee3c04702803100e63f142c58e772bb6570412887f50ffa1e6c42b8fa91eda58fcb1e962b1f1a3de477683c50b4e0ffc3d285eb094d087e7808e050062)))) (q (q (ReplayFast.packedGroup 6 0x3f1aa38c089092d511e07894d4a7d708ac7228548a72b14f429d85130a422efa9bbd3eb02a14d8629d853f278a39a422f9004a0c340142308ff0a05b1e1c30c82331d0337dc1df4e45a872191270fc787077137dea23884691a723844694d278a7a14ec0968135026639747228679096d2bde1e893ca95e3019420449138d5e058c3c1833d077e21143ee889711fe064c488c4cd082a1b721c0c717038e0e02466c5e90b1e4dda331c6630dfe0b523edc06f28e11ea61ca94048e6b2bc457b8af28d6f1e349ca416986920cc209dd4f50ba1017602e966b027605a435b85950cb20f8c021802b001e50d49ad87f50ffa1fe40ed885b110e1f0446d84af09e211247ad90a48d6f00ac09d966b0b2a05a4acf865900860f2447593ef0fea1ff43fd88870fae238425784ad26c61a1c342853302c6074c0e681db0eee1bf435787351222244c44b886d099a13f404a87a500aa387c10246ad86ae0a6a310c05b04b905a6007804300ba04ecb3585950cb20f8c015824f0fea221c25784f1089240e4279903c827759ac32c85950056010c09a82530ff623842ca868720821cac81e405dacd6010c01585e30276017409a903926c21fd442d80b920790176b35813b0cb2010c015800d00ba40e42ca8095298e15bc2f183c9110e1fcc3cc84ad09860fdcb2b405dacd601742f1865900560f242ca959f02d250d49ad8dd30fea1fec0e9881d110e1fcc47082d505a612bc25686870d0a1c140b5833b0a661c8c0c986b72a821f6a0b4c02b2cd6010ca9290b480bb05a42ca804300ba04ec2f1865900560f2444887f1095a18841fb82530fea1e6404a90a88c4300342b784c3081a04ec021802b213259bc84e416980561654ae640b9812a115cb08405d8b1a178c32c83c904b61fcc02e802b0b1a3a0409d856f0cb20f8c021800d0792216c44384af095a130c206816901721e641fb90990b1a23ac3fe87f90f8259a205cc09520c241fc829909926b60d9c1f880b91a4d05a6299885b07524eac38281b5106e21b40b48799012a13f40ed935a82d305a41fb909926b610bc0e980ef04090176015858d1d02178c32c83c904b601743f9425b8fea23aa02ec0931012444c14683c9110e1e6425784ad02d203b412d83f7275620d402e413bace20b2c01580430bfe178c32c83c90b2a1ea4129813502761fd43fd8dfb1bee410481688090fe6238449093d922261a1c34286210dfe1ddc35688cd106a0d8ab38c0430f5204f409a902e8f531654006802b008619642ff82530ff6238434286870eee1fe446d85e307921fd43f988870ade12bc256853309861bf42069671123e415435bc6b701264f643cc83ad0c4205a4076825b07ee1ea43ab5671a0b2427c04983f70f3159ae021802b208604d485e966b26b559be04a813503b6115c27981570f9e216c44384312cdb157c257566b83b642dab34c8db1eb54dce3e09372accf16d420556658faa1efab31c36727f54d6e9ad9434acbf221c3e7565d923e237447086591245595e2069036abf757ec25455f58e16141aacfc1d92ab34d6c129552583b64d8ca62c7d50ff623aa9bac5ff08913d6e2f48459085e3cacafa860e9e57025422c80c0833b06740cc82209e3b0d5c1774f178b52013c12e4f1186ce0bb2217c0950bd210ba744c5a7082a01441fe4e819e22076447b87d726c539f62d495188f571eac3f84e778b4e10542e94e4b8916102a217c459085d37be4488dd78fb205526e9d3ed286935a63b1875b0d421cf265cc6c92a7930562b3856508ee102c5c3c017088d2e161cb9524923300dc018901a904704f416a965f04a51f8e129825f0c8f200c3fb45ad843e208c2d68647170a165c01f87e31d12094c09987f50ffa221c3eb885702ae4e0c25d8f5b12323d823f1cb850b2e00fc08383b104a61fd43fe88870fae215c9c18b870fc60c1465c813302ae05540c0959f182932e601f859726e92e1e01f859704a61ff442b93830fae1fd43ff8b851cee1a8c40e83c3076604cc0ab81dd09763f5433282d505a60d641c583871df209646524b858b2e00fc7408f0b04a61ff43eb8b871ba51f8e10682151709191e2cb803f041a085417f8dd70c8e3c2c79582530ffa1fec3eb88e10fc62e160f68b848fc732e47858e810fc62e1e0ee8f1c8fc73c2c740820d042a05643f181ed170d1f8e0c083b107121f8a65cc3af17e51f8e19b8d690d11191e2cb803f0c8e3ae47b5813304a61ff43eb815703ba3fea323c107075e0ec432d87e31d1256bc73e864706b23aac65c830529891f8e32d8597007e041c1d881330fc6094c3fa87fd0ff620743eb88e105a60554342830503021b341aa8f308fc704cc32d8597007e1f8c1294dd78b2e00fc7218e391c9639c409982530cb61f8e3fa87fd0ff620743eb88e105aa22fc1c586868b5b208c10f85ad0fc60bf42cb803f2cb61ff43eb885727061da41d787611cee1cec1cf81cb02ae04cc78e845b1e491f8e2cb803f2cb61ff442b93831cee00fcb2d87fd0fae0ebc3f18dd303963f6c1cd4dd382ae04d425d8f168fc704cc2cb803f020e1fd43fe881d110e1f5c42b81572706305418287e305a5305625d8f411e8a246628c96548fc719943b48215076212ec2858fd50a3230522d6c8230b2e00fc10f85ad1c8638e4099965d1ce2564448c45ad9046087c2d647a78f06) (ReplayFast.packedGroup 6 0x14bc29f84c51d523a746ea81eb1d7a0f1c04a84570b0e38ac748803929aa213c42c88511002216c3db87c30f3a39a421484310bda17c409c8e97081e59e473d8dfd009e105c678879927f2020c12f81650d9e1b5436987e1031d04e675e8ea91d22161c01c94d5109e216c22b8095016a083c10b81eb085210c42f885ed085a0f1c29e853b082211c40b38d7b0822161c01c94d5109e0fd409c879882cf1284260413982ce39a42c3803929aa21443ce8855115a375429e852f0a763a8c1e893cb1d0604e40eb86af27f1075e265889d112e1fa446481d70a86149a214ce690b0e00e4a6a885511c2213c3cd83c71baa14f4297853b09e613d475183d127963a0c32d957d0d9e1b4c3f985ed0852232c44d8bbb0992132c208805907f92eee29c853d0a7e36a428a8bba9cd314f429f85a90b4e39ec2078e969c573af4029858709723a8c32c8e691d2e169c7154e698a7a14fc20385a11c5721dc2f48eb69bd754142394cf188ba00e40eb8109017d1f863f088f096eb16245ba4bbf81ce547243bc3c7017221dc3f74bbd8a7a14fc2d485a71d9a103c7b84baf8a7a14fc775840f1f6d2dd620b85d2914f14f429f85a90b4e228e76d840f1f4d20463c2943e8f7f50e432144c5816a083c10b8ea91d3a07ac75b809508ae014c2c285e9098a3a8c25e8e9100724e0c427885910a6216c3e18f50898b17a402984f3017221e443a885b1022223446c96551d061efc73f858526921c6c3988e8b06ce13123dfc0530b0a568c9a483570e361cc474584c585ea0e7a1ecc35927e1014e75784c500a60f6410782170a7607ac5ba44c587b21314734405391463e2c1ec8e690072014c25d8fdf1fe23abc45384f303b63f1cb378eff200a569ca7c83de87b3014c29d853f09763f7c7f887bf07b213cc5d747bf80a63abc3df85390a7a060427786ed1e92062c7158ba3808257221ecc0531d5e1efc29c853d03020f6427786ed1e92062c715869d174614ec29f80651f5a0fb467843d980a63fc425d8fdf1b1e3f1c2798d8f1f8e228c7c580531d5e00f47f888a707b2213c443885b0f7e2e8c0b184bb1fbe04d41e18deb0a7214bc29d84af0abe19745de80eb086202745df84cd113a35fc11887e89b1f14ec29f9670977f014c25d8fdf11463e2c757803d1fe2229c1ec884f110e04d425783c310b22e8c5de83f5001619842ab855f0f7e37ac297809d200a1e8642988db10aa22b43d085270a4a0894393846e8f4308c43d0846e977b014c25d8fdf11463e2c757803d1fe2229c1ec884f110e04d4257855f10b614ec29f8d8f085611947e34ba38a7614fc5d18baface23f1a5d6c6d711fe23225d1c8a31f16014c7578ff109763f7c09a84f30956548480248a791463e2c226844f26c1228e25f80528f431e143bd860a80ef1964a12936280a7014c226853b0a7e418473493c51f8e401422a8ff080a7014c7c580770cc711a429c853f024a125a03bc0531f16402c03b96791f5a39a429e820f042e14ec29f84b91fe23f7c75781eb03b6198c7e384f3177a2efc1f68ba48cc712e47ef8ff12cde3bfc80285eb2cb901de0298f8b00ee3f1c7f88e69041e085c75781eb03b614f429f8463175a2ebcae78ba307da3eb203bce691c5600b40298f8b20161efc10782170a760f1c04a8ff109723f7c75781eb0cb213cc09a81db174a12bc03b888d0f41014e01f805309420f4c26044fba82e1b72029d67f2016164c9c1885511c2213c40e88590f7e37ac29e852f0a763f7c1e893cb1e463abc32d87d90b260f0c45f81330d0e1a1411281ab0cc60b54169851b09f60e2c0b088a3114e20a441c87e9062e014ca5d567fa016164c9c1885511c221643ec884f103a0f0c3df8deb0a7a14ecb3f8fdf07a24f2c791865b1fe23abc45f81330d0a08940e882d32d02148434356818a7214f4297853b0a7e36dc6d7816b2a9a03ac44b87aeacff402c2c993830cb2213c44384af026a3abab3ec6cd09dd1efe3df8eaeaa4311442f4888b111a21cc42a843100020f7a3dfd5211f1659fc7ef87bf1f8e4014228803d026a59f2b3fd0050f7e3f1ca908f8b08a214f429d83d127963c8c757803d026659f66eb83deaa4312fc80584b91fbe19643df8fc72cfa3fc4757887509e604d4a90567d89723f7c25f900b0f7e3f1c80285e90ece1d7c29d8ff10e76115427980b90e5639a42348d9cacf717a422a84f3085559e629e853f15e159de3d18854acaf33ac5c4851519d11efeb2b8fdf2cea1efc75756758a7a14ec29f84450886007cb39c577096d1efe22696731cd200d4b378eff012614f429d83cf2cae3f7c9e58f2302663fc40ed80c50f7e1f540a856738a7a14ec1e796571fbe4f2c79181330a7e4f14802844d08ce3e2c2c7803d2706375e6eb8858acaf14ec29f96571cd259c623293c4acaf595c757566f8a7614fcb35c0b10bfe112ab34c66f05d9595e80284c5098e3e2c25f900b016a1d9c3af820f042e3fc40f5873b08c21cac2318bb8898f00d409a83c926ee246a262c1db1fe111be26384c508e211bc9d340ef802e0352075c0eb01de1e62ac8d591029d584629e853b15ed573e29e853b0a7e101c204856f002e112aaa0c3670735549601f95cea9ab11749c15425a84a1a1a5afc32f06620b6c5acc2690b011cd639a8b5f16ae14845ac4b5f8a2a146c5af5361a6c2)) (q (ReplayFast.packedGroup 6 0x535c1764fdf8a7e03dc110418f845e063a7e3c245079a17049dd4fad897654f24b8c5150a9125be4b789710b012a461148233045e2a427c5cf8b08b6114494f4f8ba51e11549454f578c32039c42488470f96220c474948702213d4631685809e93039c30c84749e8f029414d4f198eba1d9439d4ef18a76540a772d32f03413b5e11a95509da30ce419b8b5c9d9f1e04a9c4077807601da762c65b05a53b0e29c853b1afe2e942908d829d7f1044a174e3f8a262d226ffc1352735376644384ac9bab14e429f81250939363e09a81331e3119b629e853b0cda12da678c38503d1103e09a959483ab12fc0ea840f1f2121de33786a68f4300ecaac46618a7214fc0908496881f075425f858b09763df404e840f078a075c75781350076093c3fa87a11de219847288d8f1eee027c3cc804900a2383c020812119e2564a330c1d5097e162c757803b09763df412787fd0fae04d433081568f4300ec25d8f7d049e1ff43eb87f5110e216c09a966f1eee17a43f986530cca3c3c3d08e511c7a3e0a3d0c03b09763df409a87a11eae055c0ee8f828f43029417a836705d2098414a466183b63e0a237d539112623f20eac40f082216242e28167007a552a04ec5c502ce3b6c20788771d9a104401f858907ba21643e18dff1dae14ec29f809d03aa3b4422293c5011a3b9471f846126d9075629d84f3089e35b204ec40f10ee3b34208803f0b120f7442988db10b21f64427888710b637fc76b8dd51bb214bc2268ebf1da213cc25584af0abe1984218842b013a3b943d0815103aa11bc31e87270c153afe6ff8ed710ee3b3401f840f082216241ee884f10b6221c42c87c31b1e11346ea8e3f03b638f4768966f2b4e3afa71ec4f32cda02e243bcdff1dae075c1078217097e3bac76d85870cb2198c71f81eb03b638f42318ed11dca17a443b4e3d9db63bac3b3875f1dca1cec230872b177137fe20784b91d9a162401f841109723b3429e853b07a24f2c7618dd50a7212ec775865b282650a40c0967c9bab14f429d813502663b5c57b8ec299e306040454bbd803e004406a4baf91d64f5c480486390c61ff2453c02f2c51103e2e2840f02cd19e61cb873e881f103c6ff8dd52bae229c1398cf0881f04d40998bbd1d8a19e420748a79d9e0f346ff8dd50062162c12987fb11c214e429e95d72b2633c40c084ef0d9a1bb45d788a70d09384e2c595d7000e58226ffd6791c25378601d959e977b14f429d812d026a12dc76248a78a7a14ec32c865b1d8a4f2c20746ad903a1fcc16a85e30d59103e29e853f1c79075e2d385a90b4217144538dff1d9e09e46ea81670b4e16a46f08baf03ae2ef420785a50b46154c2ae852f005e094c3fa87fd0ff6221c3eb88e11e8e12e47624f47826a12b40aa84af0d0a1a1c0b186d30dfa52ca791c1dd0e5e01da6f0c1d7097e2ef20ebceaf007a154c45385a70b5237845d786ed2a96169c2d488a7082e075c6ea4de19d5e00f4791440f8a7a14fc6f0840f1bb13c8e2a9954b0aa615742e495829e271a541d147d18f621f4277fc03b02a939fe46d860a9c7b3c4c2078ec2914f16a42d38cf11c7a58444538dd51d5e00bc76281351cfd3b1629e853f1dae103c7d04eaf8b8a059a453c75f0a7214f43b685c51d5e229c734c6f509dd229e71e96110b4e59e47d08e69007604d42a9855d097e2ef476287f50ffa221c3eb8857095e055c9c18519114d3b1601d855304a53abe71e96110b4e59e47d08e69007604d42d48cf10aa614e429f818102aa1f543eb885511ee3abc5d784bf177a4e0c22694709d5f154c2ae84a69cff062c2d385a90aa615747a38155177a1f5c25f88f7094e2eba71ec5a11bfe16a42d38cf11cd23c4c0998e3d2bae375271ec5a90b4e384e13a8ece9bff14f429f84069bab14f429f8e13081e37fa678c53d0a7e3cf42078ec48fdf029414c45ed8f6e21920b3ceb7027238f473f8053027238f42f681670cc63a422f6c5ed1baa3af467880531cd2162c1e387ef10ae3abc748803f08a20f6a757c1390cc638f26eac0531d5e37522f6c5e90bd617b474e4eaf82ce3aba6eac1391c7a014c6ea8eaf897e3a42745c53b0a7e119c9e24dd59baa39fe6c78e9c9c5702949cc4dd58b1600fcab74dc9824a126a678c53d0a76196432d8ea315ee3a0a469c68511a6173a630c5852be12f561758382904b04949a347e18fc22f5209ec13d0cca20923f6d4f527f11d5e395867e8be3196434241399d6e17c40498139006e014c2c585eb1cd233c4751875702ce573c7488e9708c61fb42308ea88eaf14fc29e84211baa39a47518c611cf6103c74b8093006e14bc1e485eb0b16093c3fa87f710121e6c3f9879d051a198432e85d10c7618f43ab881711020ab4ab1805507f931861e485eb012600dc2c5853d0a5e14ec29f824f0fea1fdc40487f30f3a0a34330865d0ba20a84151863d0eae2204a6c8c610946317a6bdc04f262933c609c80532cea113467884631d2133c601b858b19e20f6c0b3c16708223a5a678c85917771ffca1a47ed879214f429d853f18aa314462984a507ea128c9da47e19b9214546e745f1827217b6b378e7e8a870b2413982be8993216c21744c5882e2422238c2370f120efc9d7942088531fb408841d78a7214f40cf84ee82cf14f429f8417081201946fe4139816a014c29e820f042e) (q (ReplayFast.packedGroup 6 0xce41dd56c980b65b22bb8c04101152b2e3c1877f1595574600695d0a8fb1d943ae947caedf1044b204aed95de0ce4576431382c20c4abb6c45323195dae30493f4aed319bc17557678f021e0c6af4d5b8a2a356a1ddc783077503d607a8070add72cbc19c8b3a9acb5bac6b257658d5e1ac468c5763846e08ac1188aeeaec305e4aa2575f8b365c92baec5b9080d18de2b28636aeb7006c00b800d04ce4cc40385759a5f6113c9685757974214546ae42e582f20b92baacb39044a2e7258dc33d16351dc63b987650ee21d74a5997250c6f159c31b57538a46146c6cc57518bee111aba7c5cd21665d36970841325955d2e05180a104415b6635783ed2db21332ba4c5f905315d1e0568220ae8b08e41a6940903da021c04281b7037200a4ba1c24905f11ea616b87a92e830844197573f801a005c06e56d78d465b5ab9ec51d0a91243619e890cae77005c2054ce98a3a144c674535f8a2a06ac9af5739ab9e1b6ab9bc5f9052d5cd644d8848ae6726fc4de8580ae630fb42a5950d292952660728be4922315c42bb8636921b058c357822f0f060e344869499108a225c47f8910ae5f30cc6188423186d4d3e0b086b1269d27261e883cd19722722b96cb65070e2fcab58d6b10f5d5cae41b8362ae5306ec1c982d706fd5c9e3518f188e7f0914124832c87171d943ae873e83c351d41c581a903c15c962d885e09ea318c47a8572396f20e3464255c9a54657249495721802a008c06e571f866e3072b8ec3850e815c6eab38f18ae331734b885717985e0cdc60655adac4256b2b8ac95912ba1602b89c9d713b616024e8c9cf13a2160216dc2db065d5c4619c80c68dbf039c43f46db8dbe1d1c36d52d9a1324b6420b92baae131decb84570f837a07aab86c10304415c2e1158a9eae1314742a254db81520a6243ed49b10fa536ab83c0f110ff05ac43f565d867a597243fc3ed0d7221fab82c82906295beeb7d84eea8631deca18570397ea0cf457d5701826a1e82b7fc4b909b15bf61c68b76adf712c465c56f98d3e3c62b41c34f2d055bc61a196f0a69f4d3c36c56f786ce0a5ab7ac7810a955bce05d8b6cade30b5c9b856ef82fa0ccab76c16b099517b62f6808090ff21fc23a56eb867a0cdc69056e984763f7a9c7d38f03255b9e290838d10995b960b196e0adc70b5c3d4542982c250a2b70c3ed2dbf1abc26656dd8f0a152ab6dc7850a895b660ff8474adaf0e6439f54d38b4e534ab6ac03f27055b4e17e82dd07415b4619b8bf0a1ef4c8c87f90f308a243dab67c7310e5a4a02b66c71d118d3b962b6856b1dc95b2e5ef833d15f15b262d78400ad8f11441ef56c5897246ac09a9300aadf1194ab7539d806257e420a805127395b0e0be83309eff3dfc3fa56c18032022a41fc83f11d95afe89f9027082a448a973d0b925a2104c97356bd872e1d02adbd5b70ff14d0646c88df10121ffc9a0824ead774cd408546218b5e1882b4dc1432d355ae6114838d12195ade01b93731c215ad601b937301855ace8ca841523615a5e379969683ef4dac218419586ce0bf20c8c19503ee0642b58c82928512cf659e8d2b067a35cab57c36707415ab617e8b16ad571e0ca4c4f1185ea3c42b54d28320ee105c9325499845e5262b48c0a32d215a9e021808aad4b1e0427d56a3838e0e0a9a8c6b126a24c72b50c04f27915a1e3c1822f2d0d0eee1dd89070db95a7e85090bb0822425ab4ec06d09a61032b4dc36905d95a663588161274d5a5e376859ead2b1e04b49c2310a9503be00680eead23079406a568f88b211cab46c0a303ca0372accc00f2b3110761f6841d099a224c433568b989a5a2619e8c2ead0f0c5caba83baad0b0ce457e56838eba1dac34d85dd0de95a061b6829aacbb08bcb2e567f980e18245fc567587da1332b38c2372cb959b620a8417257d2136a1093af109959763c4945110995956273849caca3050425b44fb89f6152ab14c261066157c61308168818f1ac436e40c3818e000406155ed826a1e629e4c033010224269e48908a82f505c2a555cf91fe239a882d10508a2440aae4c4532219567e05280d891fb209c47e5599802e022aac9c13f05d555be23c93b8aab3019420555578cb604cc16a413b82760f6aaa8c1572a970024062553d82663b1247ec8fd0db14e261e19388921700c4485413d879204f2760c5911d81208e3328822a6b700dc9ad4dd3806e374aa91c5352a45529611694a499b317dc66c42e58afa0b92253c587094d1d5e2c68756919b1144466553b8a2654eaa90c03b2b310c8e0358322a63b08b498e450d8e2e1432a42c23329094d361d9934ca00b050c8024971845625c2a82c11f2a35540e01d82529d7f162475f46b7875e1adaa6ac03929a953e62c79650a9eb0eb4af654db81e2536aa4dc1b52935530e11994c2a82308d4a08528b8b2e0f5a0bcc17925153eb63648fac82d305c40b44919807e2462a3ac38b2aad4cb6114947483df08f40f7491b8786246a426c78910993b7e29d932c813b027476f44c58b121312a6cc5972a4952ee049933ea96716c42d98774a90f166cadf54298d620c52a12c1bd0a154fe62b9856b0bc14f5e0368408a797084410481eaa73717dc22553618b72102a9a3c06904414a2e1338330a0c308ec07a8220a01704cc3d0425d8b520972485c90b00fd401610b82151fe3) (ReplayFast.packedGroup 6 0x3bec049984d1f0612f47ec83c90f3d613e73283c7012a1e7e3cf87bdb08a3aa23cfc0370a7214fc3d2879f0ffa1ef4afc80c1020a612c029584d8b2e6124ab8584b8c9e1272c24c53d0a7e105c2098053304a3e9abd3c4692ad13c062ca8f012f4d611609a81333089611e32d8659308b3c7cb088fd8b0871964257584188ce011406b54d18b1657e4a688e769eff3dfc127583f8a4208ac9f953afaffa4ebcbcb583d837a08f40f648a181ca547a44ac8a1112960ee1d986330ee960962da8406838307140e047e780826092399c7e70e654fb6ab5803b02664fb2bc8c1c70e2e0dfa6afd7911abd07060e08028a6a30cec9a8450f8426143ac1cc70b0a1d52460e394908e1f1c3c3898580b06f165439797a6b06b164ca6a488f911e23dac19c5370a66027c2fa8432b063517c7a3581bb042606cc11582f8972386ac16c0a726f160ae05380d8a7130fe43cd9388b05314dc29a8d76b03f14dc299981eacbf597c9b158278cb214cc29a84a8b04714cc2989822b04b029c01458238e561492c10c5370a6617a421543f98a6e14d41fc581f812a10b2c0ec5330a6a04d4255581b90b622a20d6c79b2b2d026e404809b051e06b43cc58198bd210c2c0bc02d010153beb6e94ef09991836396858d0c195f7e07897dead6304c409781332d61605634586931ea1604e1d886bf0ee94dd60589374b01301bcc04581187321d0ac07c0130042036298cd31904e160368fe9203082a413ac05d139223e105420890232d4e4452c04c5c1081554561b79514b00f535c17455838b2a560a33ad1ad231a113c8cf46718cea19c43ba46698cd619a43ba553984661e0ca9c83beb00b1c341c1540181e25002a28c78928a1600e35e86bb0b0160061df81ff108a1f74a8b531d84660cdca79931caab708ccaad57ff8d5e1b729abcf2b26ae10baaadd55b02215b7e0b196deaa2f08b4a8b543da87a5e5abfec78529c15fee3c5873aaff31dfca7088b9117623fc47486d72fef1d4432257f5867a4eb2bf9c23b03d55fc60f580b50b595fbe203975d2fdb16f43ba57eba9661782933d26724dd5fa612282beafcf4fec15f57398b9a5ce476857e580d21022bf1c23307795f8611987871eae0ef2409c61b055a204c76846438c36190c40982ac9da31dfc76857df8c46558cbe382acadb318643bf85cd0c8a239c47688972db15f7647f87c6af77556c08752a98b9a5eea946c1710341420694692a9082e4202ac8c03b2b215f6e141828103415f6612285750ada54a2b6cc8832db151fe2e686dc937f1864a3f49bd937a26fc01457d78cde0bbabddd7bb0c895f5630c86deac932fccb248c068fc70cdc3f157d38bf6110abe8c6950de95f3e34a8742af071dfcbc157cd8d461d0abe5c78328a308dca2857c9a88e558cbe3c88310315f160ea8052a8ff1e1ca3f83b882b3165c207415382b2000c0a957c3809e5f06af0824aa7d71e149f557bf8b6258cabdec7850ef6359a6b1cd630a36355a5e7cdc31b9e146c5e757bbab9e1b5a03bc59500ed3c560178f14864704fc1914a9f845a2a7abb3c77f2ecd50a619d9428a92b188ca4a56c38d925b0aab7c5f72add37ae29b8deaa9cb0ecca72579da1fa43d420890f2a6c31a8c1804d81af3a5b72611c47d26c12ea66c28d810a2a2ea25b7cc3118462dba0e4c0ad06e6050c0e457b980ca4d82bdbc5151a5d064e0c9943d076d5ed64558852adb7076c0ab8009017d58f63bf96148f7f1e143df96daa8771e14a1d8642a8835104bcb48ef8f0e08bcb1e88eeaf670b5ca0d4b5f96be30e2bc3d44128b5407680e841120494ba620b841325d1244e1178912a8835104bc355e3813e578abc4d78918755ec602d93b4af5f4cbca0e54a7acb6165c01f94a6af5b162c98957ab8b1616442cb92d0af53196c34357a78cb21a1abd2c04f12152cae19c8b2a85770aecba457a380a2013c8ed55b5812656d2bd0c03b2069504e2c79412aeab16441295343a10e4ad4949803326861312610cc21185d2bce5799754af3f56b4580579d8f0a39126fbc7871bee5172bcdd50d2ac530865b6838718415bfe11483ba9a030cec6805685ab5a5a14588534fadfe13ba57ac33b269d2bb65768af4aec708bc19e9796aeab5d8cbaa4c23870e308a483c783120e0efabc4d78916f12bb619e8aecaf075b742e68e449da317343224975846e08bc4ba4b2d9da25e0c19e8b2cad175a2c581436586ca20e444e57998b2a076c03b57978f0e0efabcac5972ae12ca619c833d165101ee03d8192af275b6ca1c8640af23347419b8b5aa8a351449d6512188264482bc7c24505092d7e5af8b76af1b1a5c37a463f8f0e18fcbc5d44128b55e261c38c2896bf0e1c6134b5986861cfc5af42db86861cfc0be96c305b62d62bc3c7870c852bcebb1822f04522bca5c8c4b309dd2bd65c8833715e95e1617782feaf073b4468f57818f02505c767553584220864059932ea58f17dc23c8442998b06f4a32491d998a54d448e846108ba4b1a483c9070db55dfe02d825eaefb109caf053978eee4e5a20ec07d0b9a1abc0b1841caef714d435793a6ae0b1d4cb8257798082035abbbd6f928fa1892a9cc9072a712a7e1178225153d2e6e2898b9aaeeb08dc2a556bbad76152227dc7810d5e13ea933d0790826499abb9cabf180a0ce455e574185ae5d041bf43bb8d62))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c1e895f4ae0f18d41e683cf02021202b7ac211041207b2b79c3cd079e18a424056ef837a541ab5ed2cb21225a1620a92bcacc31d94240474582021d12b25c2d703a558ae1618298ac4f59a49c6814326955886304943a832b0654180561d8472539ab0dc6e70f2d57ee1188237167557de26784c0abe716f43648ed2aadb0e24ab655eb8f165f4260ac463182956ae31497b8ab4b59a41995571ae965c32a99c69b0b3d522e2b395f2a71f1ae40b1938f29152c866618b21066e335aa7fc68b0d26160207cc3b301f202bc110437f85320a542fe837ea9e715bc225547f812a030209dc5890b5204eaa34c1cf0262055aa30c2352de9517635781630c32039c2399619099550b6a168152a72f1b24b7747ed882e1fb42625241abf6565a91ac5c104e64dc413844a188be1284230922ca3d75bcc5564fff802e003cadc4ff788ee125e24b82c709293f0e23b98089f4f02c42ff82989f2702ac23d84449f1b15c42b485e09f0f13c49ba44a1894211848af4c15982a11dc1f4800d001e342c20544a1889a118422c84a1001e3e1c7c983e89f0f11847c384bf248d3e1e23084a108b248f405891eb078a11347c68f870b36491447585a70fea318432c8fa69f1b11840288f8d1f4d128625c84a108c24902250cfc30942014423084bf1f1a491a250c461246a12842b3844d07d2003423084590ade102c23b923c9fb311dc2054fc3889a118425085671f0f56fc83144a188c23e9c2508135097e3e1a7d3c4b924813e4e91e8c1524693e3609a83c9006a23ac9ad96270fe93e1e22c8461089a48f492392410892196447584f12bd53e0e2368e889ef3515c0864f738d5e51fa7b6c38728b93d8e34a873a9eab569479ac8090fea50d2360c53d0d813c7ea6b82ee9e1b196409a95aa9df70da41774b619aca2d820fcc59729a9043608681f902253bb63bf8845108e23fc47497f70db93b6e1d581610fd13aa6108837e9d1b1df40d5851b29d9399607395729c9b1c343c796bc9c8b08cc712c0e729fe3d2245bc549116e13f23a6c74d06c5382e0fc946111c537a614a80a92e8d25a630d87851c8a5ff24b3c96912ce00a26f0c2752d85377e602833d163906460c88d29845e53ca604c58b049927662ed85dd0b0126e62ba856d0bc126ceb42979e935b165c2c592629343163c2c485932625256ea998c82906b15942064701870a2392166c56f0ace178210fc2472fd1074e35f832e81db53a40f44057876226cc02b85ad2c5600dc74680ed1e1a30245f840ed820e0ec40768bf1059a095c4d397c081db0ecc5ec40578b5a00dc125821f1e1a015c0998e8c80af1fd440e80372c560ec441a8c0b135a0ecc5ed821f1e1a26cc0838ddf074a0b4cbe187990aae1574380865f1c16016c07680571eda09fc1418f351f0e256c77681d31d19256e3fa885b075e0ecc9fd82971ee63e342b7842f08da55620e9c7f70f3a1fec418835f0546074cb2585cf03121e1c9d341d38f065884478959103a61fa241ac21f1e1a26cc6ef8107074a0ecc16683051e6a20d47aa82f71d1a16b47c9803b2c5623ac3fa89b91a520f1c4d08f732bee3bb41a6834f06be0d8415182a112b6276411787832d3134a608397c304fe382a4dcc107076626e45ef82570f3120d64d982cf059a0ebc1d983591dda4fecad782971ee63e3472685e3078e20d42c89435006e51a43fa87ff071209645ef421f9d1a0ec41d781471ef20f2410f80372c56041c09a97c31c160a0c13f961d1e6a34a4ad6959127de0764b0d8f929a530ec41d781471ef20f24083821f006e58ac09a97c31c16302413f8283181626cc3b0876f0dea0bd434b8f5507123072604c3b1075e051c7bc83c9020e087c01b962b026a5f0c70583b304961fd43fe87990fae095c5ef827f1e6a0cdc77f49b3820e0ebc1d883b318123a342d6803b2c562f744d9825704961fd43cc8133026a3c340a38f7898130ebc1d88c08968300d40ec80c4953716446489434906b0ebc9fd95af1ee61164726482d981e30c419c8c5a8fd716a42e847bd845e08cc54d479f8c465c1a1fac5eb0c250166049879880ab015402c86631f05016602a859700b23894c2495710a7614fc22693c51f8611447fb40598b2e00fc02a805900a6075c12787fd0fee215c3ce83f507b6174422686390a7214fc090849a87eb1044b3c8fa680b3015429c853f0242612a02ac79f1c4a14ec29f87bd1f0601547e180590886159cadf40598f7a3e0c02a84631f85015602a85911fed015673280950f3e38943de8f832cf23e9c01b824f0ffa1fe43e088db00b23aa402a8ffe80b3025429c853f0272521c22680c1020a12745a08ff680ab611c01b824f0ff623843fe87d70fea221c4048095078a37a429c852f0a7e61143d28de12b2a055c343958300b6016402a8f63044a07343d687eb040a22d441a882d272e0c5cb308f1f28ea58449f88fd91df612b41b383f51a513aa63fe96791f4e0f1475498450f4a016cbe2827d1db51ef673280370b2e093c3fe885712363fda3cfce65006e1e7c7ff85950f7a3f0c12787fd10ae613c7c1984907b9613e29d853f08c6110c222984d8ace228e00783e88f7b1e7c7ff85951cca02541e388a3006e093c3fa87bd0f311e7e3cf88a38a7a14fc027805111451e7e732879f1fee117c25f8f828f3f3994c278fc32cde) (ReplayFast.packedGroup 6 0x145c2278a7d0b9a4bea0a6d30d08224b8a085c0eb0296078c00e83cb002a0f3c9fc808b09b60fcc0858957131a249c4cc8993029a173403e89912166424c8538483089e263a085c3f3003a005404584db01d6052c0f193f907e20f2c1e683d12dde124c25282c5098262041ea867b02161f94116894f127a250c4a484832e9e145c49f47e587960f344b2897b12da25cc2e6974f09062eb428b89e887e7136c0a580eb03c60fc41e583d112fa266c4a9822d021613021f8c7790eee2a2a085d6ef058a0f341e787e50426042c30b848114ce25b44a18a5f148629a42e6807d311e4d4a085d6ef0926620425282c50cf6042c1f883d5175a0fcc4a785cd12790fce07283f32e0e26ec4b68a5f1226290a1f9c9ef0b9a279a1f8c95314d203944f8410badde0b1424987e50346620425283f3121a07c405a83d512fa293c53a895302c601f43d687c502150f5600e801501164fe42be856b0af215cc1e786af12de251c5398a4507e20f52486c3cb079e079448e846b14b61abc52a47e5847a008c00a81eb01b2120c4e244f9872652c2252c5350a6629b2249c6f70dfe1bf4516972912be291c4a48a7b14fa286c239c5cd26a10fce11e88c71082238c1f981bb13760ef41c48a2714663b4451843f383da26ec1c283bc858b007400a808b27f214dc1628965149e2934522893d148e058c3bb86af0c32039c11686fd3102232c9d3889b1106553427c8472858b0f2c1e683d1058a0fc41f683f3083a129403e894f0926254a252c3cb079a0f444be897b09271734ba784f325b910761e683d1213a13cc84d43f3929229ec4b9841d14f90fc62be856b0af20f2c2b983cd07a225bc53a894714e629b403e85cd215e5d3a162c57d0ad615e42b983cf058a0fb44b78a75128e29cc1eac07d0b9a429a162c3cb079a0f3c96c41e3879a0f3c24481e30926249c49e89432dde123c26d8949127e0b144a341e3891215f4013801d0ad6008c2bc8573002a0f341e781e312ae25944b684db2dde123c4b7897312ce0b161f684230a2e4b5a0f1c105091200741e083cb002a0f341e783d10116136c0f1899114be290c24796ef00fa294c5308517214a42b484e903d2122109c21284a509460fc41f9803d07aa4ed20f1c3cb079e078c4c696ef091e291c51f84230a2e529c96141e387960f341e7807d03c60fb40a6908b2132123c84e844f14b5078e26d83cf13265bbc2478a6d14aa108c28b90a4829b01f4073822d02c65b84a258898829703ac00e83cb002a0f341e783d112fe2a3c4ce96ef14fe130433d84db14a229dc0a58a8d0912124c2478a6b12aa022c52e83ed00fa108c84c414b8d5e1dfc2e686d7120a240c44d88e92dca29acb8393b313e503ae4ed81cb01d62a1c0a5972114b9052e2488955091e120c26d97e881d7276cc46890d12ee2a1452c8a49129603ac4f6848714c603c4311977a81d729244a58777044a61241e083cd079e0f44b8389bb14c60e3419e98470a6e2114424884110861f743f2886d11ea063c0a5814d058a2a0cc3d977b03fa03ac3dc81e314f252442838a2f2a0e1d8cabb821109b21abc53741e38a364e84a7e8f2b03c52926c2489bb071a0cf4b55807d1491611e19e96b8aef71ddc112984931020f341e783d1308e29e4a838507034608443b186f709b25dec53758478eee0894c249881079a0f4429986fd03560814b4c88cb143a1abcc23587981ce0394c3c490d8396008c00a890d01ba124406a490db11a136c1e583cf08d6009c00e8023002a296c4b38a3f14aa24344dd495f879e0f444af588d83965c8622683cb079e5c8448e5859879a0f4450b8cb914bd61161e683d13089276e4ed8ecf87960f4426049db8cf6276c4bf8a8f2d2a22e447f988f0f020f341e886d91d9e1ac4c2c49db8cf6276c4dd9893130a0f3c1e8838d2dce1484c46833d0dee1bf42838972b1270f3c1e8899b071a1484c4686f70dfa141c53e56538c46594a4edd8910ef615f42b585790ae65c544ed82310a92230442597f513756246b7785131399623e19e89ba94af144c28e8a56b11b60fc9f9823112ad622e2e293eab1131e243be8a869d1b0e347465887871a507ac42c495093e03de07b8480b1071df4aad4a2d8dfe1bf45165881874e26eac3fc3ed292961f63c38644b0f7186430d987994c65c1c4f6587785320deac3ac2170ee961ce2738a06b0e31afc196586f90025dfac36c1bb06f510ce1d583a7067d002e00588790865532601b80952991582e2c885e92c1561ae2be856b09ce1a9ac34c77b26bd619e31c846d093961960188c918b22324412758638bd211443074ea985ae0cb419587631d5161861e583cf08d5617e013801d004600544de585d820a0b224f4c61b0c3227a4b838a5293e35c1c4f849099212020ac2dc12512395dfe2d7977eb0af08ccc2b811101c25bcac2bc8a530ad61665118cb914ed615e9cf89eab0ab4e7c53557f78a42144cbfb58538a2221f2c28c0230af20a649ff584f88224b5ac1cc3cf07a260e2c25c235021d5f46bcf97d11339257e4b9949112bd61261e683d102c2058c50e9847997229bac22c9331972251abfbc9272dde2522bf4ca8d14d62a3c4bf8a77083a2942be8ca870a2a29fabdcc61910215e7ebcf851b0a4229e2bcfc9970a262652ba3c23502225c363e488bb2ff942be27990aeabeb)) (q (ReplayFast.packedGroup 6 0x39445285350f8a1f249df87ad108e0a9c156835d2a4d0fc61ea833507e227823c9c0eb0f264c9424e43f181d61afc1f887e50bbe0b223f2c0eb0dea1a7407547bfb0be01f449547a9882e482a0f1c1b50352078a252c6f507e31e4416443d59376042c2e38337045e28343f2893313c6257c45281af845e03ac3e287c91176553c50e84e1143214d40b187ad036a06a450d96ef1315042e4dd833707e2042c0d7893307aa278c0d98a1d0f121f94a70848da66a22921ead707142e0f541618a2087ab24cc117878707aa2874a7088bb0f921f9408843d5926603ac2708a190fca39141f68a10835f26ec19b810b07a20f3ca488a1b13ea0d5c16089e3035e0aee1638a20835f06bc50b822f01d60aec2738a1c85775b7445a93bf10f65004a2394952ac65dfc40593f0835f12342e584870916288430b97271426287451185110c121efa085c3f1137608bc1d383d1079e52441e68cb9021606bc4978a031402058c15d848d0b96121c1ea848b1412185c4fe8a070a224d7cb108989124e282a15dc92f058227fc1e683d11972280411789e10366281c3c4814b13f506be075833513760fc427380eb05ae61c4130964b04221afc3d483d1079e52440d78a7f14f20aecbe89887132906be07586bf0f520b5cc3882612c9608440ad83d1079e52441e68cb9094a08bc0d78a87057625544cb42bb804615e44b241af81d61afc3d498892eea03ac16b987104c2592c10888c11096008c2bc829906f60e14a27410b81d60fc44dd8181066a0aec085892d08da04141e683d11972007400a8a01058628244a78787035e23b432285c50116098414241af9106510c4fd410b85760fc44dd8335035e03ac16b987104aa1afc3d481b33112042ca7088b5277e50044d141b389ce03aa0d7c0eb13c206bc3c49872835f03ac1e883cf29220f3465c84a51402058c50186bf12da06ac0d781b31312203ca238819117a259a407c35701d60a1c9ff880f1176259a407c62307821f24440896f140e543c9f888a5101e01d403c87a492df03ac3c9986b0dea177c4fd9443141125b611783a701d61eb445a8967a9c261ca380c25505590aee1f889bb066a1c0415d89a887ab1e243c383d5140d0aee0758023079a0f3cb2582d704220864c388967057612024b3c0eb05ae592c108815b0d7e1ea41e883cf29220f3465c84a5045e008c2bc8a6114d625544c88965872661da4aac3a7035656f2380c0eb2e0e25521f8c9bb045e0cdc19a80eb07e25c1c38080e7142e255649689fe8e0326ec19b822f07e21c04160893291671c341ca88b28e0326ec19b822f07e20cd40758701125b0b5c13098708e0326ec19b822f07e20b0449743f187a20f3ca48833501d6257c35f892d0e021ea44f0892f14060fc407889ff091a121c493848b141227f44c48a072bd61444c45492d81c203ac0118579079a0f3c07280e713c227acb2582d712d91c064af80e1066a255438096f3058e24b407889428e03257c070833501d6008c2bc83cd079e2594380892d125e592c16b896712db0844240876528f11c06075895f0e02259c27389ec92cf03ac07884e714c51c0607586bf07a20f3ca4885cb090e122c30b876514b229e45038a830e025d024aac0eb004627cc505895501e2592c16b8a6b042225b4c38496592be0cd4075802312ce259450489ef2c960b5c078821130e2299c4b6c5cb05771d9415d838292cf03ac35f80e1079a0f3c496892f2fee507c078838512865984ba0496592be0cd44d183d1079e5244078861b12ca280c4ff8513090e58844fe49658c360f441e7949101d6592c16b821130e209544b2848714c2144ca10941f116a0e149df837b050e0aa24b2c0eb0d7e0f441e7949114ae5884a0f8a53070a172c3b2974092bf278c4fa80e501e224cc50b848d0b96121c2458a210c2e5c9c5099889143a50fc3048a2292131afc19848c38066242237cc6fb0df2230a4abc6b106721b624a9c3cd07a228ac65c8a0c929f282430c89fe929714dcb2949479f164a8c949844f256111ce3bf8472927f08bcbcb4927ae0e6142486d091213a10448594547aa1a151a3f2ca1100fa24ca1f9c39707e503ae075842513511a9e09281f08b970f341e780f68b8f0ea41d689e48927039c07289912e0e261a212c3cb07a21a8c26043f38f1a532a1f8c61b0c46282424689fe87ab1224504414d84e20a12075c57d0ad603ac3538ece81d703ac27480eb0216277c4dd814d07e215f42b585790ae65c4cb38833907aa507a1f8c38d071226144da823909f10f561e783d10a426244bcf898b0a0e1d8caf8414d869a05320f1ca472dde26320a6c14d058e1dec2be856b0af215ccb89892b29c25f2c45d88c106721f2442589af30ae4cb40b88073280e26120a6c2370afa009c00e856b004615e42b98015137a5c4c4ea89a30c365e0a0a5c6232e6103ae4ed80eb021715f42b585790ae62742075c0eb0296078c08593f909b605344cd898d133217344cc83cb079e12444c786092eb24c32162c44f25f505369fc824107e20f041e583cd079e0f44b7784c13102124427c867b145a27540a68a4f148a291c51f85170c1219d498692e3259a4c0c97b85c70b963afc251842527a1053625283d50c120f2c0a692d1259a173428b8a7c829b0f34162814c87ab296c52a89e90b9a1abc5d642c5879e) (q (ReplayFast.packedGroup 6 0xd8600d80e5075a092412287ad10825f8c1db8783066a61c44eb430b8f1e4eda12bc257070e26da12bc249048e03aca0d874d144902260448249048e03aca0d874d136d02264e789810456092412380eb283626c40d4892506c202244c089b70036513c42093bf2802270c2be84871381022608285310492091c075941b1362006c1d6857f0ada15ec2ba82a305421fbc4d58257136e1e24a27830f109208140b0830b2e2a487c044828120b6489c2c5890a8fdf006c1508249048a4e5c4e3853100360eb42bf856d0af615d44db944f109208140ad816306560d24b8a4361939e26041158249048e03aca0d89b10352249400d828b0042004c49480d511de18e4493836121ce02ec54d922886c3006c151892901ca14c41d683610fde26ac1878789136d1fbe298801b075a09241229397138e26dc3c4944f101e21043f789d6924f18e4009802101aa24a44c0824521ae02ec54d91ce924b273c4408249048e03aca0d801b124a0b1c4db898113a61d347b6857d108227049df9447090e270a492c249048e03aca0d801b136e2604494874d03520394a279459108123be00d88a5853e0b22440c249048e03aca0d89b081d7277407589b70efa220419a83b9108a26941a1834d069e26ac4ac842913ad2206ba189a490ff00c4be140eb936e092412380eb071a0dec0dd898090470d3417c480f849209141a59870901b25d451c823112c103ae07589b6901708e40f647ef8d5e231a36cc8491106558a10fc665101a208a00dc01b139e267c16086d9136e24a411b96dd11761e144cf93af066a087c47487c9048a18649cf864500e61efe2e282848f57537c00e47938d46604236cc99f0586274a10fc21f13850c3e1b0830f06224e9a317d805073506ce073955a81d70e244d8401b8db212444cf86d9091e13a400d80132b721e4c10f824503660a1419a862f01d6299451d897901ce01f42b584e7151103ae10f89c3136e08cc3c380ea8c5f15fc2b6857b0aea5cca0d9c21f049215b412285750b8a1784140987109c206cc5208a4b146a258c5078337205906ce10f81b314ca28ec4bc8a1f14e208cc03e833707da4e3a0d9c21f0c5e28dc4b581b3142918be10f862e8f27087c12482451282253449d89250c3224dc1178793050a5f642e2987106ba0cdc49847938c320cd41ae97970b9a21144a8889706961384498948f12891d364c0838713611d1e073856a8e0308ccbcb46e78eca1d02317c0e70c3218ba36cc99f05860b0410f84988c8f0e24bf1421f820218d410f462f938e15fc2b6857b0aea270c4d5887f2e65177e1f4891c8b97121416445c7891e0b222bec51f283d15e63a683148ae718bc15f456b8f06556a252c23d03d511d61f6887b112611d43a89674891b1234aa74493802a0224bd744298d6220a447f94292a921b62212c4cf0fb510762fe87ee87e31b84373877487ab36245d3851b1afd0f46af9947a879f1af42e143cd807a04d49bb83dc879716bcbd843c1845608a41138ac886c708ac28f80bb2d750d763c38e8085770aec83d841525210aee2098411210903ae7ab9796802b0054075857d0ad615e42b984e713a10a76117943d031d07f6477987c83c70e5ca6541b38f0e4c72089c41524b500564dd801528a1042e837841120e9009e209841724d5005600a80eb09d6257200ac1b3135200544dd8337135d00560858335002a03ac34e86bf0c72009c37a875d0b9612540929860804f005408589bb045e171431c82c1004d042e19a80eb02261afc34e810b035e2a0a085c11302160cd44dd823101d61a7435f81af14621094546838928a506be3c885df0de9044e00a89bb066e0aea013c57d0ad615e42b989d113aa268c3c4861b0a9650e4c3e40238c361c0200ec78b2f1900560858335004626ec19b87bf137608bc1d39707079a0f4400a9845004e254cc2c8cb90039009e4e48a18802b078c4dd9707002a24d451482c307da3914518401583c626ec11783a72e0e005450b8933003b039c0d78110802b5c1c00e80150302022c075857d004e0984161890930e2084410482cb05da044c1e683cf12860fb484c9507083a2522089c1630a6a26ec11783a72e0e0d7443d889302261f2445d88472a9e07f43d681b5053a0ef4a2d87472cea299a14ec389053a29aca218a8c853b60e44e641fd81d6139cc3c411386ba20cc4dd822f2e0e044408980e7016a299c0fe818d0fba211414e41fd816a039c0fe89bb045e5c1c1b1849303b251d49d58a6b2bea29821b1c1e9070a0e641b186ff30a90d764dd822f2e0e1f1442081110226039c05a8a67053b3db4a2d8cf10925078e4dd822f074e5c1c1e683d1144e284449e8a43197214dc0738a4503c6058c21440238f7e0f341e883d50606008c0858579053a007400a8181011603ac1e083cb079e0d74374827707e24114847908b211a413c84b805b0b5e097c32c85f50b2a1eaa1f8c3cd07e2428482684a52efd0fc607586cd079a0f442c983f10d0a157432c90472136016c12f84a58c8e596a1f8c8f90ffe59621aec0eb07aa1afc08583350afa009c1ae81d305da1a7425280ea86bb03ac1ea86bf066a08641ae86f50f221e4a1aec3f10f7e03ac1ea810b0b8e1a741ae47e5914a527c487435d82b60f341e88cb902160cd4075857d004e0bb4c388255137608bc49789f71402) (ReplayFast.packedGroup 6 0x2741408052813b027425f81d4879b11a40f541d593ce3abc2c5809d03aa075c0d7844d0a7214f425d86ed09de06040cf88d707ae557c4288e1d0f3a0f342e881db0c7237546fa48d78a7214f404e86ed09de067c0c084bb13ce3abc01d858b03aa075c7be8e0f026a013c04187b30f6e1f5446b81510ba2076c31c8dd51ca1279e757809d0a7214f43b6853f0dda13bc0c0819f13ce27ec70782f30cde10547b88409003205a417549fbaa423c3a4fbc44d29b127ce29c853b07aa3b0c28a8513175527c601b958293db2ffc6008513180d2786c0c8009308514be29e853f304904e62ca97a8813b0a040d78053013a162c09c8167007611a429748378a7a14ec7938af71fc914be0d7844d09825844a9282531f2e3e4478787fb0e56196c3d144fd849a1fec3fc88e111b61a1c2af93da84bb11a40d7413980a6162c4f0825d1cea04e40ed84b92e023faa12ec33504ba059c01d8d2704a656543fd818111c212e429c853d2c5a397212ec05303ae06bc22685390a7a083c10b852f0272076c01b81eb0f42094c003813302621fd43fe87fb10021f5c3e088e104ba097c0a98837075a039411684fd2d622f049ca868893c3014c2c589eb1ca204e40ed84c10f4258444f049eb80a6279e2c581af089a54924edc589007a4e0a4ebd367007a375a4e1c411294d198e57b8f428cc30cdc68741af8a72198c62b89db0cc2275c331876d0a7627c419a89ed13ce270c4f4833d13d61a740d749ed93e2198433189ed13e627d66ef8ccc93e71d9c3af8f6293e3198c10782170a7627c44f681ed13d20e14b3849f18cc62fe24f7cadb0a262b524f6c7670ebe5b5a330c9db0cc214e429f9471041e085c0f6838528160d34b388663199927ae6cd8da693d334e42898d408cc30cd410e820f042e519433081a093b7276c331853b01bd279e71f8b4293b7198c29c8bb313ce1d9c3af8b952e3a51524ebc217041e275c0f589e70ece1d7c39d86a313b5279e33185390a7627946d08d990a362eca4f2c9e31772144c5d849e38a2a14846ce49c38cc614e429d89c319dd277e092962293b7198c29c853b2cad275e29c853f1b91228e0ee8f5c8cc714ec29f88a30886277c4eb8fcd0cc6276a4f0c1331e1d277e22a853f0a76228c221844f1f22198c4eb49dd801a58124ecd6111e1d228e45189d713b2276c7e6844f1f21276e22d84551eed27662b3935493af275c73784571f99275e23084551cad228e2b3853b0a7e4f1422288a313ae3e442308e5093af116c22e8e6e93ab1a54a0a49d18a3a11c24e7c77b2959273635c96ec909b147442649cb8d361a342c049c983163c324e3c59308b61cacb3b83de938b0bbc17582f50701270e6748ceb0a2e33da477c249048a0d24a0c45df8f72569a2bdc8ef0af612242ef49c18b9a5fe24dbc7850c8915ee2bd85df939e02241c29455136d171e1c294548af7171c2bd8021088e603c2b680130bbe27022e3c01b053e171a4dec215041a5fc24d8c1bd136126ee0369346936b262c0f549b184764f4a4d7c4490bf61d024d5c239281a07a24d4c0ff0051202e0de880a916f06ac11588b6934b04d425749a38aea16dc2da80710051267e6458ccb199e32ec3cf8cd0933b351464f8d030f3e353a4cdcb7f171e2e5c3cf8b9893331dac3ae86f4932f1474b104995845a01f42ebd3a31da117562eb85530ba9264e2dc97ec932309dc15f4015802a53fa4c7c01513b11f9e00a87e68e1f005438741c1802a0702076c01501d9263600a93c093170054a744989802a600a4c3c015292d261600a981492ff0054bd7497d802a54d24bdc01516b10b6e00a82da92f30054bbb4977802a5d6a4bac0152ec125ce00a974492df00547a8496d802a5c6a4b5c0152acd03ce00a80f292cf0054aa24965802a4fda312c0150c49258e00a93d492c300549dd495f802a4cc24aec015265d256600a9332805300540144581802a16024a9c5cd2ac915e64228841105220cc2bc49518e5615524a7d5e72c8e1d5a4a6c249048a0d1cc384193845e064a4a4c21530e9251611983be8c8f1df432349438efa55b24a0c61b30f924f6037923492771dfc7b949378e161cea49ac237275d24ce2cc97be85cb15fc1724931868e592a497c7892ee924b60a18efa9257162ca8147bd846e1ef2494c0a73081249e3c497bc924b0e54bd94881814a545243ec015053e006ca11486d87565a6241bc0352db5208e01b95b485cb1b0c17247ef8f065c623a6c591268113f61d5952284af56bc9bd40eb866e5a1a05ec7832e21022604481f1024a220449489b701d614cc0da8233003603941d68249048a269405e825712b2275c3c1833d077e2124102816102c626ac9cb89c681d703ac477878d276e272a17dc2330f8a1f249df8847121e1d241df425781d6092434b834f05f5091eb4a833b085222e205ec249104502264c082571252095c0448249048e03aca0d89b70e9a02f21b0c51910f902f61148249048e03aca0d89b1035212444e0801b058e274c185878728b6272c42487050a3221b427e94ed293602f49ab94aa84af092412380eb283626c43f789b704ae02240d585330036089c07283ad124a1eb410283611082206441b89ab2fc60edc9d58749060a243a492c249048a249c4d59397138e058c492492782c2249627489588fdf0224075830b1395)))) (q (q (ReplayFast.packedGroup 6 0x2a9c19c8ab894c30e8cb5782fc94bf076c52eca590ff9296e387850694b300d43eb87c12aa11f3e6ec87ce94af04fc0bf4a559dce092a529cd652dd62d82528cd49066e345a527c909066216cc2f04a4da4ee076c87c4a4ba7222542524c5910b2a46d2523c85b110e606400484aa948b00dc9b98a43806e51fa520c6592b0128fe2f48a9a83ef17a40fb4a3b8eda0baa51cc1eb074128de1c48b68946b1414519c5fb0895140e281894894631cc42aa4a2f86f20a6a4f0cc73189e31a45f7879f1839231604a81db006a0314b32815282af04d40ed8035138e1f3c0ab420f812a083a2b1d38d28be2bda079c58d0bd20f1c2798659118a158c439888d13c1032e0798029096e032c516c1c1087602ca515c119044128a629f873b075e0e7a513c43b0a112896911813322dd288e231897c944314842898ba4943f070c0df8028943b135ca784a1b866e0cf46884837906e5cfa50cc20b2939285e1d881710441285611d876694271a74180450f887e1c4c2878480942314fc0298c22941f165cb6a4a0d90fa0afa035c2af1f4d019e03580670441282602884151411282e01a81db26c528260c5802f0105281e2c9942e940702b41104a01989627fe6208609189d25d61a1897493fb111c22285fb0a1526ee2c8824c80a7014c4dd499380a6264a1f8c05307e127ce029980681f3014c07c49eb80a655c24f3c0532c3918560298614833b014c0ce49e580a637a24ecc0531e3d258e029983a929f014c7f8491780a65faa45fc0532e9519c602986708cd3014c33448a380a65fba447c053263121460299812906f014c830477580a652ca35bc0530d6d1db602994d68ecf014ca73414180a605023afc05329c91cd602993c68d67014c48b45bb80a616ea336c05312c5095e02982568cc7014c9d4453f80a61dd2110c053044114f602986712ca114ee02989bb081514e62ff80b108c6111a297cbcd13c9132e09881cd02ad128e2da8ed887db0cf4a28425d8cde3c4210ec4a30d66132a107d435006e56820ebc5af0fe507560039590835f1fdc3ce964082cf1964630409d88be5e5202ac01f0535014e02a821d0302083c10e81d502ce02740c5818100a6075c29c853d0a7e12fc25d825d067606bc1f68f7d0b16540c09a87f70f421e7427781db0b9e394431c81212ca90fb60ea89ea835f075402981af089a383c2c4952484bb12fc04e81d500a65f1410e8167031606bc226825d13b621643ff892a84bb383c2c595032cf21fd4c378f70813b08740c085390a7a06bc22681d502ce014c04e825d1e72276c428879d09de1b3404e825d1e72075402981d716ea3824ac5852e84bb08740c081d5013a1d7c29c853d0eda1cd210ec1d502ce02743b6821d03aa0974be282550662014c2c595032b2a1ff409687d70cda363c451866f13fd09760ea80530b1606bc226825d07da5484260952513b109760ea809d02ce198c7a9825d1c92531429d466383aa059c029858b12565484aca87fd0ff604d43eb88e102a6076c33186d50d121cac41b4735897e39a2331c1af08d239d229dc09d0a7a14ec0ed803502a21cd409a86631e111cd609981548a5f59e479e43ed83aa059a1e6c417294d085e12a8284841f075404e875f0a7214f43b68e6883ab0a0c04e821703aa0f3471841d587da02740ea84bf0506085c39a852f035e223c107876708c63a72107c3ed0cb214e40ea853d041e087404e8283034213bc3668e172cde3a2c701894f1be91d9e04e81af0316118c79f47359ea6281c75e452f842e0a0c0ea84bf013a22fc1e6872b1ea6062c75e43cd9d6e062c7a7421783aa12fc3af87670e76083c10e809d050606840d78539042e14ec1e6873487db083c10e81d5013a0a0c0d084b9097e14bc3b3875f0a7a14fc7d08ea31e8638740c589e70e762d445aa83ed167d279e0ea84b9097e3fac3958fe4911f075425f875f0ece1cec297853d0a7614fc2798db11b0636e41f68fb71d2e19646ff888f1245271e42d88871c79200e0188f0083ab27cc04e89fd0982584440181d5140200f44f38f531e12196c4e38f4e93cf280401e961104fa06bc2268a031e5e3bac18289e70b2e4e0a501c1af089a164ca924a01813a584413e81af089a3a1c75e8e831cf6164c18289e72da90756401821d013a27f4260961113e6083c0d08a0103aa3af4741865b138e3ada40fc33b2c1d0756b08809d103e38247a98f090826164c0ea481fac2206bc22685390a7a14ec40f812d026612dc7038f2f0ca6104c0c5859326ce50b442a81cb11c2575439a481f835e11345018a09103a207c71b90110826062ca094a09835e11343e7884f02aa4d9c503c18b1c6d280e0d7844d1c0e3cbc0c589d6903f196ca9e859326ce275c42a833b2b09200e04e89fd0982584479c8e911f2e3c3c099865b1406200c707818b02aa1f5c47b89231f21200e099809d1e7227cc13e8ecd0b5e016c1828ec5103e200c12f4a0380763a42500ca01007a00cc6fe4a019d2200bc70749ff9dfe04b46c782f505d527f6374821d0a7214f410789fbafb613ba451ceff02a604d445149f38a5e3dc40d7844d0b2e00fc9c188590ffe540c74b49e7b0de213a46bc3052efd22fe71b872b1c61087e1ac821e813b09cc04e47d9ace6112a0eac1af089a0f5c42a88e110b21f6432d88bf0d0e072c38d89f2813b) (q (ReplayFast.packedGroup 6 0x9542dd400b878e002a873c3c7299125562998954a1af0eacb5850af8a3e4faa4b3c73f12cd428662b94511861426e7e68c3c9aa73ddc61a4cd382060882496c2c70af6354a326c2fd125a0c02324c6490c9a2522651cc9d09f6328a5cacd410a422e52664c32f0e7e257a4c3c73f130d322e6458cc919a63354c298ccea11f4984934841320e52dfe96792e5082642da4e1d26124d2270c93e4b2d965a2dfa842ccd521032c7c19b8cc08cc319845a249a388a249c2259c5b30b6a13bc4ac84d90966268a730c14304412f565ea845b08ba39aa5eacff308be39820dfc1bf0229070e00f81c317a941f63c886f4a0eb33546608c052dfe2e2a837c69f0c4941ae71b82fe9aa718947414d499946341e6838d530f3e3522107c459041d41861188b32a0b7416c80f8451204d416e22f84532151415e67f8c991a6e34ac3cf8d349743147428f8ba0a0a33134617833918194136b818c0494572c3463f833d1871049e0938a2a8d831b0429f5047983631345f68c670f3e31c27dbcc071f6e2fd21cac3951d3b1c3474e4aff95fe2c024a5c3ad02c206a47b986b10dfe252a81bd53718713d4e7a98c00a05b07743d0501d8f1a1d027c5cf8b187140466249451185d3fc617e839505dd3fae0578444942b0e8c50a839c931b05ec4c64fe5866a514274ec6a31d393f365bd838d190d30b61c38c2c9f6f0e345b2435186a2284a7d0d45118fd3e5ea288b0c9f232c4c28e8b0495ff2c4c1c48afe9f175bf46404f7d8712309a7bbcb73071a31ca7b9c7830efa321a7b8cb13071a2baa7b1cc4f071a2db21dcc78307713d7607898689eaf315ca2a8c309ea72fd460396e716c918be31783a29ea313bc364934e9d9f262c7674f4fa20211849404f43985e515462445bb820e16ea79fcc0128a22fd279ecc2f2ce2312279dcc1718da1e7c6314f3983ca0452797c9931c113a366278c2f16da3a346234f27878e582a78fca730739360e9e1891c8327304c0c94bab84622c02510d07b249e062c8bb43d587aa28845d585151b053c4e261967c9e23070428440b3842202cc4af437b85ae0dea787c37702860bba6aac3b112be00a41108143066534266998d4b1a1235543cf8ca49e1b05840c94a57925a295a1a2c2d706893c268fa81db229d1b1636285c29e0f02cc4c581c307413bee1d782209dd71a54bfd4ee787420e8c16b83829db3119c9dc487785ea21da767ca1f0741272601789c89d9b165cb504ec587460e841788e3087970f141e54ec38bfa14fa75ecebd22092a0e0298a8304413af622c93209d6f4a4c843841725693abe666945519d53a8e20384090aca579214bc297309a0a521b6c36f1d460ebc4c98ea306da14ea751c297052a15bcb9d4e9d8f1a1cf274bc3030d952ca65998d3f2dbe34da50dcf3b14362ca45994a1b94363c1a748c34d05f93a2e05696809d0f137c3658db98cd236e2741c6010b013a06106821b03412cde1d18b37074139ee21b86009ceb02b414d4e6fad360882734c77f0db939762cc8737122d395e053848082b3062c0ac4bc985ae0e823f0c7e10a42144c5e447118e221c544c7466d9e3219b2728c3af0a7e2e263318b889c7f1d8c71f4e49a4ca41dc209926c97632ec44f24b9b94fe566259bc2f107052c9e2908b9a962b2c9c59b8b150f3e2cd22dfc5bf0dea1afc1384e45828212da4c6c0c913190dbe2fe836e9c7f18043614e37828e1302718c7172d4533de0f38cf69c3b22fc06e4e1786360baa630c01718c1383e0f288bf13d6003406c436f86de0a5a704c0530819381e31091d4911f16ec44749fd93fa2472701c6c30a7d37f61a389cb0de9375e6eb901d082e44826fac053081137a602380289bbf1afc1a3801c9bb31e2c4284345868a52226ebd111222e105480d4dd5869a28625c4c7110b011b0636086c50b012af62908b88952b2afc54a83371579340e2a784ee939b34244e68d5496ff340c5bf8d609b9308c454b4db98ce213026d8d1252236104c8144ce98ade33a26c7d1b1231a105c8204a1b9436363a6ced76d233d366e86390d108a243226c7c33b19fd35964c9840a9a4f349c8c5903f0826464a693cd27082e104481b4d27a06a10548c24d17a3224624209903c8d871b1c36185809a230a6c687c57705dd33deb1180d902fe22fa678c5fb0a7d33a62bb86ca98c3007c0bf4c23844205fc0a084c0979b14fc1c1876d0d952ee61b6839a97630db41104bad89aa05fa5d2c19d06aa1bc637286f10a7d2e5e268853e94af295c1104b7f86762ce25bad06b249e104c9284b61a02e43cc20990f4943b01b450e4b5988ee4f0a202c40509dd2a26973966d212a104484f47a9b01a2a243d4905095131044209905685770aec544928896ab170c4b04b51a2a6062c8f84b3f8146035253eca7d22152c8e36a913c961313743ed4afd8426082c0f64ad58ec61d6437a4a8faf6e2e4a546c04508d2567a545c17f04412a2694c841720f92a1e3ed84cf21012a1602097712a36279e4ae89e69507134c2044a7f832e066c1104a7d8daa443a53dc8bf01b129e64c58220822b048c08a82208e6706ac37e873294ef162c2c8913e94eb2c8c7084a73847606ec0f54a71842608640a44a6facd20ba40ba8a4e94db258439d4a6b8d3a3c4a534cafd15f22c0c583879f1611299e5f88bf514cb0ce46024a639556) (ReplayFast.packedGroup 6 0xcdc7864bd1990231d428d8b769797372c5e88bd70a262f2a680c33d1a0156d630c8cb0ab5f43c40ef81dd2185295601b8a54ab432f7ca288be8ab2358a410c952aab1754ac1645585980e2d942908c00ab0309cc8b2d33105913746990853e9b97374429085151b9543c68b2925503b643c2abbcb6b16ee2de449a8a9c8a3314645bb55718e8a0b22ab6cc0b28a2305a26bc4d70441559e02a853e842f01cc10b54db84c20b2215ec2bd29b5557e15c82c8aaa328341645549980a2bec60083ed17e91b063ad86c0aa8b08d4b8546c38d8625eaa9bd11f22725344811553584ee5b0a6d0d7531b41473600897849b8337041c68bc290ff45fc9539083239a0f2409a887eaa4f5a6c0f5446f8d5e058c23784ccaa4b076cb8048c588ae2312a91c54d0f2d4a5e94b92af08224a3aa90c0112d81544618e836b0a7d54361d782e68ce716f43395507ab8a09327efc0e50ad51f9e2bd95db0fcd37d67ef8df4837f0ebc0df54cb80a6532a853d2c3309e4bd282fc41120bd426684c90a7082242326e3c4db2a1135564bb8d549b43368428c8dc6a75701a4081407180e200a26e8d3ab1ba1322e115854a81f3318407c4ba1991633325cacba11729334e95e939d21210c7e033831f19a553fe1088369066553f62e686411cd3573c73454f181ca01f4c41437786360c741bb8949044126a607d89a8a9db04fc4ec4dbf8d6258fa690d7651a421ae46df46c588061b12a74d23f08a643baa73c22d2c7953262d48f7e86ef08841bb92d6a4db4064a64926d082e46aca72c1d92271535e776893e934326842ca858b25a54c763be931ca997138420454c9a1064a3c20b92aea98b5cd4b6f54b7837a1422450c3ad114152ce05d810c968300245a046c18ec61dac3b786c08287050c175437d85ae0d143b1837ca95b31a4619838918494fa62fd93b8a5d34fa484a8461203528beb4f92e9258210549694375815a28ba02ac5fd06ea01544ec42c5858a4c32a4fcbdf292a30ca9ddd3bb29392a3ea2a8a8e8887110c544549d956a02ec5bb549b81421202a4ccc0519aa0ce466054178f02505c3c086d6a92f11fc29d5491987231fc19c8c16a91f258439e547f817a2d9a038c95d00e151e6361947aa8e32574a034a038152280a4ddc555272226ea73fce7f0ff1516606980cd12b938c67188fa7292147ae8f58c4098431b542c389c8970f2a246eb844388c2117cb5e4113875e5574221410b880e10242b78b86804f044c013810a877730346108c4d077630baa2bcc3128a70cf462d5081a8aa4202a21c4dd081150fe39b83f099ef036c06c801719ed27564ea86f4a87b2c4cb8f8c3ea87308b403e80e527c25c225a4cd411a260cdc5a4542f95d60cdc5b353f9a7f22a4aa16cb05285730c419b8c0e8cc3198469d542385863e9aa10cc3f28a23202a0dd6cf250e1cbc93f53ffa7fe2c329b9c37526e5504e9cf94990221502ea2a8b00a7ff30e419b8c16a7f358d455553f7ae2e2c0a35dc6bd0d754fae3bd94a4a7b711942fb93b08d031a0446e4c918bd632426dcc4dd1b725422761c45f21212c6e6658b1b1809395e0508e56971f56bc7618f4695db2bb45c78aef06762e7a9eacfa708d54f4e55594511569044e931811320d94f464a29457298502ce10c80b2a78f2aac55c833d15254f0610581eaa77751549da538fa71e4eec22e845f24fd4eee87f845b21f54ed65b580bb15554a4e98f91032526118494753af8b8639429cad3af272a268e22d89a2a75f499493f844f24e54eae28d8dc4a7535e5493053a38c9e0a127f8cff106014e86347869f0b014e56930845524b94e3e932926108c243ca9bdc07d0919292e2c88a4b049d4ddeadb824e925b0b1c2bd83af1ca21d8c496876d06f94dce2fe8718a68360249a05367827e0baa9afc41701394d5e2da84808d771d8c35d892ca6a717ac54d4e098b6a38229a8c6350e8a0404bf3534781ca4f829a0d6c3080e4f5c2de8330a66318d49985333865a2874195533182020afa997c46501b115ce1498572a65714fc4c986ca8d131b0c1964683824a127a2abc6890aae1a0a3e8c7d102a54c963979792a6430accba453198c3642ba973c7c926554b7630d8810a5b341cc3959076a5af04fc1764e459c8a130243ed797077e5d9c6e6457390fa15ca5aacf1916a94a8e2ca9312a5330c6c1b48220a4db49ac88a81dd218d49ae0ef81d9231149460f381e5044148d61d8813f2a2138fe3b58e3ea4531594a154e6185da24444a7413f827e3982913c6270b85488e3868774a43f06f4bf94d9d92de12026cdcd9b1b3a116422f9186888717dc221520b99be514466551f58e1628cc2354efbaed219bc0a1c143027e3bec1744cf1889217de2fb8cf0a39f5774224519394664e6c4284a758bd629d2888c03f222144863a794b69ec73d8c6174d0b88ee342caac4e038762380a4b3c6bf12cd2f261808bc905f9444601b803b218d3e5e7cb8b00a20b4414ae1510f98b62c1461883ed18ad4416bc8966a94b733a429f44b5896a296a87ac58b2d692ede6d38d3f071a2eda5dacbb51b4a0e3469e47e18a821f8245bc515116d25561148954944f022407644cb806a132a1fac59107e9278e28f89e292af1e0c4ab49c58cde27124c8c6351321254e3bf895285b71b2416d450f8c5a143a0e2c1c5144d3c3e33b8f0e8b77))) (q (ReplayFast.packedGroup 6 0x124c3cb82c117e20534a0e816d02b63a0411f8d51142e137c05880c9020a11342438a83060219ec352846b08423e9c40387d9122e1bdc0638f8b1ec6249ca9f908f0a8a22e445a83b51e19031e3bb80c68fb31f647b18d271bae34044f081d907122daa403c9c505f11f6615d80c6887710ec2354493829a02c4be64441a8a22daa0a6c4eb09d2053411f8d51142e337a0a6c2c1047e354450b84eb09d202c45f880c9058e5074740816f088205349b3940514ce4e3c5774441858208fc6a88a1709d613a426f848714ce1f62065cbc9074502c609484e90161031e063945519fa34246968c971a5e2e4c1d58f5c818f34c46bc8cab174e35fc4aa8d8881630b1c5f880b109d65f64a0e816f02da137c50c8e81047e201c1608db30192324c0a680c717823e9c17e86a508d6367424a40c797e20b1c05884eb2fb203240238493047e201c160941d02de05347408db309be28641c2818112fa108406384950882391435182f5147214bc1c18a250dee5244493945516d622dc61b40c781922fc40588047283a0b1c27597d9092608fc40382c102de05347408db309be324c0b68a19070a0604082844d090e032c51684c10cf61a8c17a8a3907060d5c37b89c30b8a031c8288777933a5154684983f1335031e5129421151e2f2c3bb80c6938734041ea9051138502c61d1839b0e1a0ebc1608db317e2032411f82c7283a2864946804709be13ac0b78c932fb205344bf81c3016211ac24a84812df225ba6d9c1291aa32fc4a064d47923a3d5a690c7db057e4cc4bae4d159d7a5722687cd07222e44fc22d91389a0f341c968845d2619341e230845f259534066eb8d27006a29d63d48dd714ea2a22651c3351e7d2fc61a68bf0828b1cb454440cf828a033a5f8c2c1058e13ac19a8dbc8fb32fdcab695a11a0a514461985018f3e30d2191cbfb17fa2fc43cf8bd8819f02bc28087d881930c8c65180c901a2033c6a4823f26aa047c7724ca3847e35241918129111f4f2c0d047efa4fa45c40ed90fc864704a40928d49097e13a427583230e860c041638a19283a05bc11f928d1d020604160814d26ce56145338a2486470b1c6a484df0fde13a424a84b909d612fc1638a19283a05bc0b6823f251a503474082c119260c8c748814d1fe20bbca91836b111e0a142cd8916829b15c42b485e102990c8e1d1839b1e324d2c24093750c5e4d9c19185710ad254a2649ce0914471f6c14247ef8922352425f823f09d65074946816d194609246808a22876b23fc44b83b51a0e3f34bc187ef0c3618646494d079b823484b3a8c64933b26746a34d0185822f043a1830119bd2f061b38d0f2ded25560788954933b341c4ce8d010b9a0ce45e096d91a29031e0638d479a0e26746a38d009a9f49f4839841524d1328e6a4823f251a13ac26f8491090e12fc17e8ca30e86337e5338f5299470e1417e823f251a0b1c160899f28aa328c66f4d4989d233ee19a8cb3869a3cfa5d4c59526292e365c6851f19f5146663a851918ad087e2f5821e8e2755749fd829b0e26141a547ca8f19662ea26a3c3b91a3b17347764d059e765682063d671018e34142e68d489a0b351c6508d050f3e3542683cdb3196a34743cf8dba99f331f42e68c7e994730146a78cf8818f51444cd822b018e341c6514dbd98062d945fb8bf517b2301430d85cd04520d72511c3e31445356e12997552545353e2e690749a3f0e8c1cd870d2ff534666298c5b18823164b6c8c509a1b04cc9ad4a25944a49fc8b78dd321f52f46a9f8bd099672e9c6558d0d1a612f066a78bc11966343630d8df69a0336f468f8cb70f3e36d25cfcd5b173d26deaa18f8b25611ef64ab8d0c8dbb18ecb6644fb8f7a3402063c54b09f622e445d88ff11d2031c36e8d190ea226da567c7bd159e08b45644ce983724c9c6748cf09f231d0c1cd870d0e752b3e3de8d0116712b1e3bd854a8a272b1c5648513159d3c3644f8f07986e30fca378b6a964f2c9cbab48a1845a22826e5c517190137269028093223136a68a5845f217d357622d8451233533d684a908d08b2406a679c22303d62bca663ccfb198e5cd49d64cc1998252346794cc7998e523467a49e99f222c32288c51118f5259e4f4851d12cd355e21488449a0308d46e44bd38af600a468080d49477543451d4bc797ea30045fc89d1180d2ece07280f115612cd6050810292c71b1c4b14aef96de3d5a1e1c3c3078a4aea548ca9115dd2cae5958b3495d314c429a85371b5109c62dd827095cb058418c4ae39aae145c69d496793d214446ae452f92ce14bc5d98bd30a2e2f1a17dc2fb298527be4f78ae315d22b5a4f7cae513dd2ba628b8ae8971714742918b8a9b4314fc2e1870e95cb14742888ae49313262483e4a71857e29c450640838f6a001c0414d8381662422680c98b029102de05b80752f8129462268d8293c725346e54837906e2772079c45501e526466808a5089fb1cb427e47e7aba21f9a4b3c9e31b411b161a389668c6318c436245f98202264215ec5f9057928d60578a34950315ec1638a8093a715ec16389d29d0f1d6c74344b38aea12ca72ec0171e0d0c3e1d4830e979b0ebc5e64a6f8cde29ba214c33b085127f622689fc950b15ec54248d38b0e234a6c1c1e51b0537f639c8e5c9b971afc6fe47338a361cca27ec58d09f926be05389ae97af) (q (ReplayFast.packedGroup 6 0x536493043619a8632746928d4d06c22e6252ac337197d14066198c2f17be1404605475d83b62952373c75d0dcd2ec6ac38a22974f16d47ec49f38a7e0c744f94b93806255825c6c58124463d1a123c4d3048d2a9e5ed8c0b091a2a9a5c5c05f02052d66109854296ab42b402e9022966f01f47cb4b1f88e6307258cd3fb08d52bbe26984ee957b10942604a65a04644e420a911e94b7422494a8417256d26fea4a97c7288d26861c28f56933b0204a018e7683eb07d458f822f19a925f630d9738853317f414c41ab850206aa4aaccbf19ca339c3cf8c8c86db0db462d487f8ea25a9241ac59b07d118de30d9786885320d41f4441980aa0b1c534863718e2319c5f6879f1835091e036817e83eb08c411b8b18835707d40d58247069e328a123c3351e7e0cd41a1824683eb0b0424581f5069e0d2c21441f5835607d409582c10236122c19a89a1150615341a182ff1e1e21fa11fc3a3279628520d5c1ab03ea0fac09282c1066a08fc243847708320d3c79f48e596ee51545b5483f9e3e0e8a20cc385066a01544ce910f2b42264c7cb861b0832247211fc1ab070a07d41f5812b0582046c139833500aa0b1c11f834b1f2e13747a195a11a0a08c4a2a8c3b186630d43c2814a847f0e1419a8055047e26741a195a113263e5c30d8a6506360c7411094ff271a130420cc3d308323124b2e8c2e88331734768883f08310dc626d8ea28357122c0fa812b024a0b0408d827300aa06ac1da89bf272e101c9eb897d1be906ae1a1834f03550db602a82c7186231045828c59045e34741db41ab891612442a68a8303562d6451a873b06e106ae245854d06da124426d82c70356247468c43718a9a0e841b8887f89b6228a0fac2c103ea0d3c1a58ca3091610a626e895483eb0b0452d81f505820cd41a1887f048f0154163956d13265d9c7cb8247085221f61178c388853264cbb38247085230e4422887c90ff0494245849103e21d0c43f84db00aa0b1c8238a6911ca18dc4898f7683eb0b040fa83430696296a547c0552a9129969cb84ee94b70cd44d049bf858e0c6c4df878f142926fe18d813f1cc20b8c73749a180aa0b1c6028bd917ea2fdc6018afb0b9a186c0fe41f583ea328c02a83b492ab0c8c5fb43b589ce0d520fac12505820d3c0fa83b5070a0cd411f43b5891612444d08385066a01541638105076a310462180eb18962f8461789551c3e108436c43b5934204146eb8a89076a083eb5b820f18a25f245f141f5866a07d41c2823fab4255b44ce823f0c36264c2e68ed10d6239a24c9cfa1187907d62a681f48def2fb461e8c5b19062dec4ad94aa8c6f23941dc89131a3a31ba0fac48b09220494095811b14b6136c0d5c385066a015416390471a3229a425c8c130c6e1bdc0fa83990e16264c6258c43181a2f84617982916da311c3bf861901e208bc0d5886c93272394532891316e606ac63548e59876223e61996d9186907d66098385066a07d40f581a3137e304c5778a65111d07d61c283351d8a2af454781f511ca244c4c948e598e631bc6358609296918de02a8a6918260e1419a82c70e7618dc29f86a911ca068c57789bf9896310c50089bf185d2bbe5328c3f18761824a7e48e5afe62cda31bcc1300aa0b1c30b863707d2003400780112ea205fc2838221034623941dc822f14ca212462194f517c1239661f8c3b11ca30da55eca8f14ca264a547cc3f187630cc5b5946d186d29961dc822f122621245f394f518bd296e095811b00aa0dbc5d884db18c24c8452d829881d731346068c2f01d62c0a516d7231875289628f8518929708945f58c3b1832320c6148c85129631924c9ca011325285e26d84088ac713042678562940b1db49b9853e8ac3571c61f45598ac2156430949f98e7650545aa49c5936e11aa4e1d0150942419a4dbc93714661cea336cf19079e19b24cec055058e2c3c63e8c832cba30ea0eac1d51215266e73a82be90ff0b1c0828a011ec621fa4c9cb6d18962f84a558c2e92ff264c206497d8ae25a6caa949559af622de82d8cf4892b02bc24a8948876b2a2422f8a89076a341a44fc0953031223e3588c0a90ff421c95a939d25350de64a48379171d201e2cb93cc8fb337bc9ae4777848a01bc01446918c3230ca2a2cd8928aa34ca263c0af088d12562828448892730cc5b8838718490ed62308cd286e70ce4619423fa0a240420cccfb718025614a0f8bf481eb02b409f83731a21032636084d880ab04a402a40c7a9be56943a14055824a015411f888f069a0cd427480550192011c11f80f5144e0e1406389b481eb01540cc827309d2137c06482c7002e03d41da849508ee01540f884e901920e146a343b5a43e121c058846a82db05b45c58b8c82db33bc55e8cea829b116ca6c411994ca330a063c9f92ce2281202ac12500a902c6a79840680ab2fc402a82190232507202ac12917e20534a0e816d1d0208fc6a88a1709d613a426f80b1011203240c082c709261e5c0638495060219ec25d86910d4a25bc1da85c504ee382448b804705f2120402a897f138a1084046852f136e21fc4938d530a8a22e445a88ff113e55947e68f06876b12541da8f63098e11dc0138d271bae2a2441681d91a0e256c2e68b78898f24742848bb7176a14bc2e6926d261a4c048d59139098e4b2a1dad2931ead031e27582c709d2) (ReplayFast.packedGroup 6 0x4e545cc852d115a21541eb926510aa2374aa3868a81630e641cb854f0f1e150438d81cb16ca02c40f589bd06da045c29d8027211e39246fe82cd282a1cec9338f470e164f6c9ca852d116222b43ff88dd11d60fd48a7453b8a9e048439a82bd89d25dc208bd809268214ec54180530ae216e42de85b50432045c05082bd081227ac1748285099e0104538468b87ea47c21b6c54f016207ac4de81250d1502c62738a5116ca0e14058849106d902c60f281bd037208541088b6507320e5c3c7849908d6112c9cd856f0aee17dc166900509b602c4365802704ea0caa5b2c3990f1e2d9424c84e916ce084c10a81b9037a07942358aeb273626dca1f958b162d2d9e5b2849909d20e642a7878f03d6119406980cd16ce26f4345c57b0f1e1a2c349c73b13aa1c24383898e8d1715eca1f86930d162d425b4c3b10d7e58a40bc89ea96cf15ec58b83b112be08842bd82c92abe0ac4ac88763289a38fa5b2c3990a9e015424884e713ea294409281ea96c73a2c0f54b5192ca0b220a0c54f1b8e1304a85811702812ca63a293310c6a2e5c3ed4aeb8f1e2a749db839727f52a769ba84832cd528debda938286cb348c69c8b29036a0d924c6c089131a4ca2511d3411971278e01b95cb270d1d363a683f4857b545415e853e93374f147f581ea93033b4c5114953aa561b2a4a0cb51209d239609481aa8f574d44164475b842606ec4cd43778a46147c640414386ee050a1aec28106b91b7e0f9955d2a25059e1e481668d870154276849e8c8f13040f6839727190d1631a82c8817b02f457584e9068a2dda1aec27727450d1605e8aeb00aa2a7411a854106ba2df43bd8ac71182212c1a28b6716d625144728339070a3edc1a88b7a868b2dac05e8aeb00aa2a7411a835d16fa2b1c460884b116a4efc1a28b790a822d941a487ab05862d8c072864716d20df4754828704aa0a9a1aec6c306ba2dea361c34516f22daca2883350a8223941c2833916ca2d9c36186a106011b0e3c68981017a2bac0b886c30ade1a8ca474345868a0d745bd80bd15d6015454e82352dba22ec47486390a8226045b5957711ca0cd419c838516ca2d9c0b886df12825fe45b1867b2c5235a43ad86c7291d1b7e2e68b6c868b1b7c5b380bd15d6015454e82352dba2304425878512a62dcc364834492a72df41ae8b7b017a2bac02a8a9d046a5b7445c88ff0a822db44a985cd11ca1cb499246df86ba2dec05e8aeb00aa2a7411a96dd117223fc36f8b7313c60ce45b549e392762db23d5c38511c91b7e05e84df15d50d1605e8aeb00aa2a745b583452fc50d7605e87aa868b2dac05e8aeb00aa2a745be8fb70c8e0d145b440bd96ca1b7c5bb80bd16fa1dec1ae8b792d2623044258b6b127e0cd436f8b77017a2df43bd96931182212c0c0898116d6239451b942f070a0e245bd86bf16d2273e75497410e2a09a43ac89838e22278a220c77b18e6273a1aec6df16ee11045b286df16ee02f45be877b0462152c460884b066a0d745bd8791058e2a7405e8b7d0dbe2ddc118818116d6260ca1741ff917607fca2540bd96d61b7c5bb9451030202f44c0833d285e2dec5df8dd898e707fca8e4bbf96ca2dc63838709131e377a51bcb6b0dbe5fd45bb499582c6545a4c1c77d017a21444c083bd0c8e0e145b48ea90e221c5413489e291cf08bc357833d2c7d1b7e5b686df09ce2dea36fc6df16e6244c5b547e9ac3261fa36fc35d09c22dea1aecb6d0dbe0d7454e46df858e2de42e68b6b0c570cf4a6b435d96d60596116807d0f060cf4c00955a817b2db43f48b7b017a2de41638629153a2dc41ae8aeb02ca01f4116939f0f8e225cb7284db16e50d7605e8b790c562d8c3148b71058e2a745b686170ed60d745bb84e316e661fc36f888516ce206c487825502d10d7605e8b790c562d8c3148b71058e2a743f48b7b16da185c3b5878129c22efc45c88b511fe4efc43d890f292a095420a8b6b02d251fa05ec7e916f62db430b8ed111da22f41ae8a9d11ce2bac05e96d916e6138cbfe8b7691cf0d7454e87e916f6185c5b68ed111da1f2c03e822d132a4e7c0728c8c86bb1fa45bd8b6d0b9a185c02a8aeb16d608bc19e835c8fd31fa42738b7688eb039c9cf84750f89005600a97fa8fd315040b287ab89d62baa3b2d44110921f2c441968f021d05965bb87e90f562de43b2816515391eae5bb82c70c521eaa3f4cc7316ed02f65b8863516c6039457580bd0fd22dda3ddc7bb309502f631a8b630c522de430b876b09c62db45b98ed10b9a204c473825511fe24ec19a947b16ce02f45b547e996e218a45bc8617046a5e0c5b647bb8f9222eca3047ab953a2dc45b6807d177e1e043bd8b7b16fa1a5478c4765858e2de411881810f0a15043b286170ed65b7445d88e90c8a17146398b7b16d62394a288385066a50bc5b287ab2e8228dc5be416584621e1430b89832ffa204445a88bb11824efc43d87c911d219142c2816516c618d45b88bbf2a1e3d24a75807908b2025473b87bb018905962c282310a620eb4072890f27c6612c088804f0b5217ac016809300fa174c46788010f32026ca8c81650fd132365b1863516e131ce1f68b6a988f186c9d980f127793096a8a8dd0983b17ac1474c1baf1625025f8cbf11a7608bc5a24bf1846e41825f5c48719312ede02a82c71abd2ed62ca95069733)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e743de8901051a48fc2ad85f30bde26542e946cb929209d48348273244a0b048b1818b125624f43fe81cb10ae036c22684c50d95174e2e986d10ba1265620b84152466305491d46d18efe1b44a7141af8b1657e420a81ae92bf162c0d7950292ab162c20a80511725252613a906904ee492cafc87f70f3a252431c985d04ee492c9ce88e52475252613b924b0b16239491d84152c8124f633695f891cb1704037893d08191ef614f82af0f79237604a8093247e01ac8f647bda97647b2365c46924651b1e0ed81528d43076c05e466da6b2054a323d43515361fdc2ad96168bff119c9aa45b9815e2e6a29dc1e7292e4942237c46501b5106674488632bf10f9e224927087af4e8c24f43659ef21c02199c129093d0cbe4b08e82836b02243c585db0bba523a075c10f30962b3a063c04f172502c627384e901d61e3c063873b01620b1c13998110a9e123c7268707036e1c2ca0a848906aa0ccc0ad93cb016a06d2075c54f01620b1c2478e4d018e1d0cc08878f0e761c1c0db8365091250541c283d727960cbc075807309d22c5c26d819394d2064c28040eb8a9e02c4163848f1c9a031c3a198110f1e1cec38381b7282a0f5c1b28489070a193c9e5832f280e0f9c142825501d50f9e19784db06450f5e2a780b1058e123c72680c70e8660443c7873b09121da41b280b513ba07944f5815b0f1e1cec38581b597e62fec5ff8aa517ea0ea429b80e7036a4dfa18fc95519b9031e2a780b1058e123c18f867b06ca393424484db09d21a8c1f389f5083207c40f593cb070a08544f280c720ae0f5c557441981620b1c24784db0cf61a8c27483e713ea0d942dc854f063e12fc726848913ba56744de97710812031c1aa864f004d0f9e0588489091e153c25d8edf13361a8c27482c7063e12fc1b28e4d123a56744de80c706aa14ea063c0b10912123c2a784bb1dbe266c34f82c70af625e43518e4d0f1e38fc29f873712c25bd413480c686cb0b0c05843458b224dda18fc57b00220064b1189b4836f06dcb1182ec836f549c0f840b18a9e1e3c058848b09060d140f881eb042608540dc81bd036e0c7c25f8f19282a1cec678951509020b24998877707ce3f1a18fc4e70a9e0d140f581bd042a084c058848b09061e3c18f891d15d64b1c26d958b19d10c7e26d854f068a07ac0de8215042607c41cc8385170a4f2c058848b0af6120c3c784e913ea0c7c2b785670aee18b43848a6d25ae252433d86a90d9610641959581050e17fc24083eb0b7211bc3238d231a721c141b2446f95322b645698acb08dd191e119963f076e2d1c6ca88450fba26522dccd2b15a235aca9c8d728833153c1a281eb042602c424587db09022bacac5431f8a9e0d140f5821303e22e14058848b09060c7c99382c906f334843a24345816210644de854f068a07b410994df0f1e02c4373983d090626bc24084db06f2348424582c8868b02c42458345016216e424581e50906588c39b89dd0a9e1e3c29f864709b613a425d8edf2ae22bac7c9925102fe0ca48b2464789a23cba2dcc0b10832122c3c787431e32505439d8397137a2e3c38593db2ae211fc928969d09b319d416444198906122c3c784bf008a3c64a0a873b09b624dc06c89dd0ed210a49ed949a816302c420c846926dd10660588647072e1e3c336873b0ed2505478c85b90a9e07ac9e590050d421b1c5fb8499025206ac197805506e20e1425c84d909ce413420c46c78d420b0424c46a18cda3c64058878f0c8e0e5c2a781eb04261cec384831f092215ec16482bf0cea045c53683e513151a2e5fb8aa518062fd4bf08bfa8ceb099415f466d897e02c2323c1f12f4e1d0a2dcc39930221a8499b81f08a772c5c9ca43d784660edc42288ff180a54e43de431f8a9e3d1c5b141418cea35748c48455230d03f629a85331b2102c605880fd0f1e153c0f694df028212640f886e706f206dc0699550828312642a781ed011207c4069898b022f098c16440fd8d4e02c6058827301fa124402a80b107320e5c2a781170dda0d5409281eb036e2944b3493971a31045e07e80b10f1e1cec3b488e481fb02c42a7878f0af6126407e86ed0de61b9439d89370ed20c7c23581e5299609ccb4b866c81fb1264274857b01620e642a7878f06aa0ec407e94150e7624dc18f846b03ca034c066811712be050218fca3527b607aa07ec4990162153c39b80fd063e07ac23581b9037a4e6a18fc76b093213a41cc8355076215ec2a7878f03ca034c066853b022e2844aaf8d5481fb126427480b107320d541d887370af60e5c3c7853f13e61b1c19084bb27420c7c235860101a603349288bd301fa567218fc54f15d611945ac81ea8283191c199411784c20c7a058c54f0162045c0f58a510282124462041418a9e045c0f581bd03720854109878f093211ac575844b273626dc2b785770bee50fc26d958b0d95045e05883990a9e079408b81250af6126427480d3019a32f458d895f16d1045e09281410e6e072c1cb80b1137a045c0f2853b093211942bd868f0d3e0b24142896504ca0abc30093a086db0db4164414183960e5c05889bd022e1e3c4ea878f0e761c1c3858f19137a02d40588399070a153c26d84c1028214f40708ccb158255cca4187831b150db615a8284822f139c3c785410e3637f416694150e76201c7a3870b27b6) (ReplayFast.packedGroup 6 0x3e8c43c4081810246d20d6c415035902068d983ff010245d21ffd1b307fe434c2c280732bf21fd442d881f232e1ef420a968929a10ffe8d9804500c604944db8a8d2342455cafc87f510122294480408184e60202031c3ff00c60d748d99043231e105c16191b50f3e455c7d391a108a25e523cfc3ff00c6410c8c791b50c7217ac521986487ff1e7c86983ff22ae46d431c82c31f4e468422c8a3e8f3f0ffc8ab82c715190ffe32791b3236a17ac03190430c720ffc8699865035e11643cf919687ff0b1c02289b7234246d42f58063208618e4c328455235d018e46a8283236628d4031914d00ca465c2d380490b1618e48da83ff21a600dc54d8f7f0bd617a414f8a5087ff28d4032919707fe0b1c23489dc946b28d48cb83ff236a010c163808b11aa18e4161864b148e434c54d85eb0bd229468ab8fa72341291e23480d91cae13a424b4a35858e28d4869804111aa5dc4a6c918f08d2137c2144a358c722354a6c918f182a468451f91b491ab28d446a918e946b46d451a90d308c246ba51ac44d058e277422695bf0ace46d402182c7174646bc226857b1d7211548d080a712523b649d8847b12ba494440548d5946a46ba1ffd18f050646cc2c5863908220ffcbb7479f982a46820d6c05100622e4c127931529a206bc11687f50efe58540d643ff91aa215caa340c7977621e2040d14d009e16a4018858b04a23dfc3fa880110b6097c1ff8a5121a60f348c78469182a46848da83c70bd2020425c91af23521154b3d84f30f3e291a040d0d3079a463c02285a9009e00c412887f51002097c3fe87b50b163dfc75d8081018e04140b088a12b3e026c8ab4a51a29a0ffc01882510fea216c2c591b5103e4d7c8c7481f982a4684218c4590bd202544f1946b0862146c8d743ff8b52013c01882510fea200412f87fd0f6a1e6c03991970f7a1054a6881af07fe4e7440f94e69487116c8d74a3588b646d2512d22f25a6555c8c5451995b22a64562891315a5037e05e8519144a037a504c213278127960f880bc93931f6c99897e51a4126f64ac80c88fc31f845e749b7814e4cba4d7d72526ae17822dfc7910b7d265671f9488929301547a5493dac86400247ed41b24b24954395925691bb1604134947890b3015458147bda08625548cb47b780aa15ec02094592b3d1ec6157828489af135c29f41438eda050a368c22504522c0235ac3ab074e302a358cc611405199e12a96c28c87007c0078291141907e60598e3f066101be03781f904e646da037c06f0f624842037d1f322aa01bc8ff81f9236e041413a90530c8612fc90a46438daa162c9ce89c924121094906406f80de482432184130da1190e368806f2412014409290e50b2e041433393c880df1ac40fc91b70b8201bc725812521ca165c16381053012121c35a8d711ade1e140949053013a4f2402582c10c86329a3d8c1f904ee46da35ac1250cce4392358c6d103f246dc20b82772421199e22e920e83f304a412a810520a600c433391f30d62485435a91ff0f621edc42c812521ca07e490747b1809e0b1c08280810826105c90492110e4316d4375c5992c651ad637587fd0f6a1ad2333d0530062013c08287bd0cce02043d887f70e421bac8ff47218062013c08280810f621fdcb2d46eb8b3a4cdc87294352425199e16387212422166437585e10b6a482420986668f7b3bd40d54721882e199a368c12920a51b2e0ee81528d6347cc08286b10ffa1ed48db86b59e2a4552358c59527b9199e25f91fe8be700bc78045ef9cee5904744959728ba583a2e9c06501150f7636587fd10ae174c91986d10ba648cc92685910d961ff43e087b507ba0414094812520d243bc2f984a1247617bcb5b8ee123d90f762e99233007e49342c886cb0ff2236c3fe87c10fea216c1ee90ef013a3d6c91f866720d21ac491d84110506492a358c6cb0fea216c1ee90ef0ba648cc01f87fd0f821fe446d924d0b223d6c91f84a11dc211dc8f684990c724e02333c4170826492c91d864f1f510f762e99233007e493436587fd10ae199c006804120d20f74b63923e87bb174c919803f249a164436587fd10ae0f7420b841324962e9c91d46678ba648cc92685910d961fe446d87f510b6567c8f6982b247e1144c3195e30c72183e23684988ba749342c886cb0ff2236c2e9923b182a48fc2f486b10c72199c30746b18ba648ec60a923f0d961fd43de90ef024a11a4022959f23da493442d849908da578c333c455248d174e8b185d3237e1b2c3fa88012efe1ef4877933b24961ff43da866720d253444aa81af14121dfc35888fd2851199e2e991bf0d961fd4400977f078a1ef4877933b249616a42348125249a16443fc88db10b63cb4794924711ba48fc2f4845526924e143f987210ef218e431d86b511921264333846d2cf52376234982c8f7b49342c886cb0ff2236c3fe87c10fea216c40085d3237e00dc25088dd1eb648fc60a923b0c420a7c8b1924703b6569c3de48dda49a12842c886cb0ff2236c3fa885b08c648fc92380952692278c28d98188f7b3e9c8f646d1889a283a365c6cb21de50d492646cb8d96492c99d965b24651b2e2c5950322c517ce0288413302d17be877923f29d2290a2e9c5d304ee492a2e9c949055e47b414f8f2d1e52162c13a906904e6489436590ef11ba4e1c3fa87f71012)) (q (ReplayFast.packedGroup 6 0xac008800f075e0ec4182873d0912164412787f50ffa1fe442d87c111b60a5c2fa85eb270215c417785ad0ede1d8465f8e388edf015caef84448ec304cc2c8824f0ff2236c9c087f502aa015c03b876106e2334a3b0c107078a016c0d780591be115c602b8045001e003408385710ca615dc20581d7088e334a14bc057075e0ecc14b45f58b22093c3fc88db0ffa1f043fa885b02aa015c7208efd1c023d6c77a81af182a3bca1dac8a52021017602b83e30e7a589402b8045042a12941da834d008600ac0078335075e0ec41d98f4b052a0e841a7848b05fe4734ae0857709b602f42238a691452252c609850100ba17d414e43b58e7a0ec427483b48e7b0cd43ea81cb0ede0c143b483af0ec20e6c39e8bc68edf015c1a7834d07c61f540e58057008600ac007821b075e1dbc1d9934f0972577c60a8295145201742fa80df1d4917d60aa810703b63fb47fd8fd51f7e3be42c58659026a17d45c24a2980ae010c022802b02aa041c6f88e711cce38e472a8e411cb2161c54f85f50cb22e123eac057008a083410a87b383d602f2182c3e300ad0556140815505cf12fc02b4155842a2a44ad997f300aa0b1c02b859b0ed20ebc3b9876107621dbc0aa849107d2139c0088f8d05de0bf439d8b171f6e28a47984155842a2a44ad997f300aa015c2cd83af0ec20ec467987b302aa0fa4008801314da0c141d0830105cd055602b95b3042a2a44bf981550ed20ebc3b084630e760e841808c93191a3d640fb8f688f67176cad98055058e015c2cd821b0ede330a0aaca911c722a441418df12b660414083802f153e0a047238f1503161ecc3ea815481071654041405d80ae017470c4b2b9d4a07dc74c439f88c6015a182ca91041a08540f585c50ed20ebc3b0873b05fa0e7cb2483050c9e2fca54fc133026a390cae08e588d8f062c3634a91a676015a4c8c99116562d3a521ca43153e2a42669cf991f5e11647294cc38bc216d49a74305820e3cc41828f0a997f3d6c74c4bd5810a021c01445ad9c86128479240578b5a015c05a8bd4993b1ffcafc4c9782520a12649c3af060259225eacbd529b132361d78f9d2c923d82644c597007e31ce1278c618ffa215c48d4bf387620ecc6448cbb1836330a5e9ce110182023c1554bcfa32a076c8914bbf96f2460c86881df23592e9e0ed90b4972f552c0a84b9388c2446a5c2c3c7013e53ea5bec47727711a0622c93848aab161c31e86d30d0215525bdc3bf07212de65bc81dd03b244ea5bcd10d03b64ac25bbd2af261e1cb49864b7396e607740ed910a96e7539495748c5918a4a925b8c1d916e11f6609a87d896e344ec396913c96db08a4b184b6b83e2406405e499d882a01444ce4b698e5e46b25b3d3752f224fea0ebc3c503ad2d9687b88b70316366a5b1c2311b011fa63f496e496b3186c1564b4796e2376259bc9610e812c6e1fb846100ee30549704af58b225734448421f8b22087a1fbc3f7219d109e001825287ef12fc8a088eb07ee12e489943f78ff6238432c89232271020e01d88eb2b2a020c3fe40778b2201dc22c845108aa17a41e3844d259644e402284b9097e5b148d59301261e00ec4758ad90cb21fd421387f3110e1e64256804909860fdc21492e0800f5654003890a80ef01dc895846125e901de03b92c508b64bd2575c64b093d01de8ce8aeb25ea072c03b84bf25f901de395807709724bba575c1252c012b669ae8acf91221ffc475497580aa0b1ca98494d929a25d20fbc59103ed0de60808378896b15c425a491585322452565c78f126d174e02185d286bb0a0c1ae44fb959e150427d43c3878e0f0a560c2370a822bcc02a9544953313ac743435f801e3972187c35f061d29be2cc8a6e952f4d540f844b58ad212d2545d79521e525d635f897483ff07fca9740ed811208e40764a719512349c3d493812722540a528c4db15ed290e112822704522a5a51ac7b105912356ad790f121f607648b748c3847226d2265c1311f8a132a452cb3727a5207e11a94a301d51fb63f687870efa36923f6cd3d0ef235023f1c3532ee11ef6a4c879faaf6612a218cc3117c6123462b40818102463c8da8a430861141609289b68277013c019858f098a105c2d4884f02764f2446187ed100218f41168af51cf910c604094d9231d02060318463234246bc8da80812676434c52481f680c710c402a8063092910c621880810b360fa40078063050245d424f84970a0a15bc2d885b501ee11242ed96fb1365141604082832b7610c43de859b235e018c1409175229a1e7c82190d30a0a0fa400693170bc21374ac391b51492465c23097a50b5e1f8c61847bd84ee02023cfc0810506410c0278277229914160318105093d10c68da80810b360fa40068431232e16d426d840c88631644040859b07d20044007800d2b76434c0318eb909b615342a784e7235e245c2f082cd0b6e50d40fb914d0fea468440084490a0a111cbbf847b06062a2a040c081208610c486984690242587c04090430862434c234806302421256274849e8863020482191b30b16010c8da94350fea200442d8431103e46848cb84632b7e15942b385690252018c24c8479093e3ae426d84e70a9a13a42a7808b04ea1cd48a684951d2e5dfa218d1b5286a1fd442d91b30b1610c20fbc459012a50d40fb85e908b2278c28d946a87ff) (q (ReplayFast.packedGroup 6 0x2c3a1c0d59d27a90d667a38b18861f08b4a5742e78466186407387650e0107be1c0830b03de0a9605e8c2d0ac10516517814505750a8e3b18b8885435e0c2e6887e851f089c1148b3300aa2b12145ca551999096602b823914f1085600882e11991042e23b810a841b125c575848080030d642c887310bd60e3c41d883d10121fec147800104a502e61069177042a460499d90c5230650d48bf820d22ee1fe446d87fd115e460c05c846103ee45ec23182590c72127c2a0828b01021cacaf385251f0e4542145c20d097e45da12cc7f911b6460c106917712a212fc0404215841a45dc05c9183042a40cc8bf828b218a50d40fb87f522f61e6c2318c1504b245e431c82978c1e3a22145d17f042a40cc01891830b2208348bb846904a21fd43fc879b11b64d54ab4856701021cac9a4917b182a3b647c1917884b30854819820d22ee30540d79178843701144db4215842a08348bb918308d2118c862917b03ee45fa10ac20d22ee56fc2ce8081230645fc3a1872b042a43142308c5c842b460c10691772b7e1674040821522f2169c021917f097245f4079917b017226da10ac20d22ee56fc05c85d30aca137c769420d842a0f4c10640b98172460c09290c508c245fa10ad18308b645fa05cc125218a02e48bb8c89230502e609290c5025240cc0168055020a460c10a80b9160a30c4117945b286a210416087fd277e2f8c3e0861b17a502e609290c5025240cc01681052306118c8bd917f0bd23cac3dc87c310b6237c05c891f22fa12f40404215858e316461d849128aa31f2106d4d922ed06ae02b81aa8363022435f89ce834f121c2e54155810a0682083c085010e287a02ec92b0ff6238436a872b0aad015e02e805704360ebc3b9820d042a041c02a81a1008612fc26f8155060206c40428a3908d210a4523415580ae12fc0d3805d02aa0ebc0d8839d2c923dac798960d1ecd06c602b84bf2c49041e0d8805700ba05540838255050a047cacc846926f106c602b84b9097e069c0aa820d042a0ec40f581b115da0a5c1458571006e3fb47fd82591fa90a5e0aa8e671c723964738892b0cb255fc253428b82aa076c2b880371d56020474f825984a61b5452041b180ba391c7428f451e8215c4a9241a780ba0554ac7805680bb0b9c02e81a7036209fc71941b1875e0ecc80681b10bd617a478295c31f9d06c60aa90072bf21fd401883af076606c4738828b1f9e0964ae18f04851707dc7fd4259820e15c40aa90070062013ca6482a3054257e43fa88011cfa1e6c02b83a51f9e30547d983c512aa4e74744809b02c208b46f541b1820e013c02b812508d20204acf8f0508ce12e47e78fe7078e027caf641a78ae205540d3827f1c4e00c4800893d049e1fe446d857102aa3fb4395891f0c26399c2338076834f09fc1d783b3052e069c6f88df911d61fe446d8e2d03623804ae18e1503ee38820d8d5e71c41069e14b8057061e10540d881a71d263acc60a8b2b1c71069e0188107009e16a42b8833500ae57e43fa87fd0ff61fdc40087b50f8223843ce8e7d1e2e17c42e7825900fe060c0c382a5034e12e47f041a78c360e9414580c121ea2f4c0d380e9102a2064102957d2e090a961528056860b2b341a78abe854b12e472c428b8c12155a12cc6392af106c614b830f082a041c0278571066a0ec41d985cd0da606c412c95f912161fd43fc880110b6236c73e8f1701ca55e415283050516122426d8a68860b2a7caca42a5866a041c027857112160394abc803109d20e7c145879f069a3352145c031060a041c027857102120a942368537092e435c873828a873f0394119894510921f2c441810f292a0a9602b8769041a0854182842f27de0a2c25c95df03d64e4c2978fd4851711341cf89511f7d09660d886d3052e0c3c2e684150062041c0278571066a0ec412c828b2f9625245978b5b121625144228897291a136c5a9428b8b9a252459d425980ae38e47498305182a2caa0d8c6d3061e173401881070ae20cd403e82530fea200473e816103620964144cc3b058e2aaa12ccd29031d06c6083803104a61fd44008f171cfa20743ff86d3009e16a40c382a50cb604ccaab81b10b5a0efc420883304b20a84151828884b3094c3fa881d2aae04cc3fd88e1027252e43d041b18fe61e6412c861f05161c0c0d880e91bb621b2152c187020e00c412987f5100239f40b08f170ff6238436786d3009e16a41d294291056209c414881710820efc2d685f50bfe0f2c3aa82a521ae1ebc3cc81a70f4117fe1d287f30c3e0aac10188c90df61a1a2fac107075e0a8c1e587f30516307a2d6ca3d058e24e21e5c3a50cae19644648de72b823772187c031020e013c2b885ad04a50a2602b810705120a2c1878b850796378c60a8de48b5b4c543fb81050f3a1fac31c8f4a852f15c408385a908ce16b47f98e211f7e57e41e385e90fea0a5c3f986591fa916b6233963b0b5a38b4b1c8e148b5b119c14b85ad1fc23acc7e486592bf257a46ff446780ae1da410a80a70bfe119c2b391ce8b5b1cac14b96391f7617cc74c42978972015a02ec29700ba015c021804500560c122b8c1550b1657ba182c63902aa015c0838e6b200238b4759900d0b16013c47587f50fee1e743f584151f5e30547e483c7012a1e6409981351e4a57047f0429780ba18e402b8043008a) (ReplayFast.packedGroup 6 0x29760928a3780c6164c1008e6d1cc61b0622d8a3730451926711845b1c5d178605380a5153d143e1ff88712d8d0cee0ed831794ba23aa100c20100c62bb401c858d18e5080655f84b9166e2bb403182011f7a609c44588ab159a3f02100cabf15da018c29985350a62118c60a833b062e08042878d9308c23f5c56c8ea68a1f125c2878b5309be13747cf8b2f1daa09145698fdd0b3616dc360870f0bc219242854ad38a6e14d42d395970802386c02487df82525a9a100c4db1596118c57680630a6e14cc0fd8201040614d43ef8d8d1b5a35dc23086091b563f5c16384e915b22b740c68b4a8fbf118c60a80b50a6a143c244848b169e1f7c5698ae10c122b7a3efc53516ae365c39587de96af02ec5e2860917852d3e231932709490c5e299853518d6118c60a84db062d1f7e5a98fd6862f32e429985311b32346c23084dd1b8a137c5ab8fa5062e0cee5dd8864862f0cec0fd82010e9614d4597912d062e565c3ef4abf95da018c55f8b4e96a7609c5dd8890969f3e04c118bbb11612cde0318aed08b214dc2178875115a608c29b842f10f21ffc4758ea6965f14dc29a96c896571e6c60a95971f3d2bb65768f8f1d6a00d47fa81db1d6a018c25c8fe31653597cc134b19899e11dc2048ae9019e153c0294aed9fea018c2998531306a117442a88ad0a4e076c75a4acd88c2608a55fc4611f012a7e77798331ee92a660948df2894f609c32c888711e6129a548c4cf02152a0e208938887f34e2c1fc4a7988220fe2031c063201d218e3cd884f2a8d018e0318f95029a3ff21fdc5370a6a014420983fa87ff1144c10406380c600c42c883ff1ce6531c99d90090a6e1e6c42d8e891f6a30547e8982108aa3ff21ffc081286a1fd4443981d09723fa2031ce35025238d41ff80631ce6218c7ca84631ffa07dc7e8486380c639cc6308063286a39ca1ffce3507fe0a0c80443ff9c6a018c73983ff1f2a117ca1a87f50ffa216c42b981f25163f442088fb51a1616e605585b887ff018c73980370b22521c80483ff1fa230547da886304ea3ba2431c5a70a6e14d402d824f10c610021ffc0631ce614dc063c0c7085d018e53c8f9508d24cec8048063007629ec7e88ffd08aa0ffcc104a7f808226da53cca791fa229ee0208121136d29e629b85330bd211442158ded10f1063603e830f2952063252bc5351a6e14c426d8d3a94ab0b1c61d4a478bfa172a037c093012a01ba51ed67f180528a602a82c7164236048424a1f8ce24e8a50bc2332f752846670860919c5281602a857b010e021412c4a0380aa15ec23f806504b127ae0298408931b014cb33494f8c3252022f6ce8900a217b239ec54f0e79245e5e792e28fa71644a33824e8b87537c2e18b368d8f15ec16489650a8514f615b82c887c3235405e426f8f1e1d02136c4bf09d20f84248857b0f1e09b424784830e861cec53682c904ca27e41378a1686df09446ad426f802e54541374157a38a43548a291c302ae471a136c48f0f1e0f84248857b04da176c536426d84da19d41f0878f0ac25c94386836f0412086440a828105f90dbe1f085e10b6e1e3cb928f8d059a12442bd80b106de2ef448b80452aa114b631982c886df0f84136844d05060a043a1878f0ac202c438d854f129e26cc4f580bc84db19d41f0878f0e765054384897b0cea0f84241846908c61d0c3c7873b282a3c64248857b14da09b41048937043205f429e85b50b6e0a0c2d0870901621504226871b06860f8c19681f92dee4c5c14f852d017a0dbc36391312a5a449a363c591049a51ac3fd855f0bd2238434392f286df4c5c1b7946b1e0217a404081db25f10dbe98b898d06de01442c88f011efe437a296d3170a5a44d478091428a5b280c98190b124f2469c0ed86c70a5a22ac3e94a039e02020497f815726210dbe80f9023204203cc814426d8e120f84248857b12f605f49eb85c307c609b41b780b293e741045d390268ceb1e3c39d870d0e8602c41cd46338c6619d24f5c4b9262e27ac8808f0121f127ae4f5927f03b645ca4f5d46b0bd63c224ecc2c9068656424e7c0bd0452089c555498da23a3c04892401d869e00724a7c94f2a2925fe6678ccb19ae32ecbea8cd080af015cb7444d780ae135a358c0570d61254602b8b9a8a77015c29d45b980ae16e24a7c0571405252e02b8e0e9293015c594493d80ae309249cc0571319245e02b8b8c917f015c4f948a380ae25fa0a1c057028521fe02b929881eb015c07a486d80ae281241dc0572a2120de02b8cf69057015c6d0482780ae559a40ac05729d91fae02b943e8fab015c6dc477580ae4f6a3b9c05714f51dbe02b932a8edb015c96b476980ae33c209fc057027d1d9602b92508bef015c2fb412780ae049a3b0c05714ad1cf602b8a828e6b015c79c470380ae37f237dc05718451bc602b8a988d67015c70e467180ae29fa334c0571749187e02b8d648c2b015c378406780ae019a2ffc057106d17d602b8a10822b015c08a453d80ae14f2029c05700a50fc602b83f08b9f015c4f545cb80ae18520cec057033916b602b89d88ae3015c4a7456180ae245a29fc057117d14be02b8670897b015c334446780ae228a1e5c0571de105ce02b8172877f015c3ba43b380ae1db21d8c0570e690ebe02b86b2874b015c29f422180ae08821cfcc432fbe2f821c7cb110b9a)))) (q (q (ReplayFast.packedGroup 6 0x1cdc1d24527a09a13ec61c8c3b187a0a84617450f82ca30e2253c23903d64f2c1098a052819128e3c5869288a71c3433c425982e20962215c47f04411046b6983a2881f0b0c2df440192ce2b8a1ffc05516190fee013901084fb1d941d04203869e0d2c51d41fba5f24bb4aff919a833f079429d4063989e2aec03e8b128067134408540038066000c03180398b3216d437488fa8007000c7d2800300c609f400180331f6200e499d8f6f08b6283c4278887303a3a5207ec18b081d00ce0fd803301fa3e24747819f1ef6607464e88908067018c1018fef1d5a00cc25d8fdc806707ec019981d111a2154b17900284070f340fdc1fb07f6162410183ff0ffa215c3248a0e87ff540c6fd420387f607ec00182031d2a0fec00181fb0406018c49587f5110e607413ec4bb1f3d080e01c812100ae15ec020806300ca09ec13e8029030204b425d83ff007204842bd804104063a821ffc5892b290fee0fd800300723eac7148065024201042cb808b0af6015c7568181005204b4aca41fb8006018c1fd84bf1ede07ec43c8e8f0ffe24ac7c443fb80c612fc70643f980ae09f21edc05701b109f6090857b04f6010413e41fb807204842bd827b008217840fd827d92ba5de42748a03092d09ee03297708407000c01c85370a6614d42268465141e213c42d888709560024096842d005201947cd400380c612ec10180fd000600e429985311ef610442098fdd1c3609f40908fe31daa2cbc430885f115a21cc1ff8fbd08ca1f9c0e58fd708b6149a101c00301fa067c7bd82031f7a3f8c22883ff10e24a2a101c003033e00e4053846504064de470d4203800603f40cf8f7b10c60fea0fdc039089a11947c798211ee9067e25d806280af02840518950800703f40018e8f000604d4c0e888910ba2cbc765805704fa09ec7068f8f1e6e04ee0c585912b29015e5978ecb0a6e3e2474482751c19000e001884f0f36221cc0e813a800714cc29a8057303a12ac0018eb52c5e3a9a02bc88910ba015c09dca79165e04ec10182751db904ee1fd8dfa80af22443ff85972a0500e60cf842b0a6614c41fc845d0072015c0ed8527115222b44438855303a246c0fd8fb116323f8a02bc05703f610ac031867b1d2a11dc7e184531cf23ad46fd813b1d5a136cc124039833e10ac22e803908023ab475a891b07b6213a200c19f0856117429b85330a6a14c40ed8527115222c4456879b0f862154a6a855308020014a66445380ae07ec23b84db15e10fe6753842b033e018c25d8fd7303a223442a891b1fe90f6e3cd83fb165e37ec101c27d1cf100e62158589033e00e420883f907b507ee0cf845303f6607c42d884f141e10aa0fdc4530856067c29985311f823a6c0ed8527115a215450740578a6614c463a8203033e015c16381fb040614dc298848518c5080e10185310946315a101c2030a6e14c42438c62840710ac1e98203093a10d4235420380ae067c0fdc531037b527462b405780ae10ac1e9846b0a66143c02b8531086a12146e18d7f089a129c031867b0eaa1d4c3a584dd2552371202bc50f0a6607ec101874b0a6207c49e58385094636640de8cc500ae2d1456b8a57077a21243e5830f1add143e29985310a6e36bc57480630cf61d4c0fd81f1198a0e145a68d4509ba36d419e87a688a710ac0cf845308ba3f02253c5330a6a14c45748d93086a36da251c42b033e117c22e8ff4885703f47c78f81033e14cc2988461085622b429381db1d1d10ae0cf87fb2869096e0de84a48403120c620419f9c76018c0cf884f110e607425d8e5a833f03f4727803d1cc658bc73640fd897e018e100806301fa067c25c8e5a833f0804031825b1c75018e07e933b00c614d425c819f0856096c7ee8fe31fae128cafc8fbd16561fd212dc25b00c510ae0cf80fd09724cec03185330a6a3ad47568ea11d4e196425192411d36305474a419f81fa12e403185330a62067c6fd8eb51d423a9c09098270e56128c44584a71d35067e215819e894f22ac49481cb0a5110ae09080fd097211a403184a71fc610ac7eb44a7807614cc59487d903960604ae9442b824203f425c804500c6128c12d89b71f79096e2998ad8833f03f4031853315b260ba07ec4a7033e00cc031853f04b6281c42d88870b26609c4fb8a3700c614dc299850f0d823f8c54884cf1f96113cc19842b01fa3c0c2f198308a1f3fd47eb850f15223f0212dc25b00c5164e0318fa50d823ec229fc063157e3a9a253ca5d0402018c29985311c9e3e3c7c0872b09463dd425388a90a7d129e1008e4f00c63e3c7c084a31eea1cac52e85330a62129c29fc529039611ba253c8af11ee018c44398271ef61e6c1008e4f1f1e3e042518f7508ca067c2538a911edd129e29b853500a210042ae8922833f29741008063033e393c7c78f811c1a128c53f8f7489471154c0d419f9532067c7118ea71fea297401e850f14fe3f020cfca9900c62b3401e86c11c5e018c01e86c114ba067c801827d1dc6164c2518fb1165e21943ff95028947128c260419f8082018c01e86c10af62a0c7d88065011606040cb819f033614fc7a68029094e04b47f189d716322a7a566c063007e2afe3608eb4953f113c7e54a99807e28da52eca5d024a080454c4a5d8402297454f46c18b261b0252ec03314b92a7e0928e4e940f104c1fd938b140d) (q (ReplayFast.packedGroup 6 0xb1c2bd82c304ea035434a869d0d321b8426e84eb048e09a47289649073a0aec5fb424787f60c8c65e40d5858e2b54207800d002e006406a94730fa9085610a802884071eec61c806d8f06285a034c069058e277403484e709ba1f6c1638aeb07f21e449d1962300da080c9d186ed066a0bfc79f406d80d20b1c06d82c306960d4c0f381e5048e10ac2e7406989d613741a385610dca1bb43798469090a1194247944300d201b400c82c70a360cd4c04844d0f220fac05a84672eba101c26085630faa554c385945f0a0627ac12182c30eca59249a1920b133e296c3aa8723198d0d1e2b086ed08d21214232944300d201b400c8791068e1374233975d0faa1c2ca2f827d20d515862429809058e4e8c13d852789ca2bc228dc0650fc513662fb849b88ca2df2225c76b1cae033424b443d870a07c202fc05f0901100e1808bf887b71644475872b1cfd0f5e1d2870f0ed10e5e7fb92f886bb1fec2af87a2865f00c4bd0432785fa0e4c2d64325897e4c42170c03b05c10c764e387b91d8d05a65318169278d0bb68689143262e0b8489a42eba33e0b8647587fd0fae1fd44438f0126ba146c9b1411dab320104bb89691023a0ec215bc04107b509769a39460837f0294a8d41758bf24fec3a24113a312463423090c681673bac27740ab815606fc33782f52d361ce439b824902520ae4092812b023659a412e822110fe0c9c25d852902fa015416389330bea02ccaf584ee81670d5c082848b0922044c25f891d016600ac53a8bf68207252424c40ab837e19bc17a969b0e72040c05580112cd209740ba82e105d614a4192825909d2127404393a284b34cc40d341758cde040c055801104ba0adc25f846b02ea06fc17a969b0486096423d84790ebe069a12cc2f50cde040c055802b001e0adc25f846b089a06fcb4d82490e360bb413f84bb2696096422585e3209a53643e9926485db040c05582b7097e011a121c54f048507ce338804682070bb417a81752a8207cc0df866f2d361ce439b831d10a214a43648327064a040c99882c9091213ba081c4992746340cacc822107620b0c081431d8c960b2431a849885db05d417a839b2a8206fc337969b0e720c6c41d864b2b02126caaf854f044107ce0ba82f52a820e6c34f81f285d71dac325853d28f50b8641d819d0c96557a0f9c1bf0cde0bd4b4d87390e6e0924274849715d6127c2948e0310761804192847b143d078e1ae8560837f19bc17a82eb2b52564c0f181bf056d078e25f86950cde0bd417580112b52007c1cb81f32d3619ec53382e10156273c0f189fd1862303c6df8c5a85c30bac15cc12b023604fa0f1c2490cde1a7c4b7852905ea56a41b382eb097e0adcb4d87390e6e0e140ba81e31df619a42a782430de219c42dd83d683c71a5423d891d0c024e841df8f5709d21224a90835506d902ae34f87390e6e19bc12482ed015621444b287528157092433787370e720adc25f846b05da078c17a969b09760ae49a582e10c4a24cc66c849d003e02ac4a8854f2cd221fc14242e185ea05d41cd82b7097e11ac39c82ed04921cdc701843d0a521b2418e866f05ea5a6c25d934b03c659ac15c82e1141a00a4164848f274613bc0cd83b085db12fc15b846b0cde0bd4b4d87390e6e0e14124871b2b520bac36f8367003e336429483f105da10dc23d848509b24e82176c46b003e336400c861f0896178c2b78bcd0de2136c1aa9521162e127498b8f3d0c720d1472442b7856e19bc17a8175177a0bac174836705921ce439b896304924e844b5846f0c010ba615b873904920ba429486630c4e4e82174c175056e2ef4124866f05ea0bac06d836708ca100a15cc7390e6e09242dd83250bee4e8215bc66f05ea05d45de82ec84b31ce439b8851130a464a0f1c96f086e380a0bac66f03c60e641cb82ed02ea0964232962284b3078c1cb866f0732589c176801f02ea336417485290d92004400c824911861a5405884ee82eb078c3378399072e0bb41748019003e1ce439b8175063a22fc49e8259056e1a7c36342b78cde0924837425985720964aaf41758cde078c1cc839705d20bb40ba8019003e0cbcb1187650a4e14a419882b72abe1214081452783c60e5c337839905da007c1748175065e1d941b2824908071a7c71f436585620a52197c1e3072e19bc1cc82ed0022006412488c305d205d434a80b10d3e0cbc36484ee865f19bc12485290662189429e41e38d3e078a12cc6290205078e12c878d03c60cbcbe695a8865f09643c681e315fa5bd433794df075e1a54058897b0eda08e4aa4425983e21eb41648465065e0ac406980cd0cde092412c829313ce160434a80b1093a1d1420184ee84b35bd4a6f87ad08ca0cbc16482b101a602d434a80b10cde0924be682ed05d21db400c82592c52088c19a867b0a4e0d9461c890719f240421b2cae716ba35846e68d8700fa0d92293d4510a4d0cbe16486e70cde092457e8633065d1eb6058849e8f4f039440f4755a8a22b0c9e88c8e8ea71894164474b853e006c4b246dd85665cda360d4092dea2bf4502469383c62e3a001c003114119e600186dc8c93000c9d345e18006538a2dfc0032689164e0018eda8b13000c86b45538006547a29fc003119114ee00187ae840b000c102453780061eb229ac00311e114ce00188ca8a63000c46345298e72) (ReplayFast.packedGroup 6 0x49640ee815124ea305493789e526764a143a188fd082a338a0a8d281250e23f4a9640dd81e600bc94080dd250a4cec88081db02a249d422b8ec70f72216c44384b924f60a5e09a8e3c82a312e493d8135052e4a0499d910103b600bc94396450b223d3c3fe96b50fae01f40a8429788c64cec9438f4f1881037694080f30b1611e4937841501ba11d4afc895f273a49d43fa8639020a118c3cd829681bb03cc940858b08f249bc20a804508d24a1c25c927b026a12d405380dd03961e8225ad27b250249d422a84f31ada1424a5b8125167d11e660a927508ea11a499b85652d3a067c7024475a202076c22ec45713c50b3e40d853481e745bc07990c3059e459c20ec45d29b10b3e07990c322de45cc0fb916b182a45a420e8463059d107631c864f22e211d40d79030859f45cc07990c322de07dc8b58c1522d250d43fa879b059e45c423a9031273a3a24082860e859f45cc07990c322de07dc8b58c1522d20f14a1a87f51002164413b8835228a004431085af2efe0a7c167914f2b864dd425c955c859f0c0c40485eb2b461fcc1ab82cf0ca60bbc8ac40f3883a4cec23491712ad2020425c80f282cf029c2348045273103ce33d917308d203cc23c903081e745b404080f322d257f460a916b0bd245b432c83c90b0a216c3f985a9228a6024236967b22dd03ce20a85a700a257f43cd816711a2453c236853922d603cc8b74479823e0ada23ad17308ea118c8b581f722dd11d68b895bf0b3a020401b858504a21fec47084b922de45b42308a4b0e56196433f842b8b9a3102213c64f0dd510768b39173029a45ba207ca611dcd100e6338b07067a30ca1fcc233045a2c021c5d69d033d0e0602389b486ff2b54775401b86fe1a543c58335016260444ea94150b8a0e04163838b0036203439f8b210c3628a21c5c37f0d2a0cd425143818af6128a1bfc79320990d1e0b1822d00fa11d21a0c287054d0c8e5b7945485c70bc451d42798b2a1964c1b84f311e623e444387ff084e12ba12bc4630901064e523898e80df041403780c08283095c61c407f80fe0b1c1408141092209e449985c503260b8c1808c0285c7185c6c083011801064e03f8141092209e430b85c5058e0e140c982151b02306c61c421598fa515461d4193870a0b1c03f8141092209e416087710c2e17140c98d81193e323c6fb972706462e020c9ccb528aa328203fc281058e24cc245848700fe01545f886170b8a0b1c0c9972719d6360467641938c2e17140c981d5870a100a03fc2c70c5a121c13b847d024a04a42458479050224cc02a8105042a203457981cb03aa5d7c41a84b9131e51f403f823110f901fe98b810512ea01fc5aa90bd20820b84858407faf46242c03f87d11491075640388b71b362d940ea427984ee015413c8af305020b1c4998125023604ac78c83470ed60d049e582e304410d1e16383231f190d069e583308647121c13b8281058e24cc092811b0582177448893cb2fe6293c171c64d142909e602a8281058e24cc18081f4842b09e422682150112125c3168281058e24cc13b838b06460c0466b86170ed6171402a945528a228a4b2496c3065a0b8c4c784ee86470b1c63e4279889a085424b8635058e24cc09286170b8a360461c8279071607c47c54215892e18d430b85c5070a08546c08c3904f3171412bcc1b17d108561c2849708f218b41638933024a2954a2a8a811e3224746e795432ebe52d44c784b51b85064e02a82c717e2064c69d95430c7e367a0c9cd8128aa34f20a0c2c1058e1dc4273849681a7034c066821481ab55bc1eb401989d6035400c8bf7069e284a00cc06900320b1c050864f056e349c16380690032028415b864f15120b0c3c881930c96095c20e87a90bd6035415d97ab01b6072c31c80b52a0600ec3fa834510121cc40a08489307a4fa4853972f07124fc20a0c72902822c0461c94a515550506a8187f510120e2460e80090f41035616380690032028415b864f028203546934141858e15ec3c880690c9e0064050864b04f202d41618385028215141918c2e84f31fac4ea859f04e627e20a0c0b500d2006432782c3058e036c3c882b70142064c3258257083a0e1413c81e72c461b3431c848909c24fa44a5817f06060d2c0a040d5870a0b0c3c8864f03260b1c00c82b70c9601a40508257083a18e405a8a890f5200ec2f5834509ce0c8c5ef8c3901aa2aaa191d4550efa2fa4a428ab484f35eac163863914e234ac5688ca728aa52146b7877d016235d20a0d7ab02824e54a8187fb0fee20c43ce83410baa062c03b90b884af214430a82710509064e00c82c713b9028602289b701b2139c050820c81ab1dec3d340198032035412b40198dda006206ac19304f203520c9c4eb04fe11a41618069090a123c32780190c960c8c1e7879100e61a5423282c70af602d4acc811d2a365bd448486e10d3a1a6426e892d105659240c98cbd210a420494b8b151a124fac2894323858610741f8425781aa4e8a00cc06908d2123c327864b0032095c13980d484af167c3c882c70af60f3c4fc93a3069e0cd42cf8791058e15ec3728e51073a592415d920a803311a4327848508ca167c161864b0f220b1c13f86f50d7e1aec02b8381037e2e2c54281950376006412b8a3b06fd091e99a8ac681ab193c325865100d211a42428465091e))) (q (ReplayFast.packedGroup 6 0x4dc60a8139012a115c27981cf0102049c09a81db296e271c6b68b430f7201f405f41cf89e6115c04a86590952222c439842d08da125a09cc2eb25fd04de82090bd026a19643e78a0a815f134c26185d5022a002c25f95bf00860194312856d0c2e02bc093d1430d420202057c2e10cb246c48688037026e1fd444384ad095204b4279802905d602bc0934137806e094208ac4b9001612fc89d9311260619648d68135022a130c56784ac822b04d41e480370fb6183c8f290b5009e23ac3fa888700b21e649ae921b012a13c49ba92f68017002c07dc1290c490266b4685ff022a102c06c80db01f61d92005c13726aa1594022800b2d1a0126b4e819f022a036a005c4bf0972175409b93550c0a11b460a858307d61d0c04c831d00920bfc0058345010242dc97c930f07ba04d4afc85e90cca0e5c3fa4099897e1d0c25c85d5026e4d54302846d182a160c1808099039e04e4115872b19de115403b805d2331073e3a1930123464c1485692a724ee1cb40c5960d09d62c9204cc743182a4d542c183eb01320d1404090b7261e4a0409a95d681330c04005cc1526aa160c00586590e561a1c67788f908aa01dc3ff95f9207241fc01d8f22809312fc25c85d5026e4d54302846d182a160c18e809900160b8405c983704f223e481c87ff27bd002e60a93550b06020409a800b205a4a92005c03b026a01142f484f32cf621d444684ab098610a4024800b013e07ec71591fa81330f2419a82cb07d60d1404090b725f23fe498792b3026a00ec2f495950f42094c0c38183039e1fd440083970cba012c29d8829062a39f413991e68097012c04c97c0872f221c1e487f3095a16a426187db23cd0d161e48659068a02e4841929f255e3d7c09a95f90bd217cc3fa87fb0fe61c8c38e888711c2168c2d284ad0a7e225caca96df0be10d1649088f90ffe4f7c475903c863b0cd43a181392602468c9828fd3215a4bb4953803b2bf217a439684fd0ff60d1447086390c7a18ec34385570d56195c2e681250a6214fc0418a11093e210444b834309b65d8c4e64139827208ae04092f3255a07ee01d963682731cac09c90a3207600eca9641398e5600c409c952d25dd04e6afc87fb0ff220f446d80310e56094c3fd88e10d0e155c2af86ab0cae04e48be929d08aa0f6c2e68d7482731b4c018872b0c1a54b431d85cd1f724664298808303ba21040c38b7a826f04e41cb93170baa12e425f8c150c0a11b40fd822b026e020409a81db063a076c97e90ab0b1657e4b5a87fd08f201f4620413787d6163432c872b026e5e648ce90392bf21fec52588e108561d5a115c22b225e40a48a084c92cf508ae53b83eb026e0b842e441378e5619642f484f32cf621d442d88e1111a22b446c8757095e12a4292852b0c161abc09b822b29dd07ee1e4931707d607ec53b90232272433489e8e5f225257e42f981350cb217a43fa87ff0e461c74aca87f1110e060c2d185a5095a133444d853283f707ec85b92f9261e10bc264d36b2bf107eea1a865907d61fd43fe885b110e1f5c21781fb214a466c2f993ef134a4d8c4f8946f112a5b7a09cc4b9097e04e489891a3260a23ac60a86050fea4bb423684c882730fac25f84b90baa17d41cb81390c4e3054851919914be57e2313c4bf09720e5c1f585d50bea07dc09c460586e2125a09cd1372196408460a872b00ba57e489390f909fa1fec2f4910711c20f6c09c85570b9a43ac1788cdc872f12e41cb860508aa118460a91268c0b44c422c8c1525d90e5e25f83eb0baa2c6c2c58627072e136c3ed862d08b250d43ff863f0b5230541e4919b214a4be42f986590c0a1fc231fcc1523b918b61e493172046433489e90db182a57e409a8ad9009e5df4894462788aa11842e482e1182a44ba2e4cc1521910e5e25f83eb0baa2c6c2c593170c4e11641cb85c9182a42922e4c65913e21b3422c83c9097257e43fa88870c5a130c3ed8f010c0a1fcc27785a90b92060404191488c5b30540fd46278b164c5c866913d026a1964aca8af501bb560c0c080dc8c4b174c26f860e8c2f08ec4da460fab7e159476945f5963644cc8d2930106764c222eac59b0b6a20d447d800d09ba561a2ddd31305c246c22d7d0b1208242f417090b48ac756d4bc345118a3a14422b0cb2d14a651244c845399c7e0cb228dc2e12555144e05c872d16d1140e38885ca896b0dac1d04495900220749be951888f31f043eb81db08c22e5a23acbf51802213460343e781ca0444a1b956282af04a40ab8469056d055e25c80f302ae43ec87c82e1097e00ba0abc4b9025203cc0ab844d2b7e167401783e702a249e21f3c44d2b7e159c23083e724ed055e25f8156862f16444f1415788ea09d4141802f08f2118c079831701e600d405a81350cb24d6c0ab81db0fde16a4793927088f311d401780f3025256fc2b3831707cf196409a858d006a23ac6e9935b0fea1ff43fc818103b6216c44387c111b656644d28f5b09e20f9a18bc0b5149a0c5a23ac0f324f212fc017815185c249fa06ecf13095900be01788fd0e860c04603402f805e41e4079928100764a1c2c88043025209d48e495030fea1ff440087c101ba49d460a89b724de44047a7862103b60a7cad38fa723ed037694385910252540c3fc88db08aa11d49c28469023a18e424a402f81e600bc94080dd0602) (q (ReplayFast.packedGroup 6 0x127a11fc2c117bd08ae26e8c34841b31641638aae839f305cb388c0a838b1a54251419f8f061dfc61d40ed9f1a50ca063c1db13c9022613f8089097e12e405c812904ea031c27584e709ba5a9c030830101da242454a908112fe0b0c4cf40c7817212e425f80c709d20c0482680eda4b249541709252818f04a425c84bf018e174c2778cb906022c5c0ab40c7817212fc04482830302055c063849708d20c0460281c514fa1b5446292b2818f118c24b408b98e22c4455c8c4d068e319a044c08b0112000a045c0892b7e16743a1827f025207c418080bd154a301c5fc80bb0a464422044c08908d2118c14181c48113118c2428483033e017c2438043011611a4076846d018e010c04484bf097213ac3a18f11039d031e9589109018e4a7a0f4c5a91e4d073e3f083d50b9a2f2a0e2d2b522164a840fb92ae833f18d431481290591064e52088ea80bf019402f415b893a127c21c848082a326a412b413f859e0aaa09bc0bb0179049e56083c1173900562b380148247118c00741038b22499207dd3c3047a60f49e281e881ef2c5c1aa80d9a71e4f149ca407f8ade159c47d401380fe56c403f857b0026193c99d80d903e20e740dd850303d618d411e849c81b301fc009864f1f6e03642fc868a81b309dc2bd86f30566172c28181930bfa0a6c33b987109d6137412186b080ff003c009933b092203640cc40138dd21bcc327859b06020bf4124801306d60b7c2e5807f16a103769f383be80271bcc37482fd06021bbc371864f001e118c99d83e30972004c06e893d038a21b206ec2770de61ba417e82490dde360c2d682b92caa17e40d340138c9e09dc007807f0dba0964b2a4011a796501a007c64f0022139c00885db093e01fc24b859b07d2004c007800d01ba103407b86ef0dc60f5a06ec4dd0021036678f81f080230a042cd83e90022003c47d82cd1f1a5c942da80dd01b2127cc42844901f612c416d84bf05fa557417740fb80aa13ba06cc4b901b2122c140859b11f6046c09582c101ba16cc7c682cd2676171426d83e909d212fc180838505fa00ac006876112f60b5c10884a517921c6c56580bd1a3203ec079802f1e02293207dc0bd0da25a2c07f80fb19062c3c63787e918c903ee60d80fa81ff5b2c5f640fb987a30ccb6c836081bb12fc06e86750b364cec06c82c1023608fc54b8fb717b228f46018bf5295602f206eca8f093d0366ad8859b07d2003c24f849911f616d42d99725059a05d43a284490a9a4e92057c44909fe1c4c9a640a1ac0623aa04cd0fb21f20b84880406980d249e2041c0772619000e09282b7000501261d2836b0ae1011618082ff027e0c6c17740039c0a000c25c8167296d000e00584bf0972381405781cb00924d542b385832b76011405a93b101ba028404c815b024a2a3406c808d0006020497290b7260a4c3c09a803b078a0144af095f8800703ec96d9301215a468c90b92ed00a210543d08083175e2ea4098800281f75c0481e9191235610544ff81ae8143028470240dd9c0a0374050d6f5008a002c09280a10ee6036411e823908964d3a06ed3550ace002c25f84b91c0a02bc2b495bb008a037404c93b107263d1c38c8219024a083409284db09d2153441b80fb074a192c08182c881f70ca4190828481bb2ffc5fc8517180d02be9aa8567008a3c643a18edf016202649d88219015d01260248e0481474b7c9838415216101260518048815f120424b40a383964d542c184b9097e56ec00585af2d665c0496f8415260d01a68b98151250d012602496f503964d542b48583097256ec03480a32e024102051d5bb097e12e49aa85830ad201240e596f500d2028c2dd930c814756ec25c93550b0615a402481cb2dea01a40e593550b0612fc00580312bf21fd43fd87f70f3623843ce970101023ac48d691950cb23c0434285a700a20ff4b2087250e3e1b3c30c85e080d3469c98390b11c2649e43d0812d0266490c1788e1680934d542c184b9097e56ec022800b00d2072c04c813725be4c1c85884150e86012204cc73503ce1dca024c049026e4b7c981930b234e4c1c85885a700a21cbc70995f9262a35d43fa87f70f361e7469983fd05ce1742034c04501fe036a024c0692571002e25f800b09721754057804526aa15942c1969d0092028c04c80fb01b903fe09186b281bb037498880812572077407f40dd80d2049c06e8139a082077485a40dd8cb200c41b78f010fea144c443813501ba565209bc0ff024f5c048208513100503feb808080814702bc9aa856509b60dc4206848b13b901a6958851b0171012605784b90016012426d87db23c21754983860f216212fc98591a711d61fd44008e7d06060dc49aa8565081a03fc273969d0ad2305423e854d0916153c3b795d1033e1d0ca5b876727c901260578683015e002c25c85d5260e0b1c31290b10c0a12fc98591a72bf21ff43eb930326aa15b42c18565008a01a40938017014610a402484df25561d0c3978062824f035c0e587a102a604b40c084050051045602790e6815f12e400584bf022a02bc9858595226a469c0ed8c1508ba4bc2057c00b097e0454057860f0972175417693170b5e049c2dd860508da305409c809509e613242164127801612fc22b8c15027102be08a84b9001612fc05782ed097e002c25c8115098602bc98b84df09b6) (ReplayFast.packedGroup 6 0x8941aac9b3271d089605e8a1b0fda08940798b9906aa31540ed8732895b0b1c1c984ab2a460372255c125243d02be32784990dd2109c2cc85b100fe16dc01c849f0a9a078c25595b102ea190c05744ab80721d14ad843afa9be0eba254c4ad0956118c83984a920e112b6256800f29b241b2256d077089a003c836845b20e512ae4fb906c89534cec80b81f720ed040e2cb810288634e4412943a7886251dc02883a6894b5a0c3a543a78efa0e9cbff96df11ce1abc2c396410b4e19f4467879d0f361fcc37c88d10c3a14d223ecc6b12262c2a23cd49518c5114e5f08c4916062ab462780e504624f84563441b80ca228a1dad64d0e1a3eda182c59b26d10b663848707131e2b520aac23902aa26ac0438a2683d711e405886950f1615eca0a8f19094607ac3499581093907ae34a878b08a6505423c87430af63c6425182c92ff61c24139875b03d6082c2a182d927f602c41a984fb066a0d2cc0883850d9a127c0ad846b07d60f4c1da920b060a106c26e886710de21ac449884b117633041db97fd19ad0c1619a830528a22b0a1dac0b10d2a15ec2518353066a0ed223cc0b10d2a193c1bf98111945117610994ce823f047c0df445588aa417c83244558826105c91b444b960a2c3498c8af8857b277415e443788ca1202218c22f298a58c2011c0e5044e4cb41c6884900461f2ca80426b801a005c1358986885b30e49968c8086e730441b98c6688573024b2d956b231510a66f08a1a883b152c4978781173d0dd62fe837486c306a437f864880af0a0c20e811f06c2107420f84290086015a20ec41f06c212e49859143064a5494040436186c2107496a436188522e8c2148041100e015402bc57b00ae02041b0802888530a0c989842901020194975892b0ffa215c1978ebf25a910a68a18081083a4b5419281db09724c2cb808283083d1076988841d2285107e2c897ac86f70a941bd8fb68817507c9fa8d4b2f72359a1fbc33d1b450e266568b051932244c657435180aa26ca103c3f7227d068625f82fe820f041c27381a11905041e10381cb042a316463e851f020d081e61d81a1190602f410a8c5906a2081c00d8c8507121474205438986a202f4103801b190a1df4587822f13a60684641833518060cdc60c840518520e241de8849117a139ca5f8c7c880b0e4c75482d72e5209a498d87151305081e0d08c83040e10146424207817a02c41034405880a102e2738c7c880b08544e88c58834306846378351161e30ec4898c4a842b30ec2028c7d042a0d441f68b0e842b320c1a88b0f080a31f461d840b042a51441c2833500360cdc6428c0318320e240d88c288817101463e80bd1806041c2908c8511665e2410a410798760684637941f020e11c2202cc4b06a22c3c0d08c6f0922120c55b834718c90d462748c7d06a230eca278849117a015455b946109d6320a1a8cc7d18763f9461d838518fa068463794510d82041a0d0c1a109be2c3a103d45118f9071e1409534834313740d084db18f9068664196951182212cbfa8c3a820f300cbc48a2d070a30ec05e8c4b0342081c1088107161e244c19b8c83126230620d0cc3b2dc6306419b8339161e0d44641410798761e2402a8ab7046a274c10881c718ee14544b8847111760cd43e481a100e6041c08880e104410ff64ad8c5a8557243ca7b82aa87b71ba421392290b6616c429443d7814a24f21c1c3831fb618ba1eac2f51c6d0efe2748c3887474ba41d140eb89f64f4c4c995a101ca03ac3e488bb108e5184b188c388747408c76190b4872f1154c0c437188ee11aa0c9d13d219a064c898436596460baa1b0c12d2a420604aca435f8f7a5dca076c2f70e0603b21aacbef189e321c4be8c84818f02d4063431788b20c5a197c46900050a8e2c8938082df1d64151415582de0552194c8ef06510c76104831c851f02a41b2427b815621da01fc03f065d0486090827a844b089414740f5842603d21a4d09b0ded024604884ca868b29ac68f402180420d7a199c00f2d890ca61a488dc863b086449c40f5840e03d218dc2d706550c561d183a106d60bf2176c13715710bae89f83f71a1d0b9e890978685b30acc14d870907490a2e28e976a843b1decb9e41d5a4ae1d348f7415182a212fc0ea8f5682db10c4106415189d2193c24482c30c7200545828c5b18a208346188be307f2039c19e96310c46212442087cb277e0ab412a828500e64e7a00ac00f09ce12fc00586cd07a62b540b680732b7e15942b4856d002a12e426e84eb05b20a2c180838505ce51540ab81510c9a2d2467f8bf11a6e2ccc285877b08020eac0b086b9158e34e445c88b52a761bf4434889727e6106c20f821d0b4e19e4469428b82da13ac25f84e702ae0a2c35f907d06650b662738ceb02da13ac27384bf0016055c330815185fa010c4cc86bf05b241f4094815085cf0e14a2a8d2a82db1b34001800b097e139c56a97fb13420c040f88cef19ba02f40b68b77177e29942c5967f0c8d0b6e25f81aa8553186c154402381ca08cc3c397e3183621042e293bf00460a12167c61b0f8a1f2c9df88ed16b2191412a87be8233046466b42cd96662b1469b8d2b045a03940b1818c85170a2c58e4279886e127a12bcabb1626313c6428b1f190d094635e85d9244d090e13f8283133102267db83a3011105462bd849d02a2))))) (q (q (q (ReplayFast.packedGroup 6 0x5f426e8f508217136c273810b038e089415982c1091604a4142825500aa0b1c08380ff080603c4a008813103231c4441987e8217083c159812509161244120810b080e10242b2800d07d243da120c22502520acc0e38027041e353c09284bf097203cc04c846100d1083e273805509222c14163820f04820fdc69e424180aa12441078a1b160a089415982c109160b1ca298c991a6a34fc07882a10cce204a107c491044a015458282c718b6041c6188d1d127d071e2488055058e171427381c7160a316c083862b1861071e273807f0922122c12081c7131a131c007985a838f0b1c2738491001e171415982c1024a122c02a81c7057e2474210810701fe100c623819f8f0e067c61e41c78922003c15c822505660b04092848b025204140e38b61041e39220e3c2c709ce124424580551436071c68c42bf801e4e3a112c4911882089409284e705660154b45938e844b049424884e705660154b4580f3097e0b1c25c8069013211645008461044a49c215cc80700725eaa159c2b3025206ac33d86ed10b2136c6178c4511ce3132159c4db025206ac24884bf0dda0a04092848b058e0acc0858b871a310ace09281290356124425f891d0dda122c1638d1885430cf469e8d372db234d2112c78f1596122c24897d30e75088e1dc884511fe255a10cc5a50c910856c3680bc841719443cb41f3a79e1824a2a8c3e83ab0d3c0e2417b932640441508c3902ef5e5c68e899282b728042e683fc829310542f7939c827b42e423090b2805309c401480430509040e01f825281ef0acc41340ed83e20f8206ec7850c3619147058d80815f03fc30d8a2b215e515c2254071870a4ff457f40398c9e01c401c82250906109c2db80af0b321ba4b92807f097612fc2a6854f03c603b407b80dd0c86557451984e908d6136c27c80ef177a05fc081942706ea0882081c6e90c9e02bc01c8071090616642a681e301ba03dc2a7870d09f213a452184db01da19ec2e2810321363d8c4d98907111e0852081c6e900e213a407689b3044a193c01c84bb097e01c424185990dd215340f184270b6e5c9406e86432aba28cc1ab82810b4211340a4827b29b2040c92f926524424cf409e4149a9b2493a06ec0f7050203b4038854f0a9a089421385b70c9e02bc2cc86e92e4a01fc25d84bf0e4200e42e28359057e0a0c1098dd50d4603742848465147207c40f78a43077626cc5ba40f78502166437480710a9a078c112829f0c9e3e3403f84bf00721134a1983db0e3602c438683b506b203dc0ea40ed8b321ba43278039044a109c2d9972500fe12fc076828106b2564207bc071084e1ba427485b700fe193c057857b0b320cd458b8a6f0d1103b621385b70dd2193c7c6807f015e15ec2cc80f70d12554c076834304225014a1940f780e2193c3748f8d0b3209ec16b94dd286501c63748599084e12ec3278721015e15ec03f828105060464b9284bf02ee056c02384b312ba16dc038940d0292127407b822502ea0b7460241778b321ba4057857b0c9e1c8425d807f05020a0c08c9725007210dc24e41198432286406484ee81ef03dc05a82830c9e02bc2bd8039097612fc235849d086a1c8423d85990dd25c940ad84270b6616dc226867b0b8a0a040238987096651c44ae940d00e25f6c0a4822304f6046436d890711aa24145cc8b9d117a107207bc4bb0c9e1c8437480af0af6166403f80f701c20a0c0f9820b09de03240bd8177093a193c39086e9015e15ec2cc9725097e00e421b84391bd107ce07b80e10502193c057820b093a193c3748039015e1c8425d84bf0b325c9421385b7281a01fc7c683290af6113421c843703e62574038814902322d8454541198dd2193c39080af0cf61714112817505ba046207bc2b901ed0466bb981192ff2526215cc64f2ecd03de105864f015e089424e84270b6612ec32787210dd216dc25f80af0af600e421c8175020203dc140828308ca011c4c384b312ba01c4a06814905ba0d7a105c4bb0c9e1c8437480af0af61664b92807f093a12041058219019227ea112c64f015e0b2207bc0390b321ba4057857b0c9e1c8425d8465087201fc25f867b0b8a1b6c07b828312061d44357828111d219140238b61137a35f207bc67b0b8a1b5c48287cb007210e4213864f0e421ba42db84bf015e1134232847b05060a0407b84a921aa43cc5b08a171d9903de2bd85c5008e12cc4ae97db0446505c0878ac8815f02bc25d803909220b1c39080550dd203dc65c84ee815f02bc01c80d107b607c207bc055015e0a043748b1707b604941f040af824a00e416387210b321ba424389b900fe0a040948055089a171424884ef0d463eb425d84bf0192011c10893cb12b233cc21d856117a22e6201cc281044a02bc16386e9084e0b0402a85b70b6612fc15c92290072122c18594dd09b629bc19680f7063d00e63748039084e16c42ba807f015e0b1c11282b9245212ec02a8599310a13bc7d680c9162e084418e934b27620f8215cc2252f9a02bc09282c70dd2089421385b1058201542d980390b8a548c0f882f9057212b49d282a50b5a02e4b7d81c7020e02f4368834916f2122c46a96cb1402306c44744ad8b6e037475489b307c1089637480af058e109c2d88599058201542db85b3097e19ec1c283db04f614a417b832d097612b41d08e31024a) (ReplayFast.packedGroup 6 0x2f7a016c2c7020e042c02a8a2b02f5003e1638107004a0074143800f021604a402a892f116a4efc35184ef035600b44d982c12d8603fc12a82a8805b042c02a8025058e041c0108af302f500a6bc58640803b003c00e8029004201540858af3058e041c4d9817a8053003cb938021124a00a4016848700aa042c57982c7020e02f40bd968b080628acb6e861911825e0c4258c2b1eda30f2016c00f2e4e00a449282c1004201540858af3058e041c05e817b2d1628ac05785cd281e515461e4029901e2d1a012c01d001f042c01080251f16003c02a8af318720b0405f4025801e008402a810b15e600b40128067090e00a4bdc8c6880cf0084007802d004a01540858af30052019c62e851f2876186c1608bee80cf008402a810b15e6003c016802500520b0496e8b82805302f4290838d05cd009602a810b15e600945ca943b0c3608fa012c05502162bcc24397b91865003e016800f004201540858025187e2c4c1f6942128aa00a46434025804202f401282c7001e249c160805502162bcc30494c11182212c9968bdf1862186c2439783186630f40a5822a804b003c01080bd1ec60094a498c2e80530d3c1c282a5036250f2012c02102163d8c2a2400f8216312401682c70216550c243802105820154579800f025200941a193411f1602f45f4842d18c6050442485c511060aecc3f83a12de231b2012c02d058e042caa1848700423e2c160805515e6041403780bd17d210b461c8b0d182e32046318141108a21240b086070b9a1f744418bd700f62674a4a4021804204a435382f70355008601086a7070a07ca010c6a7070a00a40928055004a006c007810b058e0084243846b08420b040338071046251542a58c332f362f7a038c06718722fa4631822f0db20ef2037c05527fd019e4938c390efa1e1c6e740298052049402a8025003608ec007810b02520b1c033806f187208bc19e8071023618dc5408bb71b9a1afc0bc838082370094014810b024a01bc1608c39066e0cf40078cb7192a1a749e584c1243e074c064c4dd15ed02fe08582c7020e18dc5f440719efa3202037c125087a515402a8025003600a411882c1058e01bc65292dd1acd01be11d8125005208c416082c72a7601bcb878d5880df08c4408874f0c32186c1458beb193500a60928055004a006c014406787264ff2014c23b02160154163810716022c34160823715f201c431b40258582042c163810700aa3e5cad0861b004a003c094901107f60fac014823125ba5144b6e817b116a007443d9421293e182424390a080530b1c083861b00aa042c7cb8c39127e08bc0bb944110920074aa18883090e11e2012c5c516c607f461c402182160b1c0e3401d804a0074b938021004a185464b401d8ec60072012c6970de65c9c2e582d904920bf2010c2450d2e04a40d584a2802b1ac449e400f897e042c05f8385002a04a400784690582046c1638107090e015401080bd2fe64f2c53981a3037200a4bc782853012009441f82fd059601bc326814700ce15dc2b480c914d21404609945528b64ffc60b8579184d01be7a8897707c61b12033c2fd0c9a051c2bb8569019229a411785008053003c2348021017a4f2cbf9810b017e0e1400a82c1058e041c24380550b8a166c13b8a4f005207d4c08864d00263e32010c10b017e0e1400782c1058e041c24380550da200842e28029828251543488d808043072c08580bf002a003c234848702520154142980900420844012883f07420da417e4025a82a0dfc9a7402180aa1b440e5810b002a0b1c083800f090e12e4010837f02f613bc51183508043003c231810b0256046c25c8509025202fc00a828500ce121cc0480250b225e3c23482c1262e11341638a61062a103c2088bd1004200a4a9182530d9a1ff4a9b87c100dd02fe25f800f08d207c408581290e8606640d58300805b0b1c0834025804a00b419a800f090e042c02a84ef0972288c4d94025817e00940168335097e0dfa05fc00f08d2121c02a80bf03e226c41c282c102fa51540da8bab25ba5ee464d41b580aa0b1cafd8d672a7635620bec00f08d207c41c28487021601541638107187205f41178b0c82fb18dc2b140bf817a01540858af3005a003c2348463090e04a416389f3177e0e1416083a128be02fca2a8b27081646b43a7818b10222cea05fc129001e11a44f9802d0216015405f8d6302fa2ce205fc00f08d22efc1c2810b058e02fc6c294ab195502fe0078469177e0e14012802d066a121c0858129017e4d045db94ab129e32c20bec18b235902feb5f89f302fa076cb5940258216015405f84ef007200b419a820f0026128c0da80250afe203c7f88344841f00b402a801b002502fe26e802d066a09dcb618350805b12fc007846908c611340948105035641dc93990ff005a025493f80f303b602fc3dc885b110e12e414b927883e7042c02a940b07fd071e08381f31ead05f6986841525c5003e007801582520b6a007c10b001e04a402a82c7097e05f4277801515aa12e405981c7020e083c11281f326060c948d690b518424c32112c003070a284c0f88198841f0ddc05e84ab0a22372c63a417d82fa137425c8351038f000c0949317097e002c085849708da003c082806901e603b404c8385038e11847ab41c7a4fa49a46a785ed20e505f6005810b00aa)) (q (ReplayFast.packedGroup 6 0x27c2c785e9119a53e460e89010c321c9c07893390b7e23b44718883277e20cca4a82ad2aaa197c0eb411ba522116c9574029846600a2076cb7313c901ee95a800f151a4a440a692ae809301cc00680c7009201ec07682c70586273c05e80df023620b461897cb18b5046e163811b157230f45f6878901ca0d8a08dc51f058e18e43c0854911761f24a59828914c65f2a06fcab5292230e45f48fdf18fd01ee076804907d6031c00682c700e6121403d89cf058e0b0c06f81251872042e3c18c7e81bf0b1c31c80df28260a24be58ab881bf1f143e4887b108e4eb4a4f407b890a55642de980900920034163807302d2037ca48404980f60122076c27507a1031e02f8085058e15ec043898b001a042c24280ed0586031a085c0ed058e0ada076c05f010a0b1c2bd80871185037e16180d9846a046c5539461067222ec9738bde81af065c0cd80f506ce0a3c11040c784720b1c2bd849728b2173a059c4df0fb501ee02f84850a4d017e03982c7001a0b0c02f8089058e01ec08e838500be0b0c13a800d00e613bcb618157058e13ec3278639271e05b42358485084205dc4c98f9727a6073c0b2903680f70b1c02f807b00e60034161808989f628ac07f93c704ba046a03dc2c7001a017c16180ed016a03aa02fc019058e193c010879105865664006807300be56ac2e9807b034e47d49a0808928423e5c9e995a101ca620c22984411871022627d93f9287a4ffc123941280bf0b1c13a82510c9e5484325805f0f220b1c2bd885130e22b5434e869902de15c202fc2c70586193c010857b001a13740d381c500e62784534850118261df402f94310249017e9ff8337154d012632780208087008400682c7000656fc00585670ad2125c57581570086282422e89510902473c33884490e2e0122021c157001a0b1c5758497097256fc2c184bf0006010c0a8857b0166017c788865101120c041c293bb01be0d940c940899f220222059c157001a125c25c95bf0ad2159c0058021058e15ec2dc847b08925574024819703360f2c5ea4049897e003416395212df60bbcb564021801a0b1c24b8aeb004256fc08585670ad2167426e87630d7e13ac25c80b32d4e566402f8449239e50940bc402189d60034161863900e605b4063800d058e0b0c13a95212b3201cc3c882c715d6125c2bd80492a661a7437a8ad506020bf44c486bf1782180421f802080931e4400c82c715d6036437083f10532035c48498712bd60844104966900924d949fe837b0ed2251a06bc2c709f642141638a9501ae1f2445d954f17e9036627d857b0dea167c35f86bd210a2a5406b87c911760874aa78a6d19b5035e08880e517b1031e00c938f008b0b0c006863900e605b2006c4e902fa123c24482c72b32003402280c7160a18e426d8140818f0b1c9c7939501b2010406b93e909765092022c00d058e193cacc817d091e12243ca8275057a011448e8611088e111468584bb0ace17dc2fd850b0dc2084408289b3065609ec0f7931f252e02e40639102808b123c16382bd0586193c2a7848909ce01120a0cc4118a208341a38c52808b2c1459e8a1b08520e2428c9341075a0394116830f0f8a01140c2853703460ec43d981d1039a602a022cb05167a146411680e5059a063419e81631b2900362448141001a1e5416382c30c9e56640be848f00e60af40af938f008a2c14325827510a25b0c1c4851901ca08b418787c70fba51dc6294141801a1224163879505865664327817d091e18e403982bd02be4e3c58280450e76303c6188c5d263a0832022cad5028217ec223400d801a139c4d9400d8f2a0b1c161959902fa123c244800d2ee20114308891d0c960a6414a8851032a27d2022c2c7001a5dc40be8489058656645c5827509124d04327859f0a9e123c3ca82c70af627e43258045088e11142fb825b0d7e2f2482640458f2a0b1c2bd859f13f2247471f85390dea4ebc19883b313ea01141088a38801b0b1c327817d0b3e0b0cacc95210a9e123c244857b001a099c03083b105ca5b0c3b98dc70982245406781f882fb153c2478489058e193cadf8151008612fc25c81570ace15a427484e709b60b0c08296a72b3209d41d8844702fa261c3b1850701fe100c04593c707f204ac211847d2e5d05f63268b1682f319340444177955a310c0958be082bf057c87b8c4082bf0b1c2108c2f155a310c5f082330255050631c90f718a230c4106874718b50136026812f0f3104ae1f382172fbd04a61448c3f021a08d499a94be824b30e455a81b318c5046e61e8ab918fe12345f6410b8f225632082c1052d162fdc7a1838512e65f347b1410589d25a2a06ec90d01a35d3420b96848193076c33688ea817f03940738ca8815f596c1258c09006e445a03dc3a509a2106a038c18b27d901be2ca841e80ab05740af87a4804b003c21798672709008606484c0801f00940388021001e015400d806f0f163e42038c0210d2a01be007810b151d019e1a297ce8043042c0078071180201bc11d802117f20344033945480e3003c5fa406f801e2fd4007810b1802003c7db945480cf0e149fe9648805b3edc0dd9648804b003c0858f3e8043003c085805503ea0b1c0838c01180e265c30d82c117b10076148893c801f009400e8287004201540858af3058e041c016800f187a30bc2e682c101ba) (q (ReplayFast.packedGroup 6 0x12fc83641a3a0f241cc96c846104f5026e22c889e806b076c01a95a6810741dc0a6907280f301dc103808308ae4bea03ac4e91609015630d80e5075a08d4b6e974725ba25a40d188b5118201d403c93bf27c6243c2f5809300aa026c0d285de80ab164c29b8e7d00aa20120d2c0e50352069415542cd9a4e375c05e81db01b90b26be781d0858f06343c5869503d63e42160c1d301da118c3a241d584d20752053c465014d067e31c819e855b0d2c15642bf8f6e047a0afc23302bd015e02b90bc83df0c9c18040b7806202da025c031009503561c281ee814f029c06a42bd8e46155215cc1dd16e1024601a809085431654b8042958316565213dc591286a0d74a35405f84fe017a0d1d70d3095049e0ff8ac10346049a124c9ab003509061548c5a815b02b413d41e78cd61c540da41e5858657620dbc63924ca47c49a990f2834708cc0d1419d8dce0a520a1c4db13910386070811b1c0a03b40cc8635049204044408765028628742a683a482873814070811b033204043b282490c6a03b413981e526a20e4c440854d0cd20c841eb40e18502277c112827f1c0a07940f381cb05861944325832f2f56038424482a1017e1cf4693819d05ee050c805816c833b349c06e8a89039628bc80580a102da194c17881b710760b8a070c32f00320334140827f1c0a038405f8497033a090406e419d83ca11fc3b2819d15dd090619a8a89145e1caca1040e185ee0064066948b073a381425d955d276248a4197864b050209fc05a8335017e125c1c5848101ba03841209421132601b42004173807605da007c00f02e50506007814081bf003c06f41d5801e14b2044c00f011106360c681d48233063408c42b7831a2f52159c00f057907ae00781ea855b063420240eb801e03aa0e2c18d0389022e007808a8553003c1764257801e095a093c00f024d03560c680d481a70634069411d801e0472150c00f1669018e00780628533003c4e74297801e14f214ac18d0b8506f600781bc8523003c4ec428f831a128a145c00f14850a2600794da84f7003c4a84279801e2292138c00f0b7109a6007836c84cf003c2e94117801e045a12ec00f08dd094600787aa836f003c0db4249801e5602123c00f09f509160078bb28483003c4f7423f831a1a2211dc00f177908e6007949c846f003c9da4231801e4f1a115c18d28b1089600789dc843b003c531421b801e4fe210bc00f27a503be00780ee84230634701420f831a3b3a106c18d1369080e0c689ca83ff003c1e041c1831a07020fec18d12dd07e60c6896c83eb003cb2a41f3831a25820e9c00f093907460078aba839f003c55241c7801e2ad20e1c00f152506fe0078aaa8377003c55c41b9801e2aa20dac18d0b0106ce0078aa28363003c55841ab801e2ab20d3c00f1565068e0078aa08333003c24c4197801e2aba0c9c00f15b50636007857a82fb3edc1da874082ef10c41fa40d9801e01cc53180d9292105ce2b7840d04f212020b7c16f16d505c6052962a82df421c1979083029a41ea0b4c00f1469058e14f811b801e0b2206dc0bf1895033606682c70586006406d80b102360b1c05a8335196603aa08dc2c7019a058c32780db075e4074161870b276202d40638285023609540019395155e2f8c17d8c3082c7033400181630c9e006406682c701b6031c142839901620fcc3c682c3070a15ec0b49393282a3c642cf870b0eea29b47e3826902de120405f8a190036009a0b7cba11d5e5154a4c939482d3058c3278019019a0b1c06d80c7050a02c44ee878d05860ba439b8271024a4dc4277416382c6033416380db01620bdc6514163819a09cc00180cd058e193c9c980db0e0e02c4b11870b0af61e342cf8a6d092e18c4a8440cd8c9e006424282c3089a123c23480cd02c660240b48285009204820b4c0b5058e0cd49e995a113262ecc10141638c9e537c1d78743017e1c6c163857b02e209d491393a0819b193c23480bf0f1a113438d82c70af618e40b194150b3e29b40b4816f0f1a058c23493930e0e24dc2478019019a1304afb8b91096d0336327878d0586058ca0a82c70af611a42cf8a6d02d21214c048285069a3e4406681e703ca4eac0b989ea82d3193c163811d04ea09fc024922682c7058c2348465017e1e3424282c3089a1c6c1638737097a05a406681e703ca05dc0b8817984fe031a0bbc4672756135a0b8c64f0c7205ba0b4c737058e0ba432780bf0f1a1c6c31c80ef0c3e1a7c351839b02d205be4dd8a8882db1154917922b082a41720b4c2c70af6047413f9505037e26540e14163858e15ec4bc414189f6264c9e98f97114a143c0ff9694824b05c40639406817f02fc0a08105024a13a48084125828231346178105058e2ab41199631109222f442288ff112e1f74425863916060494b4a8c4509b6312205fc141185e0414163816309120b0c0b4848f23d62ab462680bf00d905a60588c4e82c731246178141020a51420afc235045a34c42748b30828305040af84e71e860e141808bf682bf1a745fb4141869e2fda092c3a70792553208dc3352812006a076c00f093d01ee01c8284807b02e401e80b501d900f6885803d256a0cbc08d403d801e00f410d94d9252100f601e832f252100f603d80b9255e47e495a807725423d9401e83df109e214c42d88db2bc63b2427b84f51012) (ReplayFast.packedGroup 6 0x4b46a480030042121461880bf09120b0c9d1811f03ca049405e94bd18ad0086242827f0089000e05f84850c9e122416180030086022413f817904ea00840248e0501465e740cd80d9123a11ec1389235056d022604693a30086000c05f84850c9e12240448e0501250226021808d27460b0c09295d90111024e05180b31bad02366a480428113000c02184eb017e12143278489170e0374702851d1a920494a4880268087000c05f864f00be010c0448a890e620372044c0430586000c38d80bf091211dc0448019123902260a084ef011208c482689b300fa5bc457f4043858602fc24480428007121400580028087091c0218bdf037e30e4a1c8b0080871df4a2a83bd038e2fa4586884901ca0312001c04301260e14001871b017e121424482c3011a147428b81c718722fa463a80e50efa5f8c662884913d203163e5830e811b05e40e58003017e12240158639097e162c9e5808d018a10542d390b72c0e020c0a0834f08e903168c892e5054212e496d4043800602fc242864f091202f40518523018a299413f8042818b1214005409380061214244802b0c72024c05e85230146002c05e871b223e44240d7838d02523e2a051c0bd037a52f411b4093800607c2046cd49280d000e242800280f3381411280e10eca134c5d8403388ca517a006c27f001900ae327808d00f200cc89f809500561134986875d236101e6046802b089a193c2348078811b00cc015844d0c7217a476040338056193c04692fb08c6193c046803325a10236015844d0c9e18e4046809308ca028c15185eb11be2a6c3ff965b222d028ea11802b089a193ca6c9202811b193c97a864f233a193c2c8802b089a18e401d95031d8232443fe85e324221f04327802b089a05c489581db018a0234b15409388c600aa019c9f70057193c0518e05018e00ac11b82ea8057193c01980a31c0a031c1618077053202f40158335012603f417588850176212c5b683b72d720aa41c282c881fb122421082eb017606ccab181b08127028c702864f0066031c03b80bd012618e406d802b092e11dc07d857d0472081c6eb40fb866a0e1467d8141069e03aebe78fb6818f00ac07580c718620b0c31c812101b5031e3278489014602f461882291c0a0b0c0158093006618e406d819717c63144063807d01d72c141a68bf8818f0f9c51f902481470b0c015863901b60cd46a480a318622c1406380b1032e3174a788be2818f352409640a3805635241618033066a193c03b80a3016a0384063801901d5031e24480fa8147193c019807700563524049863901b60cd4175813d04f2153c244825b1335024e13f802a806700ac13f864f006612fc9898093236100ce019864f00f3536496840338c9e18e406d807901462a2423b80331a1e125c3ca84d88147193c25f91b10c9e4c4c049d30d05c212e498340798c9e18e406d80931512000c03c40938c9e4bec005809325a100ae32786390222031c9d180db014600ac89f800325a22a247e182c48057028c31c80db018e4e8c088864f00ee03f47e1802b1bad03f6051864f02ce081a051c64f018e04ec088863901b6053c85c80b51a1e002c25f84b9014646c403780fc8277031c088864f027618e49d180771f86110c06d413b8222193c063814f08c204f4199813b2355053e941846124f9031e3278043018e3814088864f1a1d04460228151274602fc1618c3117c604440cb82550c9e18e4c048c5115125f7c31185e930ca1f92088c48918620b0c05f8111025b2c14090cbe318ae4dec0cb4111858602fc088811f8c52193c0a88639151200fc50c848119223e9c3d4411181664e8a015c63901b6381406381cb0c9e000cbd58a89004e01dc282802b049e349c3fe87d70222062c0a94111a126116c06e4093889e4c32047c1d90fae1f045a0814e806f00dc1418082806f055c0419263135a4994047925d006e43cc1208275238203cc088803b2a060a7c3fa80931efe202402d890124b647c409082b1057e2812088c9ad01e6540c04980c70235024e3fc88db0fea216c05e950524c2023413d4037811e020c0ab932324ca49742f48111135a498c13a9387062e2a6c52291c10fea089c2d4880110b610bc712939f006e5284310408f82ae020c53d808f23e2024c08f81b70235047e53d938e806f0f1401b8275270e47043fa805b03ae2024400805904be194c889812d06063c72049d2650bd629ec8798093053e3cd4146408f82ae020c53d90f30222598c9279261271e077c047411182ae020c93289ad24c6044453d90f3006e03cca1a87fd0f82047c8f8806b1f4e470414f85a91efe0014930938f26d9047e53d90f324ca03cca1a87fd0f820694930411182ae020c4d6925d022243cc08f91f102c6093c01d80f282c7027c0ab9265135a1fd43fc885b02c6236c05e926104f7584c1cb41638106031c40481631201047e91089ad023e03cc0e5900a8223055c932925d0bd20f1c91089ad24c63ccc01b9323012a50d43fa87fd0ff2216c3e088db085e026c0628f2b270a184c07386fd044e044431e863b1c4a1f1429885a70cbe1fca120c5a904ea4702047c15724ca1cc401b89ad24c64e1cb5a87fd0ff61fe43e0883d11b60314518808f0c7a556c1c841a3858e09020abc157010741dc041906d03460cbc80b41a588c200d20d1c1a30106)))) (q (q (ReplayFast.packedGroup 6 0x13ac6028c01039e08d426f880b17fa02f4bc094550a3e299cb968bf92be21432055cc0113da56142e3880a811309d4277827f2d85007ea6f95f0802f1bfc0d483a9002e0c3418482052e55005e37f83a90a6a005c41c830728e9005e1138360802b005434f878f016200e400b80b303f2153c26d84bb003e2724044826f033a09940f940898d1e1a5439b80ab0a520e0c1098088803f005435180b303f209b434f84e90f1e02c4158801f0e6e0e6c5dc82932aba08841088a9d08d603bc11d817e803f09b413794dd0e120d6200bc0150d1e1a7c04981fd002e14a435483850976136c25f80b11c0a1a54351867b09d20e6c059955d0202007c48e8a9d011318cc4a9401f851627d461883b72c7e21140448d94802f13a400a80b10d46136c25f8e050d2a19ec3c7817d25262c146668c0511ce339a00ac01f0126136c2a7878f0e761c2478c9415126e1d0c05884e901663e4407c93752a2a00543a280171ffe0d0c5d840f986f203ec07c844882572c140cb8c4118b60594618401f8f1e02c413684830256007c11d89c4825709b43c78acb1e3213042978dc6811323fc0448cdd12763012094c69b0d1a0f3c0da410f870a515460040a1ac1e4e7411694d31d12565cb2080e70d5e2084bee810e80771cac01d80a10abe1f4a093c5b5071603bcac44125853e02ca062c4830189048623584350145047e1b8808c8007000c0b4411b8006075208bc0030581003e001800e8223000cb0d410b8006056a083c003020d03fe001825681fb000c14b40fb80060a42076c003071d03ae001828881c7000c4d740df80061b0a06cc00304d103560018116819b000c12840cb800633e2063c0031f1903160018a00817f000c0fa40b38006046a051c00303a5024e0018198811b000c0764089800633b2036c5a70b0a57e40d78f210fe9017e395891f0abe2ed2024c10903c1011615d8d2701ba1ea4544816d00870774000402b847a52c2010c0e501c64cfa00cc15700e6353a008c38501d5003618a80cb179a0e82001c63901b6000c161802b0c9e0044039827f001a05e413a805f010e021409380bd003230cc5ef81bf187204aca09804508421f2461b88bb03825304a228c3e80330064a0987c50f9221ec45d84eb0042318c5f480df30fe5b0c63640218f12322a00cc1b30362071c3c4814b034e5b0c27281bb043a5f2a008c003058600ac0108011036606c400c93a304aa500440c88bd11065254c3f8415034e020c49781c709c613841184019802200641a681ce80330cd400880210386085c27381bb1226136c0d340118042000c161801117ca039c00c83351a922be40b2807d17da620c1638bee80330b0c0088021003251440418be900fa13a457c401980060b0c0088be501ce008400c804315f20d1c1878be70f92138445d892f17d1010e2758019858600440108bed01fe0ce45ed8bd9024a13a405e8be928aa52f41c38bef072a2f72008c0210466000c161824500860044a0987c70f8a1f2441493bf108e012419a93a304aa1f9415387490ea20a1c1de8019080613a42468c6280330e1400182c7003231a4a56932d017a2fec0aa986d055a2c1c1658ae518210126c41856b18d20b1c63340118086000c03e8b071a92000c021801118d201f4583802b082a008411993a304aa0124608806d18be138c2728c6306e65142036cc690efa0914a4686b902d6226444e8817105e212c1538319077a4cb414382cb070a0854a564049824a13a405e94bd18c50046021800300fa2c1c1228021058e00446338049066a0dcc9d18bfb04aa13a4631954f28aa22d41c28493277e0d041be4049800651440368c63026e123c6284043804208cc0158049082a01f4a4a888510f6206c42587cd116a5004a61892f04aa4e8c19a89452c620edc3be8043091e022405881a281131df47b98353162501263118003048a008411982c328260f9c3f287c50f9209549df88472746511c19a8287275a620c4a2856b076e0e14021848f009231747b984230032035463d4049858e0c2c62d842318f1010e1c280fb00923202010c003058600ac6198bdf037e0084618848f187208d404494130f9222ec0214089837e08d420a949510f622d4021cac7008501160df82350a2a01149cf84150a8e5252022c1bf0f9222ec76b8043987e51841638c3c8043000c22684970a8206fc61983bf16020d1c26d8c3480070b0c24480bf000600840218c3f17be06fc61c82c701ca30f43dd8089046d010e0018489008a320402180bd017e0b1c244808982f2004400d8140802303346a48010808b0224021800328a2515402280cd03a101161c28003017a07440bc80448113171c02180bd02f21e2400180bf09120b0c0248bef01ca514419a848d00c61e7c05a89aa809303340f58045028235244d54045866a0922021c0210006122416181ff00861e2428f857d08e215241c28387066a22ec3e480450176530c5f7936117b101160e881cf072a06e2021c489038e000c2448c8109120b1c08584890396010c1c28b5f1d3a3002021c4850912072c0de82c3290a2fa2010c4850912315c2428c31000631747f280450586122424280bf00860084618864b2746047c3ed81e50d921adc19140458586122424280bf008600846a481252746576408f4043825a30c2001c0bf090a122416180031862) (q (ReplayFast.packedGroup 6 0x1ec414f801f0302007400784df1761007e014800f050a10ac3fe87d70fea202400d801f00362c0434e86a3136601047b8802b15fd007e007801f29b2019c01396a91f86268a033c69d2b59007e00789411202007c6938fc3230d007e0078941120200fca34801f0316009c024cfc324b9007e35a8083002e425410d8185031202d400f4029801e0a1421587fd0fae05bc05c803d079a28849278eff12aa384c09a8a872511007615d8d270d960372004c0eb0509001e00382f50021001e00e8007001202d41c280490b8a036c7a18c2f035600547328029018a310a024c011001e0a1400380eb01fa02cc3d8826507aa0e4c16f836b04ba019a00fc0210aa5002600880070012007c05994d900ea113403f8e0501260e4c7a385f8803f012407e80eb29b21134702808d13be153400f4009801209dc007880702061fd440080090022001c05980f9053e02148a386212309021614f8085010e11347028093072605d2043c0870c4202ae8e8803b23ad021e960803b2579021670392be80eb02cc2ed85dd0dde1b8c1eb80a701550176969803b2595002600780b30f620a7c02e842b0fea2024403807524c64b44901933f00120a548c5407580922af40078085151101760078083212a01748494049801e0a12011c00f0111001e003801d85e2004200bd01b212a52ec8274007800e529c00380a9002e00740898c40803b036c0118c410c12050404640178152003c01f880704a61ff43e087b5000e0b2c226846b2cc6130400e8087009201cc00b80ad0199005e9d488a72579001e007803f100e094c3fe8857002e01d40038a0f1b360e8c209809308ee345c0a69194800f01d400b800f007e201c12987fb10621ff442b87d70fea2024507938f07462474209818b052a598c0498433000e054c098812f08ee089c05d8553122e00848714075859602a403a90c7231a4624089804903ee598c8c340758152008c00b800f007e201c12987fb10621ff43eb87f51012023403a938f123a062cb318433052a001c0a98131025e089c05d85530042438203ac0730982294412d80bd03b649840c5807480e702fc88d4023a5aa49940399118802f003c01f880704a61ff442b82cb089a11acb318a0f08d61134007803f100e094c3fc88db0ff620c43fe87c10fea20241c284c1010e02a400e80490192033c056920102ee324441193d92b46569c01087790046042430d813d0316005c19f40cf96fe033601a92068193003c6d880bf8076445200ed18d2232372400e40a9801e406c84a9035212e02b48484049801e00fc04090c70092454a02ec00f206a425c02e90908117343ca6c408987465362042c085004d021e0778477099e153c06789ea810b003c5178d2700ba0372039c18b01924b32032c1f7233901061238040801f003c008406188ee024a007c27f001d01060bd8106801f003c274800f00ca0104273807302ae099c3ef827500c2024c4d9831b0199019600784e9001e010427382b302560d5405984e7025609d4159801501264cc4032825b153a2472032c09326622f240328ea9054a4fec68a406581264cc41d0836705261a9411f4041801e13a40078041089a01cc13a8107090601942018105136608c430c80e72d860fe42eb808a80cb01cc08c404189ce003a00ec75d2599003e046801d097e010404280b304ea137c0518259020218d4007819501520a6a020c0b3003a099c08b401d803a019405982750082028c12c80d31049007604482832f56444412987fd10ae019403980b304ea021c04280d701460964080801d02aa02fa00ec2f52832007201bc107043a5244a2a89c1187900761c2867b020e02cc22686a30242283c105820f006e5194082821d29220e8414c8bd12822007461e86a90b9a505a06bc27500ca0c0402a80a304b2065406683d101ad0466a6c8036811313ac032c065048e041c0bd8089136501967ff8ef704ea0a0c08c8041174604744a68065060204b4059868d0ae6129409441198d3a09d418080550486028c05982590202598c1b8848081c74b440939116818f434489a82e1227501262ca82530ff2236c3fe87c10fea20240bb88232b46569caf3804880270a04063801300fe0c142cd82830246028c07184b90231031e00a80130072006c2cd807f018e0154197854d03c60dac38c825b0741004e01c828f0025052e0838c2f27ee0a745814141802a313a09ecb992bce499209dc07d037504b6096801a826f03ac4d9412dafae02c2093d3d92405047e14080390035043e23480e0815b118419d40a9815202b207dc4bf003503e609384c081df047c05140d389d2028c0468635020210dc1158a02817f0214043867103820724058c2f9002102ae05f84dd06f1019e300859f0369015617e8010805b08f4106401f83de004200dc30100232fd4008801b180900465fb81cf002205942748afa8037139c008cbf5003e5524008801b00ce561200dcc011fca004408381cf003e552457d89a718020714603851d17f224d4a2a80552da20e14b248bd90d7e09acb1480d326510046600801f15f6073caa4812517b211c4b6886bf066a58a410494110022006c016838503d9007e0e78c01015650442388125070a2f6405880111f6e007c53340b1866a1b02055cc01021e02ac5ff8515017a33ec36040ab8156043c3a1867b29be) (ReplayFast.packedGroup 6 0x1fd440080b3053e002c81a814d2079002e78b91471b521312004c011000e0684087801b00220bdc009800f001240fc85c9025217602b485940098022006c17b8013001e4c5c1b787fb11c21fd4400806f04e6001c004844d1386002c00c904b204e410484f8133078a016c310805921ce0a7c82c8fa72151006600780192052118485b4019889a002c40e800f262e196c00c8461207a04ccaab83571002003c824909d078a016c0eb862100b25f042f1829f2c9e415200cc92320450026008801b05ee004c007931706de1ff43eb80070012409c82090670266566c85a40098022006c17b834d069e006400484630255006600d800f04e60064815803b20910066008801b00260bdc037800f262e0dbc00e80290cb60af43fe87c10fea2074400834d066a16a4793802b007604cca9e83ab062200bc1e2805b03ae188402c85e50bce006409f402f801e42940078c15213900ae81c8463186206445824029800e003c817803b20c5007600790130076408a00dc01b00220bdc009800f262e0dbc3fe87d70fea01bc1398007003a081c014802f249100a6400801300ee2c6c23084a1078a014401586212efe00a414f865b05a23e9c02c921c8057004c8f140299002004c31081d7053e17ac7d39218803b006c226800b00220bdc009800f262e0dbc3fa880100de09cc00e80290056009c8a591db02660f144aa80b7273900ae3fb879d0fea200419a800722c246f491c8e7d1e2e0f144aa8419273a39dc11680f10b1202da00ec01b00220bdc139801d0056437c23091e68057004417b8013001e4c5c1b7801f803e1fd200ec27300360044015844d00160bdc009800f262e0dbc3fd88e10fea196c491801f003a4762015c44d0016001c25090e9083211b4049401f9002009a00ec3c500d9006e00882f70026003c98b836f0fee1e743fe87b50fae1fd440e88010f3601bc1c28273069a0cd400d801d005e00ac6188b05001608bc1db97a3108a210c3ee88f5003e04cc01490e7008247a49758e7d044639da020c1332aae566c4a192e30be60522014c01105ee003c98b836f0fea2004014402f802646c489f81332b364c32015c0130022006c00e82f7001e4c5c1b787fd0fae01bc139802b005e04ccacd91e508c6013c87392f6805f1fd44008027229500ae00882f7228612e4063402984e6009c86e401f8102063c32d816102ba0b4a00ec011003e004400d802900260bdc0378273003a00ac099802f015a07dc23192fc805f004c8f1804f08c6439c97a402b802646ac2318064803b004400d802905ee004c007931706de01bc139801d010204cc231802b23ce045497c402b8fea20040fb802723bd0076008801b00520bdc009800f262e0dbc3fc88db0fea216c40e880100de09cc32d82bd003a04cca9e955700760eac231802b078e291434089e3012a026c793804d0096042431d81cd0e0a0862015c02723b9007600d865b002200a417b8013001e4c5c1b787f911b609cc231801d229207a48cd401d80220d0c1a6805f1496173400e40298036004417b8013001e4c5c1b787f51002118c014802b228200ec89c402b80220bdc014800f262e09cc015802721bd00ae32d803b21b607a48944029801e4c5c04090cd2c72432200dc01105ee004c007931706de1fd44008273000e006c92491bd004f049478b401b84e6006c008801f869a0d3c095401b800e004417b83dd0026003c98b836f0ff2236c3fe87c10fea01bc00d88010026001c231801f22be46ec9228f1b247a013c2d48f17078e3c9c5228681012a006404886570caa042431e863b009a192200fc007015a07dc8ae401b800e430401d90ec801b47c4a5d92648013003c02b9029216e07dc85540078022001c197800903e2001c004801b05e60d0c1a6834f066a004c00797cd020e02f480c802901fe003401e80ed0b9a04ea00dc007001203ea00cc0e501d20302006cbbf05721cb404040098012001c00982f1001e0a1417a80b301b2035407580fd0f62099400d801500320e4c16e836906d6003200cc00f000e004c197828504aa0b2c0a384e9003e006426d89808037001c009800f050a099425c81570026404400d802704f10026004800700260bc400782850166035407e802b0726003c003801301b20cbc253802f0a9a153c40a402f8026003c14289b31612045a015c00700260bc4007828504ca1ec406c832f05ea00ac25a83a108220b7c1b4802f001b15342a783a504422eb426a84ed001900be08b80a3011a39eca3181b507ca1dda015c013001e0a141328015031a045c4d9802789be2602004c00f000e004c1788008803303cc0098019005e01a40568098803703cc009808d003200bc034844d0075001e003811f002202cc003801b066a0d341a1834f001e0bcc0138029820e067c0d58c0d185e31345818d570e01009e19a8041002a03fc0a283350082050c15880f5004e134c26882210aa203da013c0f5056219cc07b855100a61bea00dc01b0021007e08381ab181a30bc58193f70e0255d4189401d981a052c0b08b02803702cc007828504c21ec414f8007003600a400e801f020e06ac0af869d09d204140bd401f96065eaca53842b0ffa1f5c3fa8809001e00fc35a80671282020c079926527b24cfc0c1818728d2001404b855326290076007828508561ff43eb826104c6))) (q (ReplayFast.packedGroup 6 0x54cc0f340158002001c0588001001e003403d801300725eac12687fd10ae1fd442d8809089a002405a80050106000c083800b08ca005494581ab189e4254827908d021a00843bc82cf120100561e1800f007e0014003816d0f52349c84c813329b2578c04f87a507de422a009c46900130004003801504ee004c00780050106005c9998009011a024c2748477116e50b2004c001000e005413b80172666003c00280830036120cc1284e10011006e00b8015002603ba00bc0150072004c13b800f1232201c12987f51002005c0028088802f000400780050106001c822905d11ae422a00ac01700320054000800f050a001c47282610002003c0028083074620b4a1580df1609005e00a8001001e0a142268005003202bc3fa8809000e2394a6c8016800700040078002802b003c00082850032011c00a801b000a0e8c000800f050a02bc3fa8809000a007200dc2cd011a035401640158002003c1428019015e1ff43e087f510120954002844d0036120c235842100d60054bca8017073d00566eb80151a4d0076bca80b3002f0a7c157801680370064003800101620e140078285015e1fe446d87fd0f821fd442d97ab000a3d0c2268dd71512349c012909900d6005606e80350f51002e34a81050cf61a54005400d8002001c02a40058002003c003805500f600e4002800d0036529c1e9800f2d52105c00a8a88803700040038055000a003401c83cd236100562128159260d00360008007000a0064918918d00e24992002c005294e0014006845b089a0f4c000800f000e015401c8417005201da006d4d9000b001422681070c12023400a84e900c50016000800700aa00e400c801b003a1644007803100f6092c3fe87b50fea2024058838501660a7c3d8800d114e5824002933f23fa60241008f42801b003c01c80010f620a7c018807b04961fdc3ce87fd0f6a1fd43cd88090cf6498c00691f101422404024925a803b006400d8001001e001c02a80390062004403d824b0fea202407980b301fa041414f87b104ca0fc410191530bf624048c3401b8002001c02a80110d3a00c4000800f000e015403d824b0fea202400c803901620e14000800f016603ac14f87b10036498c90180e3105a240423292c48037041c2e68c5b187a06ecbf0945518ce120c06540198002001c25f805480170e1400a80eb006d002627189b280030064007801100120bdc0b780012082001c833800b0b2e04e480540098032002c004801b00450066140800b0032529c00882f70016165c0008009000e003c20b8d8f1d6e492480581dd26190066140800b294e00642268011000e0bfc070800b0012105c6874019a9b2002e004800f00024254018828104e65eac96891d5003e094a000c00900220d0c1a6834f001e00fcbaa800b0032000400d828105ee05bc00e86a3004e5364a538451001e4294014c09308ee037200ec9f70001006e008800700360bfa000c00f0012006484880110012003c01f97550ff623840058019003a40d417b816f0052001c82e81fb03ba42340008b67209d00a60078465212207ec846401d800e003c82e90970cb6248c848401980120064140814d003a27dca6c8077294e018406840278ff2236c3fe885708b61cc4518928b160a064c68984731b4d00761e68018803727dc070401985020044004801b000e0064007803f2eaa1fd440e8591069e09cc00e803d1f0a48bc8e98133009e125418880b3020e0a7c0cf8f7f0aba16ac16a835b0b7d0076008801b000e0bfc1a7801d089a1a8c0858106803b0064004800704e6003c01f97550fea2004059829f1e2e46e409987f911b6002c00d801d0b22009c8e880a50e621f4c2ac855b0abe1ab2013c0090022001c00d82ff0cf6006400580b5001e00fcbaa87f70f3a1ff43da87f50f36164419a8027008a028495e922b008647f2013d7550fea20240038027245a48041ec821f25864b242328a90804f164439881fb02e61f4c8ff85e30935007601391ca8037002c070844d00220bdc00c800f001200fcbaa827301660a7c02e80090fea200478b80aa80330024140918b001e00fcbaa87f5100209cc01391468017002c0078019029a3224811401980160064140800f001200fcbaa87fd10ae1f0400d801d08be0274262803d03b2023c03e80c2803b053414083cd2271006e64483cd219d002e0058009001e406c81a800720ba04cc00c816f03b24d6a005c01b066a0024008800f007e5d543fa880110b61ff442b8019000e0bfc33d828104e6002c00c8009003a001c947922d24d6343200ec00f001200fcbaa87fd03b6118452c401b8012003c01f97550fea20041408273222e009c86c400b8b22001c05c915b218e462c7aa800b035a454c14f89bf230a10bc8c3847722090066004800f0502006400d90931912409200dc2810012022c00882f70502006c139800f001200fcbaa87f5103a1644003911723a62894917804f06ae04cc87392c501664fec14f80e2803700248c58c89219d006600d800f00120e8c008801b00320bdc0078009007e5d543fe885713b602a200dc01904e6004417b800f001200fcbaa87f911b61ff442b87f5100202cc083829f1e2e0074301801b029a117c86d401b8036474448f90d8803b131403991d1015a475a00dcb93259d0066139800f001200fcbaa87fd10ae) (q (ReplayFast.packedGroup 2 0x3401c8001001e01ec00c8009000a020c0088e050016277c112800307260364075811b016609f404680930a9a13a43a28137175a54cc05340138026002405a8001001e00140418011000e003433d807b007200542e088e530125a7413082b5055e02c43b2800b070a0e840198e8d1f86120c08880371292) (ReplayFast.packedGroup 1 0x2003c009800d00f60024003800311ca0ad403c80b08007000400380b10026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37678 : (runProg 6 (evenMask 217) (s37678,get4 s37678 0) p37678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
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
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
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
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6433 := (m.poolC false [24, 45] [30] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 45] [30] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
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
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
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
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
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
  have Z6605 := (m.poolC false [36, 40] [30] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6657 := (m.poolC false [40, 45] [30] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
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
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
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
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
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
  intro h18 h22 h26 h44 h74 h82 h84 h86 h88 h96 h100 h104 h106 h108 h110 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s37678 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,(R Z6702 u118 118),(R u1 Z4 1)⟩,⟨(R u15 Z737 15),(R Z4400 u26 26),(R Z7449 u110 110),(R u15 Z737 15)⟩,⟨Z1791,(R (R (R Z5336 u22 22) u26 26) u86 86),Z1791,Z1791⟩,⟨(R Z2750 u118 118),Z5970,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z164 u20 20),Z3684,Z6833,(R Z164 u20 20)⟩,⟨(R u88 (R u84 Z1014 84) 88),Z4710,(R Z7684 u110 110),(R u88 (R u84 Z1014 84) 88)⟩,⟨Z2029,(R (R Z5414 u22 22) u86 86),Z2029,Z2029⟩,⟨(R Z2987 u26 26),(R Z6118 u74 74),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,Z6981,(R u79 Z346 79)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R (R Z4941 u22 22) u86 86) u96 96),(R Z7837 u110 110),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2339,(R Z5600 u96 96),Z2339,Z2339⟩,⟨(R u63 Z3137 63),(R Z6342 u118 118),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z565,(R (R Z4126 u22 22) u86 86),(R Z7125 u74 74),Z565⟩,⟨Z1497,Z5098,Z1497,Z1497⟩,⟨(R u113 Z2540 113),(R Z5780 u100 100),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3270 63),(R Z6555 u110 110),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3557,Z6725,(R u65 Z29 65)⟩,⟨(R u79 Z757 79),Z4460,Z7568,(R u79 Z757 79)⟩,⟨Z1871,(R (R (R Z5353 u22 22) u86 86) u100 100),Z1871,Z1871⟩,⟨(R u63 Z2824 63),(R Z6014 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,Z6855,(R u65 Z221 65)⟩,⟨Z1141,Z4764,Z7709,Z1141⟩,⟨Z2083,(R Z5461 u96 96),Z2083,Z2083⟩,⟨Z3009,(R Z6147 u74 74),Z3009,Z3009⟩⟩,⟨⟨(R u104 Z392 104),Z3885,Z7006,(R u104 Z392 104)⟩,⟨Z1377,(R Z4976 u26 26),Z1377,Z1377⟩,⟨Z2364,Z5650,Z2364,Z2364⟩,⟨Z3185,Z6438,Z3185,Z3185⟩⟩,⟨⟨(R Z612 u74 74),(R (R Z4255 u22 22) u86 86),(R Z7151 u74 74),(R Z612 u74 74)⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5147 u96 96),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2594,Z5813,Z2594,Z2594⟩,⟨Z3323,Z6580,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3614,(R (R Z6746 u74 74) u118 118),(R u65 Z62 65)⟩,⟨(R u79 Z793 79),(R Z4558 u100 100),(R Z7619 u110 110),(R u79 Z793 79)⟩,⟨Z1912,(R (R (R Z5373 u22 22) u86 86) u100 100),Z1912,Z1912⟩,⟨(R (R Z2882 u24 24) u40 40),Z6042,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3764,(R Z6888 u74 74),(R Z270 u22 22)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z4816 u26 26) u100 100),Z7740,(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u110 110),(R Z5517 u26 26),(R (R u106 (R Z2187 u74 74) 106) u110 110),(R (R u106 (R Z2187 u74 74) 106) u110 110)⟩,⟨(R u127 Z3056 127),Z6242,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4018,Z7035,(R u65 Z447 65)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5023,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2454,(R Z5724 u96 96),Z2454,Z2454⟩,⟨(R (R Z3227 u110 110) u118 118),Z6470,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4278 u22 22) u86 86),Z7333,(R u79 Z657 79)⟩,⟨Z1659,Z5179,Z1659,Z1659⟩,⟨(R u113 Z2636 113),Z5861,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R Z6615 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z6810,(R u65 Z116 65)⟩,⟨(R u84 Z948 84),Z4632,(R Z7648 u110 110),(R u84 Z948 84)⟩,⟨Z1944,(R (R Z5392 u22 22) u86 86),Z1944,Z1944⟩,⟨(R u49 Z2929 49),(R Z6086 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,Z3823,Z6936,Z300⟩,⟨Z1273,Z4893,(R Z7791 u110 110),Z1273⟩,⟨(R u108 Z2274 108),(R (R Z5548 u26 26) u100 100),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3100 108),(R Z6286 u118 118),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4078 u96 96),(R (R Z7105 u74 74) u118 118),(R u15 Z518 15)⟩,⟨Z1465,Z5054,Z1465,Z1465⟩,⟨(R u49 Z2519 49),(R Z5748 u96 96),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3252 127),(R Z6518 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z694,(R Z4316 u26 26),(R Z7386 u118 118),Z694⟩,⟨(R u106 Z1755 106),(R (R (R Z5317 u22 22) u86 86) u100 100),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2694 u100 100),Z5918,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3439,(R Z6666 u118 118),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3517,Z6707,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),(R Z4412 u26 26),Z7453,(R u79 Z743 79)⟩,⟨(R Z1813 u100 100),(R (R Z5340 u22 22) u86 86),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2767,Z5984,Z2767,Z2767⟩⟩,⟨⟨(R u84 Z184 84),Z3699,Z6838,(R u84 Z184 84)⟩,⟨Z1037,Z4722,Z7688,Z1037⟩,⟨(R u104 Z2064 104),(R Z5418 u26 26),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6126 u74 74),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z364,Z3866,(R Z6988 u110 110),Z364⟩,⟨Z1345,(R (R Z4946 u22 22) u86 86),Z7841,Z1345⟩,⟨(R Z2343 u110 110),(R Z5607 u96 96),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3152 127),Z6404,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z577,(R Z4136 u26 26),(R (R Z7133 u74 74) u110 110),Z577⟩,⟨Z1504,(R Z5106 u26 26),Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z5785 u100 100),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),Z6559,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3575,Z6730,(R u65 Z34 65)⟩,⟨(R u15 Z761 15),Z4484,(R Z7586 u118 118),(R u15 Z761 15)⟩,⟨Z1885,(R (R Z5360 u22 22) u86 86),Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z6019,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3742,(R Z6861 u118 118),(R u65 Z232 65)⟩,⟨(R Z1151 u24 24),(R (R Z4787 u22 22) u86 86),Z7720,(R Z1151 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5465 u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z3018,(R (R Z6156 u74 74) u110 110),Z3018,Z3018⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z3986 u22 22) u86 86),(R Z7012 u110 110),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1387,Z4982,Z1387,Z1387⟩,⟨(R Z2371 u42 42),Z5683,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3192,Z6445,Z3192,Z3192⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4260 u22 22) u26 26) u86 86),(R Z7162 u74 74),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5154 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),Z5824,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,Z6590,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3618,(R Z6775 u110 110),Z88⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4576 u100 100),(R Z7630 u118 118),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1922,(R (R (R Z5378 u22 22) u86 86) u100 100),Z1922,Z1922⟩,⟨(R u104 Z2891 104),Z6056,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨Z275,Z3771,(R Z6893 u74 74),Z275⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4855 u96 96),(R Z7755 u110 110),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2210 u44 44),(R (R Z5521 u26 26) u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3063 127),Z6254,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z455 u74 74),Z4032,(R (R Z7064 u74 74) u110 110),(R Z455 u74 74)⟩,⟨(R u84 Z1428 84),Z5028,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2477 u44 44),(R Z5730 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3234 63),Z6484,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z669,(R (R Z4292 u22 22) u86 86),Z7342,Z669⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5184,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2655,Z5867,Z2655,Z2655⟩,⟨Z3395,(R Z6622 u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,Z6817,(R u65 Z127 65)⟩,⟨(R u84 Z952 84),Z4644,(R Z7656 u110 110),(R u84 Z952 84)⟩,⟨(R u104 Z1963 104),(R (R Z5396 u22 22) u86 86),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u113 Z2940 113),Z6092,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3829,Z6962,(R u15 Z314 15)⟩,⟨Z1283,Z4900,Z7795,Z1283⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5554 u26 26),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨(R u108 Z3111 108),Z6291,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4088,(R Z7109 u74 74),(R u15 Z530 15)⟩,⟨Z1479,(R (R Z5076 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u113 Z2527 113),(R Z5753 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3256 127),(R Z6526 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z718 u74 74),Z4336,(R Z7397 u118 118),(R Z718 u74 74)⟩,⟨(R Z1761 u100 100),(R (R Z5323 u22 22) u86 86),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2706 49),(R Z5938 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3460,Z6671,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R Z6712 u118 118),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),(R Z4432 u100 100),Z7465,(R u79 Z747 79)⟩,⟨Z1821,(R (R Z5344 u22 22) u86 86),Z1821,Z1821⟩,⟨(R Z2777 u22 22),Z5994,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u1 Z199 1),Z3706,(R Z6844 u110 110),(R u1 Z199 1)⟩,⟨Z1063,Z4733,Z7694,Z1063⟩,⟨(R u104 Z2071 104),(R Z5433 u100 100),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u106 Z3001 106),(R Z6132 u74 74),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3876,Z6992,(R (R Z378 u24 24) u40 40)⟩,⟨Z1356,(R (R Z4950 u22 22) u86 86),(R (R Z7851 u110 110) u118 118),Z1356⟩,⟨Z2350,Z5623,Z2350,Z2350⟩,⟨(R u127 Z3163 127),Z6414,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4160,(R (R Z7141 u74 74) u110 110),(R Z589 u44 44)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5125,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u49 (R u18 Z2548 18) 49),Z5802,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3295 127),(R Z6564 u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3585,(R Z6736 u74 74),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z765 15),Z4504,(R Z7595 u118 118),(R u15 Z765 15)⟩,⟨Z1896,(R (R (R Z5364 u22 22) u86 86) u96 96),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R Z6024 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3749,(R Z6872 u118 118),(R u65 Z239 65)⟩,⟨(R u88 Z1158 88),(R (R Z4791 u22 22) u86 86),(R (R Z7728 u110 110) u118 118),(R u88 Z1158 88)⟩,⟨(R u106 Z2110 106),Z5484,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u63 Z3025 63),(R (R Z6161 u74 74) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z411 1),Z3998,(R Z7023 u110 110),(R u1 Z411 1)⟩,⟨Z1392,(R (R Z5002 u96 96) u100 100),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5713 u96 96) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3197,Z6450,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4266 u22 22) u86 86),(R (R Z7170 u74 74) u118 118),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5160,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z5831,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z6595 u118 118),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z6784,(R u1 Z92 1)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R Z4588 u100 100),Z7634,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1930,(R (R Z5382 u22 22) u86 86),Z1930,Z1930⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6064,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z288,Z3794,(R (R Z6899 u74 74) u118 118),Z288⟩,⟨Z1251,(R Z4859 u100 100),(R Z7766 u118 118),Z1251⟩,⟨(R u108 Z2223 108),(R (R Z5536 u26 26) u96 96),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3080,Z6264,Z3080,Z3080⟩⟩,⟨⟨(R Z481 u42 42),Z4042,(R Z7071 u74 74),(R Z481 u42 42)⟩,⟨Z1436,Z5035,Z1436,Z1436⟩,⟨(R u108 Z2499 108),(R Z5740 u96 96),(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨(R u63 Z3241 63),Z6490,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z678,(R (R Z4300 u22 22) u86 86),(R Z7358 u110 110),Z678⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5188,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2670 u20 20),Z5871,(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3413,Z6627,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3661,Z6821,Z139⟩,⟨Z969,Z4682,(R Z7663 u110 110),Z969⟩,⟨Z1990,(R (R Z5406 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u113 Z2952 113),Z6098,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3837,Z6971,(R u15 Z320 15)⟩,⟨Z1315,Z4916,(R Z7806 u118 118),Z1315⟩,⟨Z2295,(R Z5561 u26 26),Z2295,Z2295⟩,⟨(R u108 Z3116 108),Z6312,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z544 79),Z4100,(R Z7115 u74 74),(R u79 Z544 79)⟩,⟨Z1483,(R (R Z5080 u22 22) u86 86),Z1483,Z1483⟩,⟨(R u113 Z2531 113),(R Z5758 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3260 127),Z6536,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u110 110),Z4364,Z7424,(R (R Z722 u74 74) u110 110)⟩,⟨Z1773,(R (R (R Z5327 u22 22) u26 26) u86 86),Z1773,Z1773⟩,⟨(R u49 Z2717 49),Z5954,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3465,(R Z6692 u110 110),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3542,Z6720,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4448,(R Z7483 u110 110),(R u79 Z751 79)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5349 u22 22) u86 86),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u63 Z2814 63),Z6006,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3721,Z6848,(R u1 Z207 1)⟩,⟨(R Z1072 u86 86),Z4742,Z7702,(R Z1072 u86 86)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5455 u96 96),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u106 Z3005 106),(R Z6138 u74 74),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u88 Z385 88),Z3881,(R Z6999 u118 118),(R u88 Z385 88)⟩,⟨Z1367,(R (R Z4968 u26 26) u96 96),Z1367,Z1367⟩,⟨Z2357,Z5640,Z2357,Z2357⟩,⟨Z3175,Z6428,Z3175,Z3175⟩⟩,⟨⟨(R u108 Z601 108),Z4180,(R Z7146 u74 74),(R u108 Z601 108)⟩,⟨Z1545,(R Z5142 u96 96),Z1545,Z1545⟩,⟨(R u113 Z2569 113),Z5807,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3317,Z6570,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R Z6740 u74 74),(R u1 Z42 1)⟩,⟨(R u79 Z785 79),(R Z4538 u96 96),(R Z7603 u118 118),(R u79 Z785 79)⟩,⟨Z1901,(R (R (R Z5369 u22 22) u86 86) u96 96),Z1901,Z1901⟩,⟨Z2859,(R Z6030 u74 74),Z2859,Z2859⟩⟩,⟨⟨Z256,Z3760,(R Z6881 u118 118),Z256⟩,⟨(R u88 Z1165 88),(R (R Z4797 u22 22) u86 86),(R Z7732 u118 118),(R u88 Z1165 88)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5509 u26 26),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u63 Z3037 63),(R Z6166 u74 74),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4007 u96 96),(R Z7031 u110 110),(R u1 Z423 1)⟩,⟨Z1401,(R Z5008 u96 96),Z1401,Z1401⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5720 u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,Z6456,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z4271 u22 22) u86 86) u96 96),Z7322,(R u79 Z646 79)⟩,⟨(R Z1628 u24 24),Z5164,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2632 113),Z5856,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3372,Z6605,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3641,(R Z6791 u118 118),(R u1 Z103 1)⟩,⟨Z935,Z4608,Z7642,Z935⟩,⟨Z1934,(R (R Z5387 u22 22) u86 86),Z1934,Z1934⟩,⟨(R u49 Z2920 49),Z6078,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3810,Z6922,(R Z296 u86 86)⟩,⟨Z1264,Z4874,Z7773,Z1264⟩,⟨Z2241,(R (R Z5540 u26 26) u96 96),Z2241,Z2241⟩,⟨(R Z3094 u44 44),(R Z6278 u110 110),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4058 u22 22) u86 86),(R Z7095 u74 74),(R (R Z485 u26 26) u42 42)⟩,⟨Z1452,Z5050,Z1452,Z1452⟩,⟨(R u49 Z2512 49),(R Z5744 u96 96),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3248 127),Z6502,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z4307 u22 22) u86 86),(R Z7366 u110 110),Z688⟩,⟨(R Z1734 u42 42),(R (R (R Z5313 u22 22) u26 26) u86 86),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2678,Z5890,Z2678,Z2678⟩,⟨Z3420,(R Z6660 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3670,Z6828,Z152⟩,⟨(R u84 Z1004 84),Z4696,(R Z7676 u118 118),(R u84 Z1004 84)⟩,⟨(R u104 Z2006 104),(R (R Z5410 u22 22) u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2958 113),(R Z6107 u74 74),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3849,Z6976,(R u79 Z340 79)⟩,⟨(R (R Z1335 u74 74) u82 82),(R (R Z4937 u22 22) u86 86),(R Z7814 u110 110),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2313,(R Z5581 u26 26),Z2313,Z2313⟩,⟨(R u63 Z3125 63),(R Z6334 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4110,(R Z7119 u74 74),(R u79 Z555 79)⟩,⟨Z1493,(R (R Z5085 u22 22) u86 86),Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R Z5764 u100 100),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),Z6546,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4378 u26 26) u96 96),Z7441,(R u15 Z728 15)⟩,⟨Z1786,(R (R (R Z5331 u22 22) u26 26) u86 86),Z1786,Z1786⟩,⟨(R u113 Z2739 113),(R Z5958 u74 74),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,(R Z6697 u110 110),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3500,(R Z6703 u118 118),(R u1 Z5 1)⟩,⟨(R u15 Z739 15),(R Z4404 u26 26),Z7450,(R u15 Z739 15)⟩,⟨Z1808,(R (R (R Z5337 u22 22) u26 26) u86 86),Z1808,Z1808⟩,⟨Z2756,Z5972,Z2756,Z2756⟩⟩,⟨⟨(R Z165 u20 20),Z3686,(R Z6835 u110 110),(R Z165 u20 20)⟩,⟨(R u88 (R u84 Z1015 84) 88),Z4712,(R Z7685 u118 118),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u104 Z2058 104),(R (R Z5415 u22 22) u86 86),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6120 u74 74),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨Z349,Z3862,Z6982,Z349⟩,⟨Z1341,(R (R (R Z4942 u22 22) u86 86) u100 100),(R (R Z7838 u110 110) u118 118),Z1341⟩,⟨Z2340,(R Z5604 u96 96),Z2340,Z2340⟩,⟨(R u63 Z3139 63),(R Z6343 u118 118),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z567,(R (R Z4127 u22 22) u86 86),(R (R Z7126 u74 74) u118 118),Z567⟩,⟨Z1499,Z5101,Z1499,Z1499⟩,⟨Z2541,(R Z5782 u100 100),Z2541,Z2541⟩,⟨(R u63 Z3271 63),(R Z6556 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3559,(R Z6727 u110 110),(R u65 Z30 65)⟩,⟨Z758,Z4468,(R Z7574 u110 110),Z758⟩,⟨Z1873,(R (R Z5354 u22 22) u86 86),Z1873,Z1873⟩,⟨(R u63 Z2826 63),(R Z6015 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z225 65),Z3737,Z6857,(R u65 Z225 65)⟩,⟨Z1142,(R (R Z4784 u22 22) u86 86),(R Z7710 u118 118),Z1142⟩,⟨Z2095,(R Z5462 u96 96),Z2095,Z2095⟩,⟨(R u106 Z3010 106),(R Z6148 u74 74),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u88 Z393 88),Z3886,(R Z7007 u118 118),(R u88 Z393 88)⟩,⟨Z1381,(R Z4977 u26 26),Z1381,Z1381⟩,⟨Z2368,(R Z5654 u96 96),Z2368,Z2368⟩,⟨Z3188,Z6440,Z3188,Z3188⟩⟩,⟨⟨Z618,(R (R Z4256 u22 22) u86 86),(R (R Z7159 u74 74) u110 110),Z618⟩,⟨(R (R Z1552 u86 86) u96 96),(R Z5148 u100 100),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2595 49),Z5814,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3324,(R Z6586 u110 110),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R Z6747 u74 74),(R u65 Z65 65)⟩,⟨(R Z810 u96 96),(R Z4560 u100 100),(R Z7621 u118 118),(R Z810 u96 96)⟩,⟨Z1918,(R (R (R Z5374 u22 22) u86 86) u100 100),Z1918,Z1918⟩,⟨(R (R Z2883 u24 24) u40 40),Z6050,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z271 u22 22),Z3765,(R Z6889 u74 74),(R Z271 u22 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z4822 u26 26),(R Z7744 u110 110),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2189,(R Z5518 u26 26),Z2189,Z2189⟩,⟨(R u127 Z3057 127),Z6244,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4020,(R Z7036 u118 118),(R u65 Z449 65)⟩,⟨(R u84 Z1422 84),Z5024,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2470,(R Z5726 u96 96),Z2470,Z2470⟩,⟨(R (R Z3228 u110 110) u118 118),Z6472,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4282 u22 22) u86 86),Z7335,(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5180,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,Z5863,Z2645,Z2645⟩,⟨Z3380,(R Z6616 u110 110),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,(R Z6814 u110 110),(R u65 Z117 65)⟩,⟨(R u84 Z949 84),Z4636,Z7649,(R u84 Z949 84)⟩,⟨(R u104 Z1951 104),(R (R Z5393 u22 22) u86 86),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u49 Z2930 49),(R Z6087 u110 110),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z302 15),Z3826,Z6937,(R u15 Z302 15)⟩,⟨Z1274,Z4894,(R (R Z7792 u110 110) u118 118),Z1274⟩,⟨(R u108 Z2275 108),(R (R Z5550 u26 26) u100 100),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3105 108),(R Z6287 u118 118),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4082 u100 100),(R Z7106 u74 74),(R u15 Z519 15)⟩,⟨Z1470,(R (R Z5073 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z5749 u96 96),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3253 127),(R Z6520 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z695,Z4320,(R Z7392 u110 110),Z695⟩,⟨(R u106 Z1756 106),(R (R Z5318 u22 22) u86 86),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2700,Z5919,Z2700,Z2700⟩,⟨Z3452,(R Z6667 u118 118),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3519,Z6708,(R (R u1 Z18 1) u17 17)⟩,⟨(R u79 Z744 79),(R Z4420 u26 26),Z7458,(R u79 Z744 79)⟩,⟨(R Z1814 u100 100),(R (R (R Z5341 u22 22) u86 86) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2774,Z5990,Z2774,Z2774⟩⟩,⟨⟨(R Z189 u100 100),Z3701,Z6839,(R Z189 u100 100)⟩,⟨Z1038,Z4724,Z7689,Z1038⟩,⟨(R u104 Z2065 104),(R (R Z5420 u26 26) u96 96),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2992,(R Z6128 u74 74),Z2992,Z2992⟩⟩,⟨⟨(R Z375 u40 40),Z3868,Z6989,(R Z375 u40 40)⟩,⟨Z1349,(R (R Z4947 u22 22) u86 86),(R Z7842 u118 118),Z1349⟩,⟨(R Z2344 u110 110),(R Z5608 u100 100),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3153 127),Z6406,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,Z4140,(R Z7134 u74 74),Z579⟩,⟨Z1510,(R Z5111 u26 26),Z1510,Z1510⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z5786 u100 100),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3291 127),Z6560,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z35,Z3577,(R Z6732 u74 74),Z35⟩,⟨(R u15 Z762 15),Z4492,Z7588,(R u15 Z762 15)⟩,⟨Z1892,(R (R Z5361 u22 22) u86 86),Z1892,Z1892⟩,⟨(R u127 Z2841 127),Z6020,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3745,Z6862,(R u65 Z233 65)⟩,⟨(R Z1153 u24 24),(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z7721 u118 118),(R Z1153 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5469 u100 100),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3019 63),(R Z6158 u74 74),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z3988 u22 22) u86 86),Z7013,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1388,Z4983,Z1388,Z1388⟩,⟨(R Z2373 u42 42),(R (R Z5708 u96 96) u100 100),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3194,Z6446,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4262 u22 22) u86 86),(R (R Z7167 u74 74) u110 110),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5156 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2607 49),Z5825,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3328,Z6591,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R Z6777 u118 118),(R u1 Z89 1)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z4578 u100 100),Z7631,(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1923,(R (R (R Z5379 u22 22) u86 86) u100 100),Z1923,Z1923⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6058,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z277,Z3773,(R Z6895 u74 74),Z277⟩,⟨Z1235,(R Z4856 u96 96),(R Z7763 u110 110),Z1235⟩,⟨(R Z2212 u44 44),(R (R (R Z5532 u26 26) u96 96) u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3068,Z6255,Z3068,Z3068⟩⟩,⟨⟨Z460,Z4036,(R (R Z7066 u74 74) u118 118),Z460⟩,⟨(R u84 Z1429 84),Z5030,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5731 u96 96),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3235 63),(R Z6486 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z671,(R (R Z4294 u22 22) u86 86),Z7343,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5185,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2658,Z5868,Z2658,Z2658⟩,⟨Z3397,(R Z6623 u118 118),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,Z6818,(R u65 Z128 65)⟩,⟨Z960,Z4648,Z7657,Z960⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5403 u22 22) u86 86),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u113 Z2943 113),(R Z6094 u118 118),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3830,Z6965,(R u15 Z315 15)⟩,⟨Z1285,(R (R Z4905 u22 22) u86 86),(R Z7796 u118 118),Z1285⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5555 u26 26),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3112,Z6292,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),Z4090,(R Z7110 u74 74),(R u15 Z531 15)⟩,⟨Z1480,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1480,Z1480⟩,⟨(R u113 Z2528 113),(R Z5755 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3257 127),Z6530,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4340,(R Z7419 u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1765,(R (R Z5324 u22 22) u86 86),Z1765,Z1765⟩,⟨(R u49 Z2707 49),Z5942,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3462,Z6672,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z6713 u74 74),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4436,(R Z7466 u118 118),(R u79 Z748 79)⟩,⟨Z1822,(R (R Z5346 u22 22) u86 86),Z1822,Z1822⟩,⟨(R Z2778 u22 22),Z5996,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u1 Z200 1),Z3716,Z6845,(R u1 Z200 1)⟩,⟨Z1064,(R (R Z4735 u22 22) u86 86),(R Z7695 u118 118),Z1064⟩,⟨(R u104 Z2076 104),Z5435,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3002,(R Z6134 u74 74),Z3002,Z3002⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3878,Z6993,(R (R Z379 u24 24) u40 40)⟩,⟨Z1362,(R (R Z4951 u22 22) u86 86),(R Z7852 u118 118),Z1362⟩,⟨Z2351,Z5624,Z2351,Z2351⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4168,(R Z7142 u74 74),(R Z590 u44 44)⟩,⟨Z1532,(R (R Z5138 u96 96) u100 100),Z1532,Z1532⟩,⟨(R u49 Z2549 49),Z5803,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3296 127),Z6566,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,(R Z6737 u74 74),(R u1 Z39 1)⟩,⟨(R u15 Z766 15),Z4508,Z7596,(R u15 Z766 15)⟩,⟨Z1897,(R (R (R Z5365 u22 22) u86 86) u96 96),Z1897,Z1897⟩,⟨(R u127 Z2850 127),Z6026,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,Z3756,(R Z6878 u110 110),Z244⟩,⟨(R u88 Z1159 88),(R (R Z4793 u22 22) u86 86),(R Z7729 u110 110),(R u88 Z1159 88)⟩,⟨(R u106 Z2113 106),Z5495,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u63 Z3030 63),(R (R Z6162 u74 74) u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4000,Z7024,(R u1 Z414 1)⟩,⟨Z1393,(R Z5003 u96 96),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5716 u96 96) u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6453,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4267 u22 22) u86 86),(R Z7171 u74 74),(R u15 Z633 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5161,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z5832,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3355,Z6598,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,Z6785,(R u1 Z100 1)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4592,Z7637,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1931,(R (R Z5384 u22 22) u86 86),Z1931,Z1931⟩,⟨Z2912,Z6066,Z2912,Z2912⟩⟩,⟨⟨Z291,Z3797,(R Z6900 u74 74),Z291⟩,⟨(R (R Z1259 u17 17) u26 26),Z4870,Z7767,(R (R Z1259 u17 17) u26 26)⟩,⟨(R u108 Z2224 108),(R (R Z5537 u26 26) u96 96),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3082,Z6270,Z3082,Z3082⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z4044,(R Z7072 u74 74),(R (R Z482 u26 26) u42 42)⟩,⟨(R u84 Z1440 84),Z5044,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u49 Z2509 49),(R Z5741 u96 96),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3242 63),Z6492,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z682,(R (R Z4302 u22 22) u86 86),Z7359,Z682⟩,⟨Z1712,Z5189,Z1712,Z1712⟩,⟨(R Z2671 u20 20),Z5879,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3415,(R Z6657 u110 110),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3665,(R Z6825 u110 110),Z141⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4684,(R Z7665 u118 118),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2001 u40 40),(R (R Z5407 u22 22) u86 86),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2953 113),Z6099,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3842,Z6972,(R u79 Z328 79)⟩,⟨Z1318,Z4917,Z7807,Z1318⟩,⟨Z2300,(R Z5573 u26 26),Z2300,Z2300⟩,⟨(R u108 Z3117 108),Z6314,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4104,(R (R Z7116 u74 74) u118 118),(R u79 Z545 79)⟩,⟨Z1490,(R (R Z5082 u22 22) u86 86),Z1490,Z1490⟩,⟨(R u113 Z2532 113),(R Z5759 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3261 127),Z6538,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4368,Z7426,(R (R Z723 u74 74) u110 110)⟩,⟨Z1774,(R (R (R Z5328 u22 22) u26 26) u86 86),Z1774,Z1774⟩,⟨(R u49 Z2718 49),Z5955,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3467,(R (R Z6694 u110 110) u118 118),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3543,Z6721,(R u65 Z26 65)⟩,⟨(R u79 Z752 79),Z4452,(R (R Z7484 u110 110) u118 118),(R u79 Z752 79)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5350 u22 22) u86 86),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u63 Z2815 63),Z6007,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z211 1),Z3722,Z6850,(R u1 Z211 1)⟩,⟨(R Z1074 u86 86),Z4747,(R Z7703 u118 118),(R Z1074 u86 86)⟩,⟨(R u104 Z2080 104),(R Z5456 u96 96),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z3006,(R Z6139 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3882,Z7000,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1370,(R (R Z4969 u26 26) u100 100),Z1370,Z1370⟩,⟨Z2358,Z5643,Z2358,Z2358⟩,⟨Z3177,(R Z6433 u110 110),Z3177,Z3177⟩⟩,⟨⟨(R u108 Z609 108),Z4184,(R (R Z7148 u74 74) u110 110),(R u108 Z609 108)⟩,⟨(R (R Z1547 u86 86) u96 96),(R Z5143 u96 96),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2570 113),Z5809,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3318,Z6571,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3598,(R Z6742 u74 74),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z786 79),(R Z4542 u96 96),Z7604,(R u79 Z786 79)⟩,⟨Z1906,(R (R (R Z5370 u22 22) u86 86) u96 96),Z1906,Z1906⟩,⟨Z2860,(R Z6031 u74 74),Z2860,Z2860⟩⟩,⟨⟨Z262,Z3761,Z6882,Z262⟩,⟨Z1168,(R (R Z4798 u22 22) u86 86),Z7733,Z1168⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5510 u26 26) u96 96),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3045 127),(R Z6167 u74 74),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4010 u100 100),(R (R Z7032 u110 110) u118 118),(R u1 Z424 1)⟩,⟨Z1404,(R Z5009 u96 96),Z1404,Z1404⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5721 u96 96),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3224 u110 110) u118 118),Z6458,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4272 u22 22) u86 86) u96 96),(R Z7328 u110 110),(R u79 Z647 79)⟩,⟨Z1629,Z5166,Z1629,Z1629⟩,⟨(R u113 Z2633 113),Z5857,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3373,Z6606,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3642,Z6807,(R u1 Z104 1)⟩,⟨Z936,Z4616,Z7643,Z936⟩,⟨Z1941,(R (R Z5388 u22 22) u86 86),Z1941,Z1941⟩,⟨(R u49 Z2921 49),Z6079,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u86 86),Z3813,(R Z6928 u110 110),(R Z297 u86 86)⟩,⟨Z1265,Z4875,(R Z7783 u110 110),Z1265⟩,⟨(R u108 (R u106 Z2269 106) 108),(R (R Z5541 u26 26) u96 96),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨(R Z3095 u44 44),(R Z6280 u110 110),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z512,(R (R Z4059 u22 22) u86 86),(R Z7097 u74 74),Z512⟩,⟨Z1454,Z5051,Z1454,Z1454⟩,⟨(R u49 Z2514 49),(R Z5745 u96 96),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3249 127),Z6510,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R Z4308 u22 22) u86 86),(R Z7368 u118 118),Z689⟩,⟨Z1735,(R (R Z5314 u22 22) u86 86),Z1735,Z1735⟩,⟨(R u84 Z2682 84),Z5895,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3432,Z6662,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z156,Z3680,Z6829,Z156⟩,⟨(R u84 Z1005 84),Z4700,Z7677,(R u84 Z1005 84)⟩,⟨(R u104 Z2007 104),(R (R Z5411 u22 22) u86 86),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2965,(R Z6108 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z341 79),Z3854,(R Z6978 u110 110),(R u79 Z341 79)⟩,⟨(R Z1336 u82 82),(R (R (R Z4938 u22 22) u26 26) u86 86),(R Z7815 u118 118),(R Z1336 u82 82)⟩,⟨Z2318,(R Z5583 u26 26),Z2318,Z2318⟩,⟨(R u63 Z3126 63),(R Z6336 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4112,(R Z7120 u74 74),(R u79 Z556 79)⟩,⟨Z1494,(R (R Z5086 u22 22) u86 86),Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R Z5774 u100 100),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),Z6547,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4384 u26 26) u100 100),Z7443,(R u15 Z730 15)⟩,⟨Z1787,(R (R (R Z5332 u22 22) u26 26) u86 86),Z1787,Z1787⟩,⟨(R u113 Z2743 113),(R Z5959 u74 74),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z6698 u110 110),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,(R Z6704 u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),(R Z4406 u26 26),(R Z7451 u118 118),(R u15 Z741 15)⟩,⟨Z1809,(R (R (R Z5338 u22 22) u26 26) u86 86),Z1809,Z1809⟩,⟨Z2761,Z5978,Z2761,Z2761⟩⟩,⟨⟨(R u84 Z175 84),Z3688,Z6836,(R u84 Z175 84)⟩,⟨(R u84 (R Z1020 u82 82) 84),Z4716,Z7686,(R u84 (R Z1020 u82 82) 84)⟩,⟨(R u104 Z2059 104),(R (R Z5416 u22 22) u86 86),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6122 u74 74),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z353,Z3863,Z6984,Z353⟩,⟨Z1343,(R (R Z4943 u22 22) u86 86),(R Z7839 u110 110),Z1343⟩,⟨Z2341,(R Z5605 u96 96),Z2341,Z2341⟩,⟨(R u63 Z3140 63),Z6346,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z568,(R (R Z4128 u22 22) u86 86),(R Z7128 u74 74),Z568⟩,⟨Z1500,(R Z5102 u26 26),Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R Z5783 u100 100),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),Z6557,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3561,Z6728,(R u65 Z31 65)⟩,⟨(R u15 Z759 15),(R Z4470 u96 96),Z7577,(R u15 Z759 15)⟩,⟨Z1879,(R (R Z5355 u22 22) u86 86),Z1879,Z1879⟩,⟨(R u127 Z2834 127),(R Z6016 u110 110),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3739,(R Z6859 u110 110),(R u65 Z226 65)⟩,⟨Z1148,(R (R (R Z4785 u22 22) u26 26) u86 86),Z7711,Z1148⟩,⟨Z2096,(R Z5463 u96 96),Z2096,Z2096⟩,⟨(R u106 Z3011 106),(R (R Z6154 u74 74) u110 110),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3974,Z7008,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1382,(R Z4978 u26 26),Z1382,Z1382⟩,⟨(R Z2369 u42 42),(R Z5657 u96 96),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3189,(R Z6442 u118 118),Z3189,Z3189⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4258 u22 22) u26 26) u86 86),(R Z7160 u74 74),(R u15 Z619 15)⟩,⟨Z1553,(R Z5152 u100 100),Z1553,Z1553⟩,⟨(R u49 Z2596 49),Z5815,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3325,(R Z6587 u110 110),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,Z6769,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4568 u100 100),(R Z7627 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1919,(R (R (R Z5376 u22 22) u86 86) u100 100),Z1919,Z1919⟩,⟨(R (R Z2884 u24 24) u40 40),Z6052,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u22 22),Z3767,(R Z6890 u74 74),(R Z272 u22 22)⟩,⟨(R u88 Z1218 88),(R Z4850 u96 96),Z7745,(R u88 Z1218 88)⟩,⟨Z2203,(R Z5519 u26 26),Z2203,Z2203⟩,⟨(R u127 Z3061 127),Z6248,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4026,(R Z7056 u74 74),(R u65 Z450 65)⟩,⟨Z1423,Z5025,Z1423,Z1423⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5728 u96 96),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6478 u110 110),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4284 u22 22) u86 86),Z7337,(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5182,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,Z5864,Z2647,Z2647⟩,⟨Z3392,Z6618,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z6815,(R u65 Z118 65)⟩,⟨(R u84 Z950 84),Z4638,(R Z7650 u118 118),(R u84 Z950 84)⟩,⟨(R u104 Z1954 104),(R (R Z5394 u22 22) u86 86),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u49 Z2932 49),(R Z6088 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3827,Z6938,(R u15 Z308 15)⟩,⟨Z1277,Z4897,(R Z7793 u110 110),Z1277⟩,⟨(R u108 Z2278 108),(R Z5551 u26 26),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u108 Z3107 108),(R Z6288 u118 118),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4084 u100 100),(R Z7107 u74 74),(R u15 Z524 15)⟩,⟨Z1471,(R (R (R Z5074 u22 22) u26 26) u86 86),Z1471,Z1471⟩,⟨(R u113 Z2525 113),(R Z5750 u96 96),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3254 127),Z6521,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z705,Z4324,(R (R Z7393 u110 110) u118 118),Z705⟩,⟨Z1757,(R (R Z5319 u22 22) u86 86),Z1757,Z1757⟩,⟨(R u49 Z2701 49),Z5923,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3456,(R Z6668 u118 118),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R Z6710 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4424,Z7462,(R u79 Z745 79)⟩,⟨(R Z1815 u100 100),(R (R (R Z5342 u22 22) u86 86) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2775 u22 22),Z5991,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z194,Z3703,Z6840,Z194⟩,⟨(R (R Z1046 u17 17) u22 22),Z4728,Z7691,(R (R Z1046 u17 17) u22 22)⟩,⟨(R u104 Z2066 104),(R Z5422 u26 26),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2995,(R Z6130 u74 74),Z2995,Z2995⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3874,(R Z6990 u118 118),(R (R Z376 u24 24) u40 40)⟩,⟨Z1351,(R (R Z4948 u22 22) u86 86),(R (R Z7849 u110 110) u118 118),Z1351⟩,⟨(R Z2345 u110 110),Z5619,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3154 127),Z6410,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4152 u100 100),(R (R Z7135 u74 74) u118 118),(R Z587 u44 44)⟩,⟨Z1516,(R Z5114 u26 26),Z1516,Z1516⟩,⟨(R u49 Z2546 49),Z5790,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3292 127),(R Z6562 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3578,(R Z6733 u74 74),(R u1 Z36 1)⟩,⟨(R u15 Z763 15),Z4496,(R Z7593 u110 110),(R u15 Z763 15)⟩,⟨Z1893,(R (R Z5362 u22 22) u86 86),Z1893,Z1893⟩,⟨(R u127 Z2846 127),(R Z6022 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3746,(R Z6870 u110 110),(R u65 Z237 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z4789 u22 22) u86 86) u100 100),Z7722,(R Z1154 u24 24)⟩,⟨(R Z2107 u42 42),Z5475,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3023 63),(R Z6159 u74 74),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z406,Z3992,(R Z7014 u118 118),Z406⟩,⟨Z1389,Z4987,Z1389,Z1389⟩,⟨(R Z2374 u42 42),(R (R Z5709 u96 96) u100 100),(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3195,Z6447,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4263 u22 22) u86 86),(R (R (R Z7168 u74 74) u110 110) u118 118),(R u15 Z630 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5157,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2609 49),Z5827,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3342,Z6592,Z3342,Z3342⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z6778,(R u1 Z90 1)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R Z4580 u100 100),(R Z7632 u118 118),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1924,(R (R (R Z5380 u22 22) u86 86) u100 100),Z1924,Z1924⟩,⟨(R u104 Z2902 104),Z6062,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨Z282,Z3774,(R (R Z6897 u74 74) u110 110),Z282⟩,⟨Z1247,(R Z4857 u96 96),(R (R Z7764 u110 110) u118 118),Z1247⟩,⟨(R Z2214 u44 44),(R (R Z5533 u26 26) u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3071,Z6256,Z3071,Z3071⟩⟩,⟨⟨Z470,Z4038,(R Z7067 u74 74),Z470⟩,⟨(R u84 Z1434 84),Z5032,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5738 u96 96),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3237 63),(R Z6487 u118 118),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z676,(R (R Z4296 u22 22) u86 86),(R Z7349 u110 110),Z676⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5186,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,Z5869,Z2664,Z2664⟩,⟨Z3399,(R Z6624 u118 118),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3658,Z6819,(R u65 Z129 65)⟩,⟨Z961,Z4676,(R Z7658 u118 118),Z961⟩,⟨Z1977,(R (R Z5404 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u113 Z2946 113),(R Z6095 u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3831,(R Z6967 u110 110),(R u15 Z317 15)⟩,⟨Z1286,Z4908,(R Z7804 u110 110),Z1286⟩,⟨(R u108 Z2287 108),(R Z5556 u26 26),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u108 Z3113 108),Z6310,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z539 79),Z4092,(R Z7112 u74 74),(R u79 Z539 79)⟩,⟨Z1481,(R (R (R Z5078 u22 22) u86 86) u100 100),Z1481,Z1481⟩,⟨(R u113 Z2529 113),(R Z5756 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3258 127),Z6534,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4356,Z7422,(R (R Z720 u74 74) u110 110)⟩,⟨Z1770,(R (R Z5325 u22 22) u86 86),Z1770,Z1770⟩,⟨(R u49 Z2712 49),Z5943,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3463,(R Z6690 u110 110),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3539,Z6718,(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4438,Z7467,(R u79 Z749 79)⟩,⟨Z1828,(R (R Z5347 u22 22) u86 86),Z1828,Z1828⟩,⟨(R Z2779 u22 22),Z5998,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u1 Z201 1),Z3718,(R Z6846 u118 118),(R u1 Z201 1)⟩,⟨(R Z1070 u86 86),(R Z4737 u26 26),Z7696,(R Z1070 u86 86)⟩,⟨(R u104 (R Z2077 u100 100) 104),Z5439,(R u104 (R Z2077 u100 100) 104),(R u104 (R Z2077 u100 100) 104)⟩,⟨(R u106 Z3003 106),(R Z6135 u74 74),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u88 Z382 88),Z3879,(R Z6997 u110 110),(R u88 Z382 88)⟩,⟨Z1364,(R Z4955 u96 96),Z1364,Z1364⟩,⟨Z2352,Z5628,Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6418,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z591 u44 44),Z4172,(R (R Z7143 u74 74) u118 118),(R Z591 u44 44)⟩,⟨Z1533,(R Z5139 u96 96),Z1533,Z1533⟩,⟨(R u49 (R u18 Z2550 18) 49),Z5805,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3298 127),Z6567,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z6738 u74 74),(R u1 Z40 1)⟩,⟨(R u15 Z767 15),(R (R Z4514 u96 96) u100 100),(R Z7601 u110 110),(R u15 Z767 15)⟩,⟨Z1899,(R (R (R Z5367 u22 22) u86 86) u96 96),Z1899,Z1899⟩,⟨(R u127 Z2852 127),Z6027,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3758,(R (R Z6879 u110 110) u118 118),Z247⟩,⟨(R u88 Z1161 88),(R (R Z4795 u22 22) u86 86),(R Z7730 u118 118),(R u88 Z1161 88)⟩,⟨(R u106 Z2115 106),Z5503,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3031 63),(R (R Z6163 u74 74) u118 118),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4004,(R Z7025 u118 118),(R u1 Z415 1)⟩,⟨Z1394,(R Z5004 u96 96),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5717 u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,Z6454,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4268 u22 22) u86 86),(R (R Z7172 u74 74) u118 118),(R u15 Z634 15)⟩,⟨Z1618,Z5162,Z1618,Z1618⟩,⟨(R u113 Z2623 113),Z5833,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3357,Z6599,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3637,(R Z6789 u110 110),(R u1 Z101 1)⟩,⟨Z917,Z4600,(R Z7639 u110 110),Z917⟩,⟨Z1932,(R (R Z5385 u22 22) u86 86),Z1932,Z1932⟩,⟨(R u49 Z2914 49),Z6070,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z294 u86 86),Z3799,Z6920,(R Z294 u86 86)⟩,⟨(R (R Z1260 u17 17) u26 26),Z4871,(R Z7768 u118 118),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u108 Z2225 108),(R (R Z5538 u26 26) u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3086,Z6271,Z3086,Z3086⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z4048,(R Z7074 u74 74),(R (R Z483 u26 26) u42 42)⟩,⟨(R Z1443 u96 96),Z5046,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R u49 Z2510 49),(R Z5742 u96 96),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3244 63),Z6494,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z684,(R (R Z4304 u22 22) u86 86),(R Z7360 u118 118),Z684⟩,⟨Z1724,Z5191,Z1724,Z1724⟩,⟨(R Z2672 u20 20),(R Z5882 u74 74),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3417,(R Z6658 u110 110),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3666,Z6826,Z146⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4688,Z7666,(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2002 u40 40),(R (R Z5408 u22 22) u86 86),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2955 113),Z6100,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3847,Z6973,(R u79 Z331 79)⟩,⟨Z1321,Z4919,(R Z7812 u110 110),Z1321⟩,⟨Z2303,(R Z5576 u26 26),Z2303,Z2303⟩,⟨Z3119,Z6318,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z550 79),Z4106,(R Z7117 u74 74),(R u79 Z550 79)⟩,⟨Z1491,(R (R Z5083 u22 22) u86 86),Z1491,Z1491⟩,⟨(R u113 Z2533 113),(R Z5760 u100 100),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3263 127),Z6539,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4372 u26 26),(R Z7430 u110 110),(R u15 Z726 15)⟩,⟨Z1783,(R (R (R (R Z5329 u22 22) u26 26) u86 86) u96 96),Z1783,Z1783⟩,⟨(R u49 Z2719 49),Z5956,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3488,(R (R Z6695 u110 110) u118 118),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3553,Z6722,(R u65 Z27 65)⟩,⟨(R u79 Z753 79),Z4456,Z7487,(R u79 Z753 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5351 u22 22) u86 86),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u63 Z2820 63),Z6008,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z212 1),Z3724,(R Z6852 u110 110),(R u1 Z212 1)⟩,⟨Z1075,(R (R Z4752 u22 22) u86 86),Z7706,Z1075⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5458 u96 96),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u106 Z3007 106),(R Z6140 u74 74),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z390,Z3883,Z7003,Z390⟩,⟨Z1371,(R Z4970 u26 26),Z1371,Z1371⟩,⟨Z2362,Z5647,Z2362,Z2362⟩,⟨Z3182,(R Z6434 u110 110),Z3182,Z3182⟩⟩,⟨⟨(R u108 Z610 108),Z4188,(R Z7149 u74 74),(R u108 Z610 108)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5144 u96 96),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2575 113),Z5810,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3320,Z6578,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R (R Z6744 u74 74) u110 110),(R u1 Z44 1)⟩,⟨(R u79 Z788 79),(R Z4543 u96 96),(R Z7608 u110 110),(R u79 Z788 79)⟩,⟨Z1907,(R (R (R Z5371 u22 22) u86 86) u96 96),Z1907,Z1907⟩,⟨Z2870,(R Z6032 u74 74),Z2870,Z2870⟩⟩,⟨⟨Z265,Z3762,(R Z6883 u118 118),Z265⟩,⟨Z1171,(R Z4813 u26 26),(R Z7737 u110 110),Z1171⟩,⟨(R u106 Z2170 106),(R (R Z5511 u26 26) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u127 Z3049 127),(R Z6168 u74 74),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4012 u100 100),(R Z7033 u110 110),(R u1 Z426 1)⟩,⟨Z1413,(R Z5012 u100 100),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5722 u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3225 u118 118),Z6460,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4274 u22 22) u86 86) u100 100),(R Z7330 u118 118),(R u79 Z648 79)⟩,⟨(R Z1630 u24 24),Z5167,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2634 113),Z5858,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,Z6607,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z113,Z3644,Z6808,Z113⟩,⟨(R (R Z940 u17 17) u20 20),Z4620,Z7644,(R (R Z940 u17 17) u20 20)⟩,⟨Z1942,(R (R Z5389 u22 22) u86 86),Z1942,Z1942⟩,⟨(R u49 Z2926 49),Z6080,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z298 u86 86),Z3814,(R Z6930 u118 118),(R Z298 u86 86)⟩,⟨Z1267,Z4877,Z7784,Z1267⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5542 u26 26) u100 100),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R Z3096 u44 44),Z6283,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4060 u22 22) u86 86),(R Z7099 u74 74),(R u15 Z513 15)⟩,⟨Z1455,Z5052,Z1455,Z1455⟩,⟨(R u49 Z2515 49),(R Z5746 u96 96),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3250 127),Z6512,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R (R Z4310 u22 22) u86 86),(R Z7373 u110 110),Z690⟩,⟨(R Z1736 u42 42),(R (R Z5315 u22 22) u86 86),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u84 Z2688 84),Z5903,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3434,Z6663,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z6830,Z159⟩,⟨(R u84 Z1006 84),Z4704,(R Z7682 u110 110),(R u84 Z1006 84)⟩,⟨(R u104 Z2009 104),(R (R Z5412 u22 22) u86 86),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2966,(R Z6110 u74 74),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z343 79),Z3858,Z6979,(R u79 Z343 79)⟩,⟨(R (R Z1338 u74 74) u82 82),(R (R Z4939 u22 22) u86 86),Z7816,(R (R Z1338 u74 74) u82 82)⟩,⟨Z2319,(R (R Z5598 u96 96) u100 100),Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6338,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4116,(R Z7122 u74 74),(R u79 Z557 79)⟩,⟨Z1495,(R (R Z5087 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u113 Z2537 113),(R Z5776 u100 100),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),Z6548,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4388 u26 26),Z7444,(R u15 Z732 15)⟩,⟨Z1788,(R (R (R Z5334 u22 22) u26 26) u86 86),Z1788,Z1788⟩,⟨(R u113 Z2744 113),(R Z5960 u74 74),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,(R Z6699 u110 110),Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3506,Z6706,(R u1 Z9 1)⟩,⟨(R u79 Z742 79),(R Z4408 u26 26),Z7452,(R u79 Z742 79)⟩,⟨(R Z1812 u100 100),(R (R (R Z5339 u22 22) u26 26) u86 86),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2764,Z5980,Z2764,Z2764⟩⟩,⟨⟨(R u84 Z181 84),Z3697,(R Z6837 u118 118),(R u84 Z181 84)⟩,⟨Z1023,Z4720,(R Z7687 u118 118),Z1023⟩,⟨(R u104 Z2060 104),(R (R Z5417 u22 22) u86 86),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6124 u74 74),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z354,Z3864,Z6986,Z354⟩,⟨Z1344,(R (R Z4944 u22 22) u86 86),(R Z7840 u118 118),Z1344⟩,⟨(R Z2342 u110 110),(R Z5606 u96 96),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3151 127),Z6402,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z576,Z4132,(R Z7129 u74 74),Z576⟩,⟨Z1503,(R (R Z5104 u26 26) u96 96),Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z5784 u100 100),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),Z6558,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3572,(R Z6729 u118 118),(R u65 Z32 65)⟩,⟨(R u15 Z760 15),(R Z4476 u100 100),Z7585,(R u15 Z760 15)⟩,⟨Z1880,(R (R Z5359 u22 22) u86 86),Z1880,Z1880⟩,⟨(R u127 Z2837 127),Z6018,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3741,Z6860,(R u65 Z227 65)⟩,⟨(R Z1150 u24 24),(R (R Z4786 u22 22) u86 86),(R Z7719 u110 110),(R Z1150 u24 24)⟩,⟨Z2099,(R Z5464 u100 100),Z2099,Z2099⟩,⟨Z3013,(R (R Z6155 u74 74) u110 110),Z3013,Z3013⟩⟩,⟨⟨(R u104 Z397 104),Z3980,Z7010,(R u104 Z397 104)⟩,⟨Z1383,(R Z4980 u96 96),Z1383,Z1383⟩,⟨(R Z2370 u42 42),(R Z5663 u100 100),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3191,(R Z6444 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4259 u22 22) u26 26) u86 86),(R (R Z7161 u74 74) u118 118),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5153 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),Z5816,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R Z6588 u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3617,Z6773,(R (R Z87 u74 74) u82 82)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4572 u100 100),(R Z7629 u110 110),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1920,(R (R (R Z5377 u22 22) u86 86) u100 100),Z1920,Z1920⟩,⟨(R (R Z2885 u24 24) u40 40),Z6054,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z273 u22 22),Z3769,(R Z6891 u74 74),(R Z273 u22 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4854 u96 96),(R Z7746 u118 118),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2204,(R Z5520 u26 26),Z2204,Z2204⟩,⟨(R u127 Z3062 127),Z6250,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4028,(R Z7058 u74 74),(R u65 Z452 65)⟩,⟨Z1424,Z5027,Z1424,Z1424⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z5729 u96 96),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u63 Z3233 63),Z6482,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4290 u22 22) u86 86),(R Z7339 u110 110),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5183,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2652,Z5865,Z2652,Z2652⟩,⟨Z3394,Z6620,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3652,(R Z6816 u118 118),(R u65 Z126 65)⟩,⟨(R u84 Z951 84),Z4640,Z7651,(R u84 Z951 84)⟩,⟨Z1957,(R (R Z5395 u22 22) u86 86),Z1957,Z1957⟩,⟨Z2935,Z6090,Z2935,Z2935⟩⟩,⟨⟨(R u15 Z309 15),Z3828,Z6960,(R u15 Z309 15)⟩,⟨Z1282,Z4899,(R Z7794 u118 118),Z1282⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5553 u26 26),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u108 Z3109 108),Z6290,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u15 Z525 15),Z4086,(R Z7108 u74 74),(R u15 Z525 15)⟩,⟨Z1478,(R (R Z5075 u22 22) u86 86),Z1478,Z1478⟩,⟨(R u113 Z2526 113),(R Z5751 u96 96),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3255 127),Z6522,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z711,(R Z4332 u100 100),(R Z7394 u110 110),Z711⟩,⟨(R u106 Z1758 106),(R (R Z5321 u22 22) u86 86),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u49 Z2705 49),Z5931,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3458,Z6670,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R Z6711 u118 118),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),(R Z4430 u100 100),(R Z7464 u110 110),(R u79 Z746 79)⟩,⟨Z1817,(R (R Z5343 u22 22) u86 86),Z1817,Z1817⟩,⟨(R Z2776 u22 22),Z5992,(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R u1 Z195 1),Z3704,Z6842,(R u1 Z195 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z4732,(R Z7693 u110 110),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u104 Z2070 104),(R Z5427 u26 26),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u106 Z2997 106),(R Z6131 u74 74),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3875,Z6991,(R (R Z377 u24 24) u40 40)⟩,⟨Z1355,(R (R Z4949 u22 22) u86 86),(R Z7850 u110 110),Z1355⟩,⟨Z2347,Z5621,Z2347,Z2347⟩,⟨(R u127 Z3162 127),Z6412,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4156,(R Z7136 u74 74),(R Z588 u44 44)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5116 u96 96),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),Z5791,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3293 127),(R Z6563 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3579,(R Z6735 u74 74),(R u1 Z37 1)⟩,⟨(R u15 Z764 15),Z4500,Z7594,(R u15 Z764 15)⟩,⟨Z1894,(R (R (R (R Z5363 u22 22) u86 86) u96 96) u100 100),Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R Z6023 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3747,Z6871,(R u65 Z238 65)⟩,⟨(R u88 Z1156 88),(R (R Z4790 u22 22) u86 86),(R Z7727 u110 110),(R u88 Z1156 88)⟩,⟨(R Z2108 u42 42),Z5479,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3024 63),(R Z6160 u74 74),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3996 u26 26),Z7015,(R u1 Z408 1)⟩,⟨Z1390,Z4988,Z1390,Z1390⟩,⟨Z2401,(R (R Z5712 u96 96) u100 100),Z2401,Z2401⟩,⟨Z3196,Z6448,Z3196,Z3196⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4264 u22 22) u86 86),(R (R Z7169 u74 74) u110 110),(R u15 Z631 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5159,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2610 49),Z5828,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3345,(R Z6594 u118 118),Z3345,Z3345⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z6783,(R u1 Z91 1)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R Z4584 u100 100),Z7633,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1929,(R (R (R Z5381 u22 22) u86 86) u100 100),Z1929,Z1929⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6063,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨Z284,Z3793,(R Z6898 u74 74),Z284⟩,⟨Z1248,(R Z4858 u96 96),(R Z7765 u110 110),Z1248⟩,⟨(R u108 Z2217 108),(R (R Z5534 u26 26) u96 96),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3073,Z6260,Z3073,Z3073⟩⟩,⟨⟨(R Z480 u26 26),Z4040,(R Z7070 u74 74),(R Z480 u26 26)⟩,⟨(R u84 Z1435 84),Z5034,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5739 u96 96),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3238 63),(R Z6488 u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z677,(R (R Z4298 u22 22) u86 86),(R Z7351 u118 118),Z677⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5187,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2669 u20 20),Z5870,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3412,Z6626,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,Z6820,(R u65 Z130 65)⟩,⟨Z962,Z4680,Z7659,Z962⟩,⟨Z1989,(R (R Z5405 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u113 Z2947 113),(R Z6096 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3832,Z6970,(R u15 Z318 15)⟩,⟨Z1287,(R Z4910 u96 96),Z7805,Z1287⟩,⟨(R u108 (R Z2293 u100 100) 108),(R Z5558 u26 26),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u108 Z3114 108),Z6311,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4098,(R (R Z7114 u74 74) u110 110),(R u79 Z543 79)⟩,⟨Z1482,(R (R Z5079 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u113 Z2530 113),(R Z5757 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3259 127),Z6535,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z721 u110 110),Z4360,Z7423,(R Z721 u110 110)⟩,⟨Z1772,(R (R Z5326 u22 22) u86 86),Z1772,Z1772⟩,⟨(R u49 Z2713 49),Z5951,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3464,(R Z6691 u110 110),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3540,Z6719,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4440,(R Z7475 u110 110),(R u79 Z750 79)⟩,⟨Z1834,(R (R Z5348 u22 22) u86 86),Z1834,Z1834⟩,⟨Z2806,Z6000,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z206 1),Z3719,Z6847,(R u1 Z206 1)⟩,⟨(R Z1071 u86 86),(R Z4740 u96 96),(R Z7701 u110 110),(R Z1071 u86 86)⟩,⟨(R u104 (R Z2078 u100 100) 104),(R (R Z5454 u96 96) u100 100),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,⟨Z3004,(R Z6136 u74 74),Z3004,Z3004⟩⟩,⟨⟨(R u104 Z383 104),Z3880,Z6998,(R u104 Z383 104)⟩,⟨Z1366,(R Z4966 u26 26),Z1366,Z1366⟩,⟨Z2356,Z5630,Z2356,Z2356⟩,⟨(R u127 Z3166 127),Z6426,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4176,(R Z7144 u74 74),(R u108 Z600 108)⟩,⟨Z1536,(R Z5140 u96 96),Z1536,Z1536⟩,⟨(R u49 (R u18 Z2551 18) 49),Z5806,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R Z3316 u96 96),Z6568,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3595,(R Z6739 u74 74),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z768 15),(R Z4522 u96 96),Z7602,(R u15 Z768 15)⟩,⟨Z1900,(R (R (R Z5368 u22 22) u86 86) u96 96),Z1900,Z1900⟩,⟨Z2855,Z6028,Z2855,Z2855⟩⟩,⟨⟨Z251,Z3759,(R Z6880 u110 110),Z251⟩,⟨(R u88 Z1162 88),(R (R Z4796 u22 22) u86 86),Z7731,(R u88 Z1162 88)⟩,⟨Z2135,Z5504,Z2135,Z2135⟩,⟨(R u63 Z3035 63),(R (R Z6164 u74 74) u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4006 u96 96),Z7026,(R u1 Z421 1)⟩,⟨Z1400,(R Z5006 u96 96),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5719 u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3210,Z6455,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z645 79),(R (R (R Z4270 u22 22) u86 86) u96 96),Z7299,(R u79 Z645 79)⟩,⟨(R Z1627 u24 24),Z5163,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2624 113),Z5853,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3359,Z6600,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,Z6790,(R u1 Z102 1)⟩,⟨Z934,Z4604,(R Z7641 u118 118),Z934⟩,⟨Z1933,(R (R Z5386 u22 22) u86 86),Z1933,Z1933⟩,⟨(R u49 Z2917 49),Z6072,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z295,Z3800,Z6921,Z295⟩,⟨Z1262,Z4872,(R Z7772 u110 110),Z1262⟩,⟨Z2235,(R (R Z5539 u26 26) u96 96),Z2235,Z2235⟩,⟨(R Z3092 u44 44),Z6272,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4052,(R Z7081 u74 74),(R (R Z484 u26 26) u42 42)⟩,⟨Z1447,Z5047,Z1447,Z1447⟩,⟨(R u49 Z2511 49),(R Z5743 u96 96),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6496,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z686,(R (R Z4306 u22 22) u86 86),Z7361,Z686⟩,⟨(R Z1733 u42 42),Z5192,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R Z2673 u20 20),(R Z5883 u74 74),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3418,(R Z6659 u110 110),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z150,Z3668,(R Z6827 u118 118),Z150⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4692,(R Z7674 u110 110),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 Z2004 104),(R (R Z5409 u22 22) u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2956 113),(R Z6106 u74 74),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3848,Z6974,(R u79 Z335 79)⟩,⟨Z1327,Z4920,(R (R Z7813 u110 110) u118 118),Z1327⟩,⟨Z2304,(R Z5577 u26 26),Z2304,Z2304⟩,⟨Z3124,Z6326,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z551 79),Z4108,(R Z7118 u74 74),(R u79 Z551 79)⟩,⟨Z1492,(R (R Z5084 u22 22) u86 86),Z1492,Z1492⟩,⟨(R u113 Z2534 113),(R Z5762 u100 100),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),Z6540,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4376 u26 26),Z7433,(R u15 Z727 15)⟩,⟨Z1785,(R (R (R (R Z5330 u22 22) u26 26) u86 86) u100 100),Z1785,Z1785⟩,⟨(R u113 Z2738 113),(R Z5957 u74 74),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R (R Z6696 u110 110) u118 118),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3555,Z6723,(R u65 Z28 65)⟩,⟨(R u79 Z754 79),Z4458,Z7567,(R u79 Z754 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R (R Z5352 u22 22) u86 86) u96 96),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u63 Z2821 63),(R Z6013 u110 110),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3733,(R Z6854 u118 118),(R u1 Z213 1)⟩,⟨Z1129,(R Z4757 u96 96),(R Z7708 u110 110),Z1129⟩,⟨(R u104 (R Z2082 u100 100) 104),(R Z5460 u96 96),(R u104 (R Z2082 u100 100) 104),(R u104 (R Z2082 u100 100) 104)⟩,⟨(R u106 Z3008 106),(R Z6146 u74 74),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u88 Z391 88),Z3884,(R Z7005 u110 110),(R u88 Z391 88)⟩,⟨Z1375,(R Z4975 u26 26),Z1375,Z1375⟩,⟨Z2363,Z5648,Z2363,Z2363⟩,⟨Z3183,(R Z6436 u110 110),Z3183,Z3183⟩⟩,⟨⟨(R u108 Z611 108),(R (R Z4254 u22 22) u86 86),(R (R Z7150 u74 74) u118 118),(R u108 Z611 108)⟩,⟨(R Z1549 u96 96),(R Z5146 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R (R Z2593 u82 82) u118 118),Z5811,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3321,Z6579,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3613,(R Z6745 u74 74),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z789 79),(R Z4556 u100 100),Z7611,(R u79 Z789 79)⟩,⟨Z1911,(R (R (R Z5372 u22 22) u86 86) u96 96),Z1911,Z1911⟩,⟨(R Z2881 u24 24),Z6040,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z269,Z3763,(R Z6885 u74 74),Z269⟩,⟨Z1181,(R (R Z4815 u26 26) u96 96),(R Z7739 u118 118),Z1181⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5512 u26 26),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u127 Z3051 127),Z6236,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z446 65),Z4016,(R Z7034 u118 118),(R u65 Z446 65)⟩,⟨(R (R Z1415 u20 20) u26 26),(R Z5020 u100 100),(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5723 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R Z3226 u110 110),Z6464,(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4276 u22 22) u86 86) u100 100),Z7331,(R u79 Z656 79)⟩,⟨(R Z1631 u24 24),Z5178,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2635 113),Z5860,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,(R Z6614 u110 110),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z6809,(R u65 Z115 65)⟩,⟨(R (R Z941 u17 17) u20 20),Z4628,Z7646,(R (R Z941 u17 17) u20 20)⟩,⟨Z1943,(R (R Z5391 u22 22) u86 86),Z1943,Z1943⟩,⟨(R u49 Z2927 49),(R Z6085 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z299 u86 86),Z3817,Z6931,(R Z299 u86 86)⟩,⟨Z1268,Z4891,(R Z7785 u118 118),Z1268⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5547 u26 26) u100 100),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨(R Z3097 u44 44),Z6284,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),Z4076,(R (R Z7103 u74 74) u110 110),(R u15 Z517 15)⟩,⟨Z1464,Z5053,Z1464,Z1464⟩,⟨(R u49 Z2518 49),(R Z5747 u96 96),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z6517 u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R (R Z4312 u22 22) u86 86),Z7376,Z691⟩,⟨(R Z1737 u42 42),(R (R (R Z5316 u22 22) u86 86) u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u84 Z2691 84),Z5915,(R u84 Z2691 84),(R u84 Z2691 84)⟩,⟨Z3437,Z6664,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3683,Z6831,(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1013 84) 88),Z4708,(R (R Z7683 u110 110) u118 118),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R u104 Z2010 104),(R (R Z5413 u22 22) u86 86),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R Z2986 u42 42),(R Z6112 u74 74),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R Z6980 u118 118),(R u79 Z344 79)⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z4940 u22 22) u86 86),(R Z7817 u118 118),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2338,(R Z5599 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3128 63),Z6340,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,Z4120,(R (R Z7124 u74 74) u110 110),Z562⟩,⟨Z1496,(R Z5091 u96 96),Z1496,Z1496⟩,⟨(R u113 Z2538 113),(R Z5779 u100 100),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R Z6554 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4392 u26 26),Z7445,(R u15 Z735 15)⟩,⟨Z1789,(R (R (R Z5335 u22 22) u26 26) u86 86),Z1789,Z1789⟩,⟨(R u113 Z2745 113),Z5968,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z6700 u110 110),Z3496,Z3496⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37678 ok37678)
