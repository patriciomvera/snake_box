import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s17560 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 756690503600504860) (lf 57349) (lf 57349)) (node (lf 4362461225) (lf 122604673712136) (lf 4362461225) (lf 4362461225)) (node (lf 942187) (lf 1062977062656868412) (lf 942187) (lf 942187)) (lf 3260743)) (node (node (lf 85771571798154) (lf 9298239969427482083368) (lf 85771571798154) (lf 85771571798154)) (node (lf 1597507) (lf 1004413778987139114) (lf 1597507) (lf 1597507)) (lf 109412288176133265261412394) (lf 3473791)) (node (node (lf 14563877001) (lf 1116988373153087534) (lf 14563877001) (lf 14563877001)) (node (lf 100949364644899552838074382) (lf 1004423676336767044) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16712130791) (lf 14631329882)) (node (node (lf 1876137) (lf 1135039055815114816) (lf 1876137) (lf 1876137)) (node (lf 123709622493337) (lf 8707628891700623392780) (lf 123709622493337) (lf 123709622493337)) (lf 8658034753) (lf 1080980468466057232))) (node (node (node (lf 106662426919046) (lf 837755296893321244) (lf 106662426919046) (lf 106662426919046)) (node (lf 11289920813158002606098) (lf 1044957718224109576) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315726437) (lf 3490135)) (node (node (lf 18143082815497) (lf 1135007169977434156) (lf 18143082815497) (lf 18143082815497)) (node (lf 47834057990151) (lf 122608700391474) (lf 47834057990151) (lf 47834057990151)) (lf 16980484331) (lf 1116999920173121560)) (node (node (lf 1286173) (lf 9298167915131978907694) (lf 1286173) (lf 1286173)) (node (lf 15101206673) (lf 1004418179181199434) (lf 15101206673) (lf 15101206673)) (lf 136905775456473) (lf 6420151563962208682000)) (node (node (lf 3825541159) (lf 136354072559706) (lf 3825541159) (lf 3825541159)) (node (lf 9224371956933029675210) (lf 1062940778772758566) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326217) (lf 6715371531134182948888))) (node (node (node (lf 22541666230281) (lf 136349911810076) (lf 22541666230281) (lf 22541666230281)) (node (lf 66524816023593) (lf 936853735249412108) (lf 66524816023593) (lf 66524816023593)) (lf 7986798631) (lf 3228009)) (node (node (lf 5570453523) (lf 138546787123244) (lf 5570453523) (lf 5570453523)) (node (lf 14027415749) (lf 122609640030264) (lf 14027415749) (lf 14027415749)) (lf 1974385) (lf 13086752812)) (node (node (lf 1319055) (lf 9298276005921082507318) (lf 1319055) (lf 1319055)) (node (lf 119311307530437) (lf 1004423677276291154) (lf 119311307530437) (lf 119311307530437)) (lf 16846315707) (lf 9664036880)) (node (node (lf 102816082649227) (lf 1117010369560117334) (lf 102816082649227) (lf 102816082649227)) (node (lf 139103322218709) (lf 118753161838642) (lf 139103322218709) (lf 139103322218709)) (lf 3162407) (lf 9150368770466037219352))) (node (node (node (lf 9597722763) (lf 95668786282536) (lf 9597722763) (lf 9597722763)) (node (lf 68723570860077) (lf 1004413778718703654) (lf 68723570860077) (lf 68723570860077)) (lf 136905372803303) (lf 3309941)) (node (node (lf 5838675991) (lf 1008923970718318636) (lf 5838675991) (lf 5838675991)) (node (lf 15906611397) (lf 122609640030268) (lf 15906611397) (lf 15906611397)) (lf 1990771) (lf 13087719478)) (node (node (lf 4362346525) (lf 16643981376) (lf 4362346525) (lf 4362346525)) (node (lf 103367511432038939215052822) (lf 630578718649188360) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 115457138689183988937637950) (lf 116557896744976)) (node (node (lf 11068532865973856059404) (lf 9298167939321234718810) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 53332555800657) (lf 1044953867785797688) (lf 53332555800657) (lf 53332555800657)) (lf 3350935) (lf 136349643374616)))) (node (node (node (node (lf 548869) (lf 116558701887516) (lf 548869) (lf 548869)) (node (lf 7583834159) (lf 122604673794056) (lf 7583834159) (lf 7583834159)) (lf 1892581) (lf 3244363)) (node (node (lf 5301723147) (lf 927837185984806956) (lf 5301723147) (lf 5301723147)) (node (lf 680003) (lf 1004421475568648234) (lf 680003) (lf 680003)) (lf 16040943819) (lf 878285499884830736)) (node (node (lf 3959660571) (lf 131953073193006) (lf 3959660571) (lf 3959660571)) (node (lf 8781650092566125297806) (lf 1062972120760156228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577880247) (lf 16913031292)) (node (node (lf 88858040197222780681601030) (lf 123159127523406) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1008925627905638552) (lf 1062926485121597452) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162371) (lf 8855419019271705673744))) (node (node (node (lf 1105927) (lf 9150422815860589019164) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407757334) (lf 860280996711710732) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 7315693637) (lf 3408225)) (node (node (lf 5435957257) (lf 1008908577555300396) (lf 5435957257) (lf 5435957257)) (node (lf 963883583311200390) (lf 118760074313778) (lf 963883583311200390) (lf 963883583311200390)) (lf 1135039063399416036) (lf 107212853215260)) (node (node (lf 10478164982626875817996) (lf 12214337590) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 63228026216531) (lf 1044946177043005514) (lf 63228026216531) (lf 63228026216531)) (lf 136905708339416) (lf 702640709660016656)) (node (node (lf 57727112241161) (lf 138553498501216) (lf 57727112241161) (lf 57727112241161)) (node (lf 9224371956382669815962) (lf 8707908129171172032550) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293453) (lf 819738698689380376))) (node (node (node (lf 9740061028098951421958) (lf 1008922875233304604) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11511308769138242289688) (lf 1004421473555382284) (lf 11511308769138242289688) (lf 11511308769138242289688)) (lf 15638257863) (lf 3506539)) (node (node (lf 1253523) (lf 14630469676) (lf 1253523) (lf 1253523)) (node (lf 14832722117) (lf 120959097602104) (lf 14832722117) (lf 14832722117)) (lf 7584194665) (lf 123151745122339)) (node (node (lf 1269903) (lf 1080966172667019322) (lf 1269903) (lf 1269903)) (node (lf 14295916741) (lf 1004423677678944344) (lf 14295916741) (lf 14295916741)) (lf 8389615725) (lf 1080943082922672144)) (node (node (lf 128654538793098) (lf 1135026967092887642) (lf 128654538793098) (lf 128654538793098)) (node (lf 16980353181) (lf 111055640952888) (lf 16980353181) (lf 16980353181)) (lf 3162411) (lf 9150404799263056248856))) (node (node (node (lf 11476787339) (lf 819747495453573160) (lf 11476787339) (lf 11476787339)) (node (lf 68723839311901) (lf 1044940128051331110) (lf 68723839311901) (lf 68723839311901)) (lf 132506789388457) (lf 3449251)) (node (node (lf 12282175639) (lf 1117024657037197356) (lf 12282175639) (lf 12282175639)) (node (lf 1062970472298791108) (lf 122610311200828) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16577880275) (lf 1116999922454822970)) (node (node (lf 6509830169) (lf 1135020364117164096) (lf 6509830169) (lf 6509830169)) (node (lf 9076798002144061571222) (lf 882780298319167496) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2056383) (lf 1116971880478670864)) (node (node (lf 91277957943849737030778894) (lf 9298240000213807661152) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 106390194929471084095537184) (lf 1044942872669356092) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3506497) (lf 1117009266021957656)))) (node (node (node (node (lf 286739) (lf 1080949679992438812) (lf 286739) (lf 286739)) (node (lf 7583670313) (lf 909832137216704520) (lf 7583670313) (lf 7583670313)) (lf 1925351) (lf 3457359)) (node (node (lf 9731956871) (lf 1116988373152940076) (lf 9731956871) (lf 9731956871)) (node (lf 1728707) (lf 1044957720505810986) (lf 1728707) (lf 1728707)) (lf 1941613) (lf 13087408144)) (node (node (lf 10537361555) (lf 981901278676992046) (lf 10537361555) (lf 10537361555)) (node (lf 62128917192783) (lf 1004418178912763974) (lf 62128917192783) (lf 62128917192783)) (lf 2039929) (lf 1008926176385433690)) (node (node (lf 96218610196615) (lf 14363033686) (lf 96218610196615) (lf 96218610196615)) (node (lf 1117015867454554264) (lf 1044912086343712780) (lf 1117015867454554264) (lf 1117015867454554264)) (lf 3318163) (lf 9298239956233342550032))) (node (node (node (lf 4765048839) (lf 1008892084880932892) (lf 4765048839) (lf 4765048839)) (node (lf 1107989974220062870) (lf 122604942196748) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1908965) (lf 3514795)) (node (node (lf 720655664502898824) (lf 524332) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1663051) (lf 129757338239026) (lf 1663051) (lf 1663051)) (lf 7449960527) (lf 981891931620196380)) (node (node (lf 14832378013) (lf 1080963973643763766) (lf 14832378013) (lf 14832378013)) (node (lf 12470512453668770955282) (lf 1004418179583852624) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 8389615707) (lf 756683905188560912)) (node (node (lf 57728185999369) (lf 981901280824475726) (lf 57728185999369) (lf 57728185999369)) (node (lf 68725718605853) (lf 972870983906459690) (lf 68725718605853) (lf 68725718605853)) (lf 3490073) (lf 963853888912719896))) (node (node (node (lf 92919001391241) (lf 783718697226567720) (lf 92919001391241) (lf 92919001391241)) (node (lf 104466155389082) (lf 1062954524816015372) (lf 104466155389082) (lf 104466155389082)) (lf 1908841) (lf 3309933)) (node (node (lf 1745043) (lf 16912449580) (lf 1745043) (lf 1745043)) (node (lf 14832722061) (lf 129755190755384) (lf 14832722061) (lf 14832722061)) (lf 132507192107241) (lf 138551552344108)) (node (node (lf 1564823) (lf 9298140900131284402234) (lf 1564823) (lf 1564823)) (node (lf 14832804037) (lf 1062972122102333528) (lf 14832804037) (lf 14832804037)) (lf 8389501021) (lf 95667175669776)) (node (node (lf 3020251149) (lf 1117024663211278448) (lf 3020251149) (lf 3020251149)) (node (lf 778331) (lf 120952453562424) (lf 778331) (lf 778331)) (lf 3326259) (lf 1008889885857677336))) (node (node (node (lf 24740957921293) (lf 11274813480) (lf 24740957921293) (lf 24740957921293)) (node (lf 516155) (lf 105014769418282) (lf 516155) (lf 516155)) (lf 1080992019110461608) (lf 3219847)) (node (node (lf 12282159239) (lf 837765192497971246) (lf 12282159239) (lf 12282159239)) (node (lf 1695823) (lf 1004411581708681284) (lf 1695823) (lf 1695823)) (lf 1675407239156744292) (lf 119859854393408)) (node (node (lf 15100813469) (lf 138552693194816) (lf 15100813469) (lf 15100813469)) (node (lf 66526963769431) (lf 1044909887320424456) (lf 66526963769431) (lf 66526963769431)) (lf 1958111) (lf 123154966773776)) (node (node (lf 855780147877691534) (lf 122609640030271) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8302034753247350751392) (lf 1044946171204288572) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3195205) (lf 8265123213309972791320)))) (node (node (node (node (lf 1597575) (lf 954858788983521308) (lf 1597575) (lf 1597575)) (node (lf 4362412049) (lf 972882532000006152) (lf 4362412049) (lf 4362412049)) (lf 1925315) (lf 3227987)) (node (node (lf 11745222791) (lf 116560446799916) (lf 11745222791) (lf 11745222791)) (node (lf 1459221259480481796) (lf 14965735474) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13429788193594314407980) (lf 107212584615960)) (node (node (lf 12550627475) (lf 8265105211006091182126) (lf 12550627475) (lf 12550627475)) (node (lf 16174948559) (lf 1044943978019749958) (lf 16174948559) (lf 16174948559)) (lf 8121032793) (lf 1117024662070427760)) (node (node (lf 1035923583082487942) (lf 123159664394326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 51133398212635) (lf 8707908114877520871436) (lf 51133398212635) (lf 51133398212635)) (lf 3211529) (lf 8264843990133075312664))) (node (node (node (lf 13355835527) (lf 14228357148) (lf 13355835527) (lf 13355835527)) (node (lf 31339772715033) (lf 891817738975625228) (lf 31339772715033) (lf 31339772715033)) (lf 1892455) (lf 3309923)) (node (node (lf 936836693155233928) (lf 119852807749676) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 12175328519691862294538) (lf 122608700391480) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16175194287) (lf 107213658521640)) (node (node (lf 221207) (lf 136351656640566) (lf 221207) (lf 221207)) (node (lf 133605361361107) (lf 1044957723055947856) (lf 133605361361107) (lf 133605361361107)) (lf 16980599019) (lf 8855193839290336739344)) (node (node (lf 127554691580040) (lf 9150548944137946316878) (lf 127554691580040) (lf 127554691580040)) (node (lf 139103053766869) (lf 7969885246033140170794) (lf 139103053766869) (lf 139103053766869)) (lf 3359007) (lf 95667712540696))) (node (node (node (lf 1138699) (lf 11274649640) (lf 1138699) (lf 1138699)) (node (lf 35738222026797) (lf 105014500982822) (lf 35738222026797) (lf 35738222026797)) (lf 13282160193960349040680) (lf 3482023)) (node (node (lf 1745053) (lf 123159530176556) (lf 1745053) (lf 1745053)) (node (lf 14027366541) (lf 108864469516348) (lf 14027366541) (lf 14027366541)) (lf 132507124990184) (lf 981891932828155950)) (node (node (lf 8191210140627507527822) (lf 13825065024) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 65426915254343) (lf 1062977068226936936) (lf 65426915254343) (lf 65426915254343)) (lf 114852675792889672121417788) (lf 8855256889685120040976)) (node (node (lf 4094009357) (lf 8855446079352376918102) (lf 4094009357) (lf 4094009357)) (node (lf 1827035) (lf 972888576092618808) (lf 1827035) (lf 1827035)) (lf 3277113) (lf 117657945423896))) (node (node (node (lf 9887652997285959254020) (lf 1134999473396121640) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564855) (lf 882810541734133802) (lf 1564855) (lf 1564855)) (lf 1925227) (lf 3539325)) (node (node (lf 1253401) (lf 116559910010926) (lf 1253401) (lf 1253401)) (node (lf 43435743043599) (lf 1004417079266902084) (lf 43435743043599) (lf 43435743043599)) (lf 8121147479) (lf 138551552344128)) (node (node (lf 1008894837687255184) (lf 1008926169741606976) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 123709622509781) (lf 747674507984289804) (lf 123709622509781) (lf 123709622509781)) (lf 8658067553) (lf 8855364976076177129488)) (node (node (lf 3154485289) (lf 860278797419986952) (lf 3154485289) (lf 3154485289)) (node (lf 843877) (lf 1044953867785797692) (lf 843877) (lf 843877)) (lf 3342661) (lf 9150593950447406153752))))) (node (node (node (node (node (lf 90117) (lf 819740897712635932) (lf 90117) (lf 90117)) (node (lf 3154452497) (lf 105012487716872) (lf 3154452497) (lf 3154452497)) (node (lf 876611) (lf 8707836088069808390212) (lf 876611) (lf 876611)) (lf 3293511)) (node (node (lf 1171471) (lf 819750793317302316) (lf 1171471) (lf 1171471)) (node (lf 565315) (lf 936853737262678058) (lf 565315) (lf 565315)) (lf 16040960235) (lf 3506559)) (node (node (lf 972865490711134344) (lf 1135002771931004974) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 131405666967751) (lf 1044942878508122180) (lf 131405666967751) (lf 131405666967751)) (lf 16712130775) (lf 15033983072)) (node (node (lf 1867944) (lf 1135043453861691456) (lf 1867944) (lf 1867944)) (node (lf 136903762026649) (lf 76969840934924) (lf 136903762026649) (lf 136903762026649)) (lf 8657969249) (lf 1135023663994601488))) (node (node (node (lf 872488965) (lf 102265050841116) (lf 872488965) (lf 872488965)) (node (lf 11289920815357025861650) (lf 1062954524547579912) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 860261) (lf 3490139)) (node (node (lf 1140957193) (lf 102258876825644) (lf 1140957193) (lf 1140957193)) (node (lf 12027736546106338197510) (lf 122609103093810) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16175177957) (lf 107212853051420)) (node (node (lf 51131384569883) (lf 9298239972726016966702) (lf 51131384569883) (lf 51131384569883)) (node (lf 16174948497) (lf 972888583004946506) (lf 16174948497) (lf 16174948497)) (lf 136905708339416) (lf 6715299469142098378768)) (node (node (lf 2751782921) (lf 138553095848026) (lf 2751782921) (lf 2751782921)) (node (lf 8191345281055680184474) (lf 1044926379994873894) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3178765) (lf 756688304577249304))) (node (node (node (lf 9739988966106397196292) (lf 138548935098396) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 66524816023577) (lf 1004417075508805644) (lf 66524816023577) (lf 66524816023577)) (lf 6912794663) (lf 3260777)) (node (node (lf 1237139) (lf 13825065004) (lf 1237139) (lf 1237139)) (node (lf 14832771275) (lf 118753161895992) (lf 14832771275) (lf 14832771275)) (lf 7584211049) (lf 1597484)) (node (node (lf 1564833) (lf 12482773050) (lf 1564833) (lf 1564833)) (node (lf 14564368595) (lf 1044957723190165586) (lf 14564368595) (lf 14564368595)) (lf 16846250171) (lf 927820693310373904)) (node (node (lf 129205167055019) (lf 1008926177526284378) (lf 129205167055019) (lf 129205167055019)) (node (lf 16980386013) (lf 129749620326450) (lf 16980386013) (lf 16980386013)) (lf 3260711) (lf 819738699360550936))) (node (node (node (lf 10403029131) (lf 8264925063722461151272) (lf 10403029131) (lf 10403029131)) (node (lf 68723570860061) (lf 1004418176765280294) (lf 68723570860061) (lf 68723570860061)) (lf 132506789404841) (lf 3252619)) (node (node (lf 5838921751) (lf 1135024762163740716) (lf 5838921751) (lf 5838921751)) (node (lf 14832672909) (lf 118760074313788) (lf 14832672909) (lf 14832672909)) (lf 942163) (lf 1080971125167358006)) (node (node (lf 6509830173) (lf 16912449600) (lf 6509830173) (lf 6509830173)) (node (lf 119311441748167) (lf 7969624018563054534664) (lf 119311441748167) (lf 119311441748167)) (lf 2056439) (lf 981863889644290064)) (node (node (lf 1433647) (lf 9298239996915272777818) (lf 1433647) (lf 1433647)) (node (lf 70925010313305) (lf 1062968266563715128) (lf 70925010313305) (lf 70925010313305)) (lf 3375425) (lf 8265069170114444247064)))) (node (node (node (node (lf 155655) (lf 963856087935975452) (lf 155655) (lf 155655)) (node (lf 7583686673) (lf 882810539452432392) (lf 7583686673) (lf 7583686673)) (lf 1925349) (lf 3260747)) (node (node (lf 5301723143) (lf 116559909863468) (lf 5301723143) (lf 5301723143)) (node (lf 1614019) (lf 990896932791222314) (lf 1614019) (lf 1614019)) (lf 16040943787) (lf 878287698908119056)) (node (node (lf 6107144219) (lf 136351119769646) (lf 6107144219) (lf 6107144219)) (node (lf 8781650092566125265038) (lf 909835989198389318) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16577781975) (lf 1008919579315667022)) (node (node (lf 88859811084653856798556166) (lf 131955220676686) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 9150593986187843240088) (lf 882782497342455820) (lf 9150593986187843240088) (lf 9150593986187843240088)) (lf 3187075) (lf 8855446040869469945872))) (node (node (node (lf 1006706695) (lf 9297996768450533867548) (lf 1006706695) (lf 1006706695)) (node (lf 104465886920854) (lf 1004396184787566604) (lf 104465886920854) (lf 104465886920854)) (lf 827461) (lf 3440993)) (node (node (lf 114908697043081) (lf 1080966172666970156) (lf 114908697043081) (lf 114908697043081)) (node (lf 1035941177349128326) (lf 122610042732594) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1957999) (lf 13087506460)) (node (node (lf 10478164998020239958042) (lf 116560446881846) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 50033618214931) (lf 1044957722653294666) (lf 50033618214931) (lf 50033618214931)) (lf 16712007896) (lf 702640711002193936)) (node (node (lf 3825541129) (lf 136355548954736) (lf 3825541129) (lf 3825541129)) (node (lf 1810525) (lf 93462515351594) (lf 1810525) (lf 1810525)) (lf 3326221) (lf 83567179038744))) (node (node (node (lf 9740061028098951421956) (lf 1135023664799907868) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33539064487979) (lf 1004423672578670604) (lf 33539064487979) (lf 33539064487979)) (lf 15638257831) (lf 3178861)) (node (node (lf 14295441555) (lf 15033172012) (lf 14295441555) (lf 14295441555)) (node (lf 15906463941) (lf 122610311200824) (lf 15906463941) (lf 15906463941)) (lf 7584194641) (lf 123151745310764)) (node (node (lf 1564827) (lf 1116994970222854202) (lf 1564827) (lf 1564827)) (node (lf 121510599237829) (lf 1044953873624399960) (lf 121510599237829) (lf 121510599237829)) (lf 8389615677) (lf 1116971880478507024)) (node (node (lf 128655344099466) (lf 1080987070099226720) (lf 128655344099466) (lf 128655344099466)) (node (lf 9298167940976811344028) (lf 114354578489400) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3522861) (lf 9297978751853001097240))) (node (node (node (lf 11476885643) (lf 8855256902879259574312) (lf 11476885643) (lf 11476885643)) (node (lf 68723570745373) (lf 1044957720237375526) (lf 68723570745373) (lf 68723570745373)) (lf 136904835899561) (lf 3506553)) (node (node (lf 14429659287) (lf 1135039055815114796) (lf 14429659287) (lf 14429659287)) (node (lf 990906280788394124) (lf 127558314950716) (lf 990906280788394124) (lf 990906280788394124)) (lf 16846315731) (lf 1597504)) (node (node (lf 6509830161) (lf 119860995244096) (lf 6509830161) (lf 6509830161)) (node (lf 9076798002144061472918) (lf 909801896486043656) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023663) (lf 1134986279256588304)) (node (node (lf 96218744414351) (lf 9298276037806919712880) (lf 96218744414351) (lf 96218744414351)) (node (lf 106390194929471084095471648) (lf 1062957271447273532) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3522881) (lf 1135023664531472408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116978477548273692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4362444817) (lf 1004413776705437704) (lf 4362444817) (lf 4362444817)) (lf 1990887) (lf 3490127)) (node (node (lf 11745239183) (lf 1135002771930857516) (lf 11745239183) (lf 11745239183)) (node (lf 1613893) (lf 1062954526829281322) (lf 1613893) (lf 1613893)) (lf 68727060930605) (lf 1008913528579162128)) (node (node (lf 10537361547) (lf 1008922876441264174) (lf 10537361547) (lf 10537361547)) (node (lf 53331750412305) (lf 972886383981690950) (lf 53331750412305) (lf 53331750412305)) (lf 8121147497) (lf 1117012567442522202)) (node (node (lf 127005338443943) (lf 14631469146) (lf 127005338443943) (lf 127005338443943)) (node (lf 51133398278219) (lf 1062926485121630220) (lf 51133398278219) (lf 51133398278219)) (lf 3326211) (lf 6715317487938654404632))) (node (node (node (lf 11208302727) (lf 1080949679992602652) (lf 11208302727) (lf 11208302727)) (node (lf 35737953558569) (lf 122604942229516) (lf 35737953558569) (lf 35737953558569)) (lf 15906676933) (lf 3539297)) (node (node (lf 7674566190327676371080) (lf 113254932676652) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 58829979639883) (lf 12818284600) (lf 58829979639883) (lf 58829979639883)) (lf 16175194347) (lf 1008913529384468508)) (node (node (lf 14832345229) (lf 1116992771199598646) (lf 14832345229) (lf 14832345229)) (node (lf 120410953392339) (lf 1004421478118785104) (lf 120410953392339) (lf 120410953392339)) (lf 8389615675) (lf 6420223621556246741008)) (node (node (lf 11342766217) (lf 1008922878588747854) (lf 11342766217) (lf 11342766217)) (node (lf 68725987057693) (lf 990885382684377130) (lf 68725987057693) (lf 68725987057693)) (lf 3391773) (lf 1080947480969183256))) (node (node (node (lf 83572548509830) (lf 819747494782402600) (lf 83572548509830) (lf 83572548509830)) (node (lf 137451705688234) (lf 1062972117002059788) (lf 137451705688234) (lf 137451705688234)) (lf 66528037642343) (lf 3342701)) (node (node (lf 1286297) (lf 1008919572671741996) (lf 1286297) (lf 1286297)) (node (lf 15906463885) (lf 129757338239032) (lf 15906463885) (lf 15906463885)) (lf 132507192074449) (lf 878301994572759086)) (node (node (lf 1826967) (lf 9298167921729048674362) (lf 1826967) (lf 1826967)) (node (lf 990910679573217476) (lf 1044957723861254236) (lf 990910679573217476) (lf 990910679573217476)) (lf 8389500989) (lf 8855220860888101011472)) (node (node (lf 7315234859) (lf 1135039061720793200) (lf 7315234859) (lf 7315234859)) (node (lf 778327) (lf 127550328635448) (lf 778327) (lf 778327)) (lf 3359031) (lf 1080947480969347096))) (node (node (node (lf 9887580933094851559428) (lf 1008898681950699560) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 516151) (lf 122606955462698) (lf 516151) (lf 516151)) (lf 1117020816129425576) (lf 3375485)) (node (node (lf 14429642887) (lf 8264979110216524578862) (lf 14429642887) (lf 14429642887)) (node (lf 44535523139655) (lf 909834889686761540) (lf 44535523139655) (lf 44535523139655)) (lf 204517216764004) (lf 123158389325888)) (node (node (lf 10805780625) (lf 1008923970718318656) (lf 10805780625) (lf 10805780625)) (node (lf 53332287348761) (lf 1062924286098341896) (lf 53332287348761) (lf 53332287348761)) (lf 1958079) (lf 131951059927056)) (node (node (lf 1071961176664260774) (lf 118760074371160) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1013431976714764448) (lf 972891874627551292) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3227973) (lf 9150566928849641881624)))) (node (node (node (node (lf 1204363) (lf 819740898383806492) (lf 1204363) (lf 1204363)) (node (lf 7583834153) (lf 1004421473286946824) (lf 7583834153) (lf 7583834153)) (lf 1990851) (lf 3277139)) (node (node (lf 13892968591) (lf 1008906378532012076) (lf 13892968591) (lf 13892968591)) (node (lf 1459221259480481796) (lf 12818284594) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13429788191944845590572) (lf 878301993096364056)) (node (node (lf 12550627467) (lf 9150548926545760272430) (lf 12550627467) (lf 12550627467)) (node (lf 14027448465) (lf 1044957722384859206) (lf 14027448465) (lf 14027448465)) (lf 8121032761) (lf 1135039060579942512)) (node (node (lf 1035927981128999046) (lf 131955757547606) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 50033349713947) (lf 91263492096038) (lf 50033349713947) (lf 50033349713947)) (lf 3227913) (lf 9150287705672744402968))) (node (node (node (lf 13356032135) (lf 119857237147676) (lf 13356032135) (lf 13356032135)) (node (lf 66524279136297) (lf 1004411577950584844) (lf 66524279136297) (lf 66524279136297)) (lf 7047274567) (lf 3342691)) (node (node (lf 936836693155217544) (lf 123151745286188) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 14698537163) (lf 108864469516344) (lf 14698537163) (lf 14698537163)) (lf 16040943791) (lf 13087604776)) (node (node (lf 86441664369572614215221262) (lf 1117009268035223606) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 133605092909203) (lf 1062963874087403600) (lf 133605092909203) (lf 133605092909203)) (lf 16980599003) (lf 783705503087034384)) (node (node (lf 1400875) (lf 9150593980134220103758) (lf 1400875) (lf 1400875)) (node (lf 121510733455517) (lf 7969903260431649685546) (lf 121510733455517) (lf 121510733455517)) (lf 3440927) (lf 7895990173451506008088))) (node (node (node (lf 2885787659) (lf 1080956277062205480) (lf 2885787659) (lf 2885787659)) (node (lf 35738222026781) (lf 105014501015590) (lf 35738222026781) (lf 35738222026781)) (lf 13282196222757368004648) (lf 3178869)) (node (node (lf 116558702772370) (lf 131955623329836) (lf 116558702772370) (lf 116558702772370)) (node (lf 15906611409) (lf 122608834625596) (lf 15906611409) (lf 15906611409)) (lf 132507124990160) (lf 1008913530592428078)) (node (node (lf 1318945) (lf 1736768) (lf 1318945) (lf 1318945)) (node (lf 48934106488855) (lf 1062977062656868447) (lf 48934106488855) (lf 48934106488855)) (lf 139105000063196) (lf 9150404794865009737744)) (node (node (lf 7315365933) (lf 9298167937122211463254) (lf 7315365933) (lf 7315365933)) (node (lf 1827031) (lf 1044949469739221048) (lf 1827031) (lf 1827031)) (lf 3326265) (lf 119856968712216))) (node (node (node (lf 9887652997286160605188) (lf 131952670539816) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1564847) (lf 1004410480452206634) (lf 1564847) (lf 1564847)) (lf 7315742795) (lf 3359103)) (node (node (lf 48932092846089) (lf 981880382318706734) (lf 48932092846089) (lf 48932092846089)) (node (lf 61028197523471) (lf 1004418178778546244) (lf 61028197523471) (lf 61028197523471)) (lf 8121147447) (lf 13826023502)) (node (node (lf 319523) (lf 1135026961187029056) (lf 319523) (lf 319523)) (node (lf 136903762043093) (lf 765688906225369100) (lf 136903762043093) (lf 136903762043093)) (lf 8658067521) (lf 9150512881256066826256)) (node (node (lf 4362461229) (lf 1004393985495842824) (lf 4362461229) (lf 4362461229)) (node (lf 876645) (lf 1062968266563715132) (lf 876645) (lf 876645)) (lf 3162439) (lf 9298167903037351002136))))) (node (node (node (node (node (lf 155653) (lf 85766202294300) (lf 155653) (lf 155653)) (node (lf 7583686697) (lf 122604673761288) (lf 7583686697) (lf 7583686697)) (node (lf 876579) (lf 8707908156658962727000) (lf 876579) (lf 876579)) (lf 3162443)) (node (node (lf 3154255887) (lf 95661806960684) (lf 3154255887) (lf 3154255887)) (node (lf 581699) (lf 1004418177033715754) (lf 581699) (lf 581699)) (lf 15906726091) (lf 3539327)) (node (node (lf 1269787) (lf 14228504622) (lf 1269787) (lf 1269787)) (node (lf 8781650092566125297862) (lf 1044957722250641476) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16712130743) (lf 16107724912)) (node (node (lf 1368103) (lf 14228766798) (lf 1368103) (lf 1368103)) (node (lf 136904298930329) (lf 936825693676175372) (lf 136904298930329) (lf 136904298930329)) (lf 8657969217) (lf 8265105194513416765456))) (node (node (node (lf 4630585349) (lf 8264979100320919928860) (lf 4630585349) (lf 4630585349)) (node (lf 31339772796967) (lf 860278797688422412) (lf 31339772796967) (lf 31339772796967)) (lf 7047258181) (lf 3318163)) (node (node (lf 44531361882121) (lf 12482723884) (lf 44531361882121) (lf 44531361882121)) (node (lf 12027736550504384708614) (lf 122609505796146) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 16980517101) (lf 878301993364799516)) (node (node (lf 51129505521677) (lf 837769590544482358) (lf 51129505521677) (lf 51129505521677)) (node (lf 132506252353681) (lf 1004421477716131914) (lf 132506252353681) (lf 132506252353681)) (lf 16712122600) (lf 684626312492679184)) (node (node (lf 7046766631) (lf 131956428636256) (lf 7046766631) (lf 7046766631)) (node (lf 9224371956933029675162) (lf 1062940778772791334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3195149) (lf 9150341748868272947224))) (node (node (node (lf 9740061023700435124228) (lf 9150512887853136592924) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524279021593) (lf 1004418175020449804) (lf 66524279021593) (lf 66524279021593)) (lf 16040927463) (lf 3309929)) (node (node (lf 1269907) (lf 1736748) (lf 1269907) (lf 1269907)) (node (lf 15906513099) (lf 118760074313784) (lf 15906513099) (lf 15906513099)) (lf 70926084186217) (lf 14228676652)) (node (node (lf 1826977) (lf 116560715317306) (lf 1826977) (lf 1826977)) (node (lf 121510330785989) (lf 1062972121699680338) (lf 121510330785989) (lf 121510330785989)) (lf 16846119099) (lf 963849490866208784)) (node (node (lf 102266259726474) (lf 1080983771564343386) (lf 102266259726474) (lf 102266259726474)) (node (lf 15101304989) (lf 107756703416376) (lf 15101304989) (lf 15101304989)) (lf 3309863) (lf 100065759117336))) (node (node (node (lf 11476770955) (lf 8855220874082240544808) (lf 11476770955) (lf 11476770955)) (node (lf 35738221912093) (lf 1004421475300212774) (lf 35738221912093) (lf 35738221912093)) (lf 136904835915945) (lf 3375481)) (node (node (lf 10268893331) (lf 1080987063388209196) (lf 10268893331) (lf 10268893331)) (node (lf 15906414733) (lf 122610042732604) (lf 15906414733) (lf 15906414733)) (lf 942131) (lf 1116999922186387510)) (node (node (lf 2214797329) (lf 116562057609280) (lf 2214797329) (lf 2214797329)) (node (lf 9076798002144061571270) (lf 747672308692598792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056431) (lf 1008885487811166224)) (node (node (lf 3154468903) (lf 9298276025712291807322) (lf 3154468903) (lf 3154468903)) (node (lf 53332555800609) (lf 1062977062656868408) (lf 53332555800609) (lf 53332555800609)) (lf 3408193) (lf 9150512885654113337368)))) (node (node (node (node (lf 155659) (lf 981870486713892892) (lf 155659) (lf 155659)) (node (lf 4362444841) (lf 891817738707189768) (lf 4362444841) (lf 4362444841)) (lf 1990885) (lf 3293515)) (node (node (lf 5301985295) (lf 1008901980485435436) (lf 5301985295) (lf 5301985295)) (node (lf 1630403) (lf 1004423674591936554) (lf 1630403) (lf 1630403)) (lf 16846250155) (lf 107212047745040)) (node (node (lf 6107127827) (lf 138550143057966) (lf 6107127827) (lf 6107127827)) (node (lf 8781650092016033906830) (lf 1004413780866187334) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577781943) (lf 131955624009840)) (node (node (lf 88859811120682653817520134) (lf 136353267253326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1117012018962530456) (lf 891789696731414540) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3219847) (lf 9150593946049359642640))) (node (node (node (lf 2617319431) (lf 10469507100) (lf 2617319431) (lf 2617319431)) (node (lf 135252682399910) (lf 122604942147596) (lf 135252682399910) (lf 135252682399910)) (lf 15906709733) (lf 3473761)) (node (node (lf 114909770817677) (lf 1116994970222805036) (lf 114909770817677) (lf 114909770817677)) (node (lf 1035945575395639430) (lf 122610311200818) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584211023) (lf 927848736091652124)) (node (node (lf 85837127663781805736280076) (lf 981884780365217846) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12470512453668972421186) (lf 1062960575552520266) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2056315) (lf 8855139796094808195088)) (node (node (lf 7046897705) (lf 138554572243056) (lf 7046897705) (lf 7046897705)) (node (lf 68725987057755) (lf 972870983906426922) (lf 68725987057755) (lf 68725987057755)) (lf 3375385) (lf 10200907800))) (node (node (node (lf 92918464454791) (lf 9298167905236374257692) (lf 92918464454791) (lf 92918464454791)) (node (lf 67623924949035) (lf 1044940126306500620) (lf 67623924949035) (lf 67623924949035)) (lf 16040911015) (lf 3195245)) (node (node (lf 1286291) (lf 16107044908) (lf 1286291) (lf 1286291)) (node (lf 13624713357) (lf 127556167467064) (lf 13624713357) (lf 13624713357)) (lf 7584161873) (lf 123158389325868)) (node (node (lf 1826971) (lf 1135009369000771642) (lf 1826971) (lf 1826971)) (node (lf 14832836821) (lf 1044957723592818776) (lf 14832836821) (lf 14832836821)) (lf 68727731888189) (lf 6862972500923845558288)) (node (node (lf 1053944579064422538) (lf 1117015867118256224) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 1826911) (lf 115454224334904) (lf 1826911) (lf 1826911)) (lf 3359023) (lf 10201071640))) (node (node (node (lf 13624500363) (lf 9150404808059149271080) (lf 13624500363) (lf 13624500363)) (node (lf 1564735) (lf 1062954526560845862) (lf 1564735) (lf 1564735)) (lf 136905372803241) (lf 3539321)) (node (node (lf 12282159251) (lf 1135043453861691436) (lf 12282159251) (lf 12282159251)) (node (lf 1062970471896088716) (lf 129757338239036) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 137455464243410) (lf 14228676672)) (node (node (lf 6510092321) (lf 123159530176576) (lf 6510092321) (lf 6510092321)) (node (lf 9076798001593970114710) (lf 936823494652919816) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2023647) (lf 113259361976336)) (node (node (lf 131403384971431) (lf 122608700391487) (lf 131403384971431) (lf 131403384971431)) (node (lf 106390194929471083827036192) (lf 972886377069330492) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3547567) (lf 8855401009271242670104)))) (node (node (node (node (lf 1138823) (lf 783712101364776988) (lf 1138823) (lf 1138823)) (node (lf 7583834157) (lf 936853734980976648) (lf 7583834157) (lf 7583834157)) (lf 1892547) (lf 3539279)) (node (node (lf 13892722831) (lf 100059853537324) (lf 13892722831) (lf 13892722831)) (node (lf 178127595151426) (lf 1062972119015325738) (lf 178127595151426) (lf 178127595151426)) (lf 13429788193594314408036) (lf 1080971122617221136)) (node (node (lf 12550643867) (lf 1135023666007867438) (lf 12550643867) (lf 12550643867)) (node (lf 62127843434513) (lf 1004421477447696454) (lf 62127843434513) (lf 62127843434513)) (lf 8121147449) (lf 1080987068958376032)) (node (node (lf 819750800968704134) (lf 15034122336) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 51133398278171) (lf 7969930265536739541004) (lf 51133398278171) (lf 51133398278171)) (lf 3350935) (lf 702645109048705048))) (node (node (node (lf 13355786375) (lf 1116978477548437532) (lf 13355786375) (lf 13355786375)) (node (lf 35737953558553) (lf 882810539720867852) (lf 35737953558553) (lf 35737953558553)) (lf 1941733) (lf 3162467)) (node (node (lf 936828446616682632) (lf 14227603500) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 50033081278475) (lf 14965768248) (lf 50033081278475) (lf 50033081278475)) (lf 16175194343) (lf 1116999920441557020)) (node (node (lf 990879889489084556) (lf 1135007169977516086) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 133605092925651) (lf 1004423677142073424) (lf 133605092925651) (lf 133605092925651)) (lf 8255266907) (lf 756683906530738192)) (node (node (lf 15637749927) (lf 1117009269645836366) (lf 15637749927) (lf 15637749927)) (node (lf 15101305051) (lf 1044928579018129450) (lf 15101305051) (lf 15101305051)) (lf 3490077) (lf 1116976278525018136))) (node (node (node (lf 92369178402950) (lf 837761893560320040) (lf 92369178402950) (lf 92369178402950)) (node (lf 137451705688218) (lf 860280998456541222) (lf 137451705688218) (lf 137451705688218)) (lf 66528037642281) (lf 3285391)) (node (node (lf 14295474329) (lf 117661971955756) (lf 14295474329) (lf 14295474329)) (node (lf 14832771269) (lf 107764957872188) (lf 14832771269) (lf 14832771269)) (lf 132507057856721) (lf 107214061174830)) (node (node (lf 1564815) (lf 9298239979323086733370) (lf 1564815) (lf 1564815)) (node (lf 1761367) (lf 1062972122370768988) (lf 1761367) (lf 1761367)) (lf 8389369917) (lf 819734301314039824)) (node (node (lf 33538124898317) (lf 8265123247394833252438) (lf 33538124898317) (lf 33538124898317)) (node (lf 778319) (lf 129749620326456) (lf 778319) (lf 778319)) (lf 3424567) (lf 1116976278525181976))) (node (node (node (lf 9887652990688889487364) (lf 1080956277062369320) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 516143) (lf 105014769451050) (lf 516143) (lf 516143)) (lf 1117024664621465768) (lf 3391869)) (node (node (lf 14429905047) (lf 9297996778346138517550) (lf 14429905047) (lf 14429905047)) (node (lf 61028331806791) (lf 1004413780731969604) (lf 61028331806791) (lf 61028331806791)) (lf 204517485199460) (lf 131954482479168)) (node (node (lf 15100813465) (lf 1117010363385823296) (lf 15100813465) (lf 15100813465)) (node (lf 66526426882073) (lf 1062924286098374664) (lf 66526426882073) (lf 66526426882073)) (lf 1126035162746568894) (lf 136349106503696)) (node (node (lf 1071961176664260750) (lf 860264503768612872) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1013431976714698912) (lf 1044949469739221052) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3260741) (lf 9298140881439586730008)))) (node (node (node (node (lf 1597579) (lf 9150404801462079504412) (lf 1597579) (lf 1597579)) (node (lf 7583637521) (lf 1004423672310235144) (lf 7583637521) (lf 7583637521)) (lf 1089999768121016514) (lf 3359063)) (node (node (lf 1187857) (lf 1080963973643681836) (lf 1187857) (lf 1187857)) (node (lf 1459221259480481796) (lf 14965768242) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 13429788193594314358828) (lf 107212584779800)) (node (node (lf 14698111115) (lf 8265123225404600696878) (lf 14698111115) (lf 14698111115)) (node (lf 132505178595473) (lf 1062958376529264710) (lf 132505178595473) (lf 132505178595473)) (lf 8120901689) (lf 1135043453861691459)) (node (node (lf 1035927981531652230) (lf 136353804124246) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 67626072629275) (lf 909818389160460326) (lf 67626072629275) (lf 67626072629275)) (lf 3260681) (lf 9297861658262689251352))) (node (node (node (lf 7305658333200028598407) (lf 123155772080156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279136281) (lf 909832137485139980) (lf 66524279136281) (lf 66524279136281)) (lf 7047274535) (lf 3178857)) (node (node (lf 5570224147) (lf 131948912050220) (lf 5570224147) (lf 5570224147)) (node (lf 14698504331) (lf 122609103093816) (lf 14698504331) (lf 14698504331)) (lf 16040911023) (lf 1080971124227833896)) (node (node (lf 1319067) (lf 9150566945342316298294) (lf 1319067) (lf 1319067)) (node (lf 8043744303020015894674) (lf 1062972121565462608) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16980598971) (lf 819734300642869264)) (node (node (lf 32438747504683) (lf 9150666037728258162766) (lf 32438747504683) (lf 32438747504683)) (node (lf 14832853149) (lf 7969930282029413957674) (lf 14832853149) (lf 14832853149)) (lf 3490079) (lf 8264925054926368129048))) (node (node (node (lf 5033271307) (lf 1116985074618040360) (lf 5033271307) (lf 5033271307)) (node (lf 68723839311931) (lf 122606687060006) (lf 68723839311931) (lf 68723839311931)) (lf 13282196226605860044840) (lf 3195253)) (node (node (lf 1237015) (lf 136353669906476) (lf 1237015) (lf 1237015)) (node (lf 14832771213) (lf 122609103093820) (lf 14832771213) (lf 14832771213)) (lf 132507124957392) (lf 1080971124630487086)) (node (node (lf 2214830105) (lf 15033172032) (lf 2214830105) (lf 2214830105)) (node (lf 47834326425623) (lf 1062977070374420584) (lf 47834326425623) (lf 47834326425623)) (lf 16980590828) (lf 837748699823554576)) (node (node (lf 7315234829) (lf 9150666042126304673878) (lf 7315234829) (lf 7315234829)) (node (lf 1827023) (lf 1062963868517138488) (lf 1827023) (lf 1827023)) (lf 3359035) (lf 123155503644696))) (node (node (node (lf 9731940491) (lf 1080980470076669992) (lf 9731940491) (lf 9731940491)) (node (lf 4362575929) (lf 891817740988891178) (lf 4362575929) (lf 4362575929)) (lf 7315742763) (lf 3383707)) (node (node (lf 10330573028833030774806) (lf 1008901980485582894) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 100949364644900102929465358) (lf 1004421477313478724) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 7986667575) (lf 1736899)) (node (node (lf 352291) (lf 1117015860944044096) (lf 352291) (lf 352291)) (node (lf 119311441764505) (lf 765688906493804556) (lf 119311441764505) (lf 119311441764505)) (lf 8658034801) (lf 981901276663726096)) (node (node (lf 3154485265) (lf 860280996443275272) (lf 3154485265) (lf 3154485265)) (node (lf 876647) (lf 1044956066809086012) (lf 876647) (lf 876647)) (lf 3211591) (lf 9150666008041444212760))))) (node (node (node (node (node (lf 286725) (lf 10469343260) (lf 286725) (lf 286725)) (node (lf 4362461201) (lf 105012487749640) (lf 4362461201) (lf 4362461201)) (lf 106994141370981130044981282) (lf 3195211)) (node (node (lf 5301739535) (lf 11677319212) (lf 5301739535) (lf 5301739535)) (node (lf 614467) (lf 972882534281707562) (lf 614467) (lf 614467)) (lf 15906726059) (lf 1597475)) (node (node (lf 1946378259) (lf 123156980039726) (lf 1946378259) (lf 1946378259)) (node (lf 8191291231262545068174) (lf 1062957277017636932) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577880279) (lf 16644595832)) (node (node (lf 56628540203047) (lf 119860592590926) (lf 56628540203047) (lf 56628540203047)) (node (lf 1117015867454570708) (lf 972854491232010252) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 8657838145) (lf 9150548910053085855760))) (node (node (node (lf 4630618117) (lf 8855274910680699322396) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730989123407855638) (lf 1004393985764278284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 893029) (lf 3375457)) (node (node (lf 5435957261) (lf 116560715268140) (lf 5435957261) (lf 5435957261)) (node (lf 1035945575865442498) (lf 122609640030258) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 16980484325) (lf 878304192388087836)) (node (node (lf 51131384569869) (lf 9297996782744185028662) (lf 51131384569869) (lf 51131384569869)) (node (lf 1728595) (lf 1004423676739420234) (lf 1728595) (lf 1728595)) (lf 16712122584) (lf 9150269686876188377104)) (node (node (lf 57728185999399) (lf 136354475212896) (lf 57728185999399) (lf 57728185999399)) (node (lf 9224371956933029609626) (lf 7969885243834116915238) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3244301) (lf 783709901133545496))) (node (node (node (lf 9740061028098481635332) (lf 981901277469032476) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 11511056563710617518104) (lf 972882532268441612) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 16577798375) (lf 3342697)) (node (node (lf 1728659) (lf 14362001452) (lf 1728659) (lf 1728659)) (node (lf 14027415693) (lf 122610042732600) (lf 14027415693) (lf 14027415693)) (lf 62129722695761) (lf 117660831105068)) (node (node (lf 1269911) (lf 1008908577555349562) (lf 1269911) (lf 1269911)) (node (lf 14832804051) (lf 990910678095855704) (lf 14832804051) (lf 14832804051)) (lf 2072701) (lf 1008885487811002384)) (node (node (lf 128655344124075) (lf 1117012568583372890) (lf 128655344124075) (lf 128655344124075)) (node (lf 16980353237) (lf 108856349261880) (lf 16980353237) (lf 16980353237)) (lf 3326247) (lf 8855256894083166552088))) (node (node (node (lf 13624254603) (lf 9297942731852075089960) (lf 13624254603) (lf 13624254603)) (node (lf 68723839311917) (lf 1004423674323501094) (lf 68723839311917) (lf 68723839311917)) (lf 136905372803301) (lf 3424633)) (node (node (lf 10268893319) (lf 1135030259721961516) (lf 10268893319) (lf 10268893319)) (node (lf 15906611341) (lf 120959097602108) (lf 15906611341) (lf 15906611341)) (lf 7718199347) (lf 927848738104918074)) (node (node (lf 4362346521) (lf 1008919572671742016) (lf 4362346521) (lf 4362346521)) (node (lf 8191327264458147414166) (lf 74770817679368) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2056415) (lf 1080943082922835984)) (node (node (lf 3154436111) (lf 9150666047623862812768) (lf 3154436111) (lf 3154436111)) (node (lf 53332555735073) (lf 972885277557686332) (lf 53332555735073) (lf 53332555735073)) (lf 3440961) (lf 1008922874964869144)))) (node (node (node (node (lf 286731) (lf 1008892084880769052) (lf 286731) (lf 286731)) (node (lf 3020234769) (lf 1004411577682149384) (lf 3020234769) (lf 3020234769)) (lf 1876163) (lf 3359055)) (node (node (lf 9731956875) (lf 1080959575597105196) (lf 9731956875) (lf 9731956875)) (node (lf 1663171) (lf 1044940128319766570) (lf 1663171) (lf 1663171)) (lf 15772246187) (lf 107212047908880)) (node (node (lf 6107389979) (lf 8265069182209072152622) (lf 6107389979) (lf 6107389979)) (node (lf 1712209) (lf 936857586962661446) (lf 1712209) (lf 1712209)) (lf 16577650871) (lf 136353669906467)) (node (node (lf 100617059377319) (lf 138552290541646) (lf 100617059377319) (lf 100617059377319)) (node (lf 1117015867454570648) (lf 972854491232043020) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3285391) (lf 9150666003643397701648))) (node (node (node (lf 4764803079) (lf 116558702051356) (lf 4764803079) (lf 4764803079)) (node (lf 135252682399894) (lf 105012756152332) (lf 135252682399894) (lf 135252682399894)) (lf 15638241477) (lf 3490145)) (node (node (lf 114909770817673) (lf 1135009369000722476) (lf 114909770817673) (lf 114909770817673)) (node (lf 8486466157489704943750) (lf 127558314950706) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584210991) (lf 963877533110681628)) (node (node (lf 14832345243) (lf 1008906378532094006) (lf 14832345243) (lf 14832345243)) (node (lf 12470512451469747699730) (lf 1062972121162809418) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 8389615723) (lf 9297861653864642740240)) (node (node (lf 7046766601) (lf 963886882314960974) (lf 7046766601) (lf 7046766601)) (node (lf 53332555816989) (lf 1062942977796014122) (lf 53332555816989) (lf 53332555816989)) (lf 3424537) (lf 116558433452056))) (node (node (node (lf 92919001325703) (lf 9298239962830412316700) (lf 92919001325703) (lf 92919001325703)) (node (lf 94905178124558541550600218) (lf 1044957718492545036) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 15503777959) (lf 3244397)) (node (node (lf 14295474323) (lf 16643981356) (lf 14295474323) (lf 14295474323)) (node (lf 15906611403) (lf 127558314950712) (lf 15906611403) (lf 15906611403)) (lf 111225898279995991999184976) (lf 131948911886371)) (node (node (lf 1237135) (lf 1008922877246570554) (lf 1237135) (lf 1237135)) (node (lf 14564368581) (lf 1062968272133914712) (lf 14564368581) (lf 14564368581)) (lf 8658067517) (lf 783705504295010320)) (node (node (lf 4094009387) (lf 1135030265627770976) (lf 4094009387) (lf 4094009387)) (node (lf 794719) (lf 118753161871416) (lf 794719) (lf 794719)) (lf 3162419) (lf 963853888912883736))) (node (node (node (lf 1155085) (lf 837761893963087912) (lf 1155085) (lf 1155085)) (node (lf 532543) (lf 105014769369130) (lf 532543) (lf 532543)) (lf 1117024664621465828) (lf 3187075)) (node (node (lf 14429642899) (lf 819750793988456494) (lf 14429642899) (lf 14429642899)) (node (lf 1062970472298741900) (lf 891820491177246788) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 8389599333) (lf 117653516083264)) (node (node (lf 10805813393) (lf 131955623329856) (lf 10805813393) (lf 10805813393)) (node (lf 1777753) (lf 972852292208754696) (lf 1777753) (lf 1777753)) (lf 2023615) (lf 119856431841296)) (node (node (lf 131403384971407) (lf 122609103093823) (lf 131403384971407) (lf 131403384971407)) (node (lf 1013431976714764496) (lf 972888576092618812) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3178821) (lf 9150548914451132366872)))) (node (node (node (node (lf 1204359) (lf 95667980976156) (lf 1204359) (lf 1204359)) (node (lf 7583670289) (lf 1004418174752014344) (lf 7583670289) (lf 7583670289)) (lf 1990891) (lf 3162451)) (node (node (lf 11745222795) (lf 12214255660) (lf 11745222795) (lf 11745222795)) (node (lf 178125514752004) (lf 12818251826) (lf 178125514752004) (lf 178125514752004)) (lf 13429734148749317144620) (lf 878287699444989976)) (node (node (lf 14698127515) (lf 8043744282121173909550) (lf 14698127515) (lf 14698127515)) (node (lf 62128917192721) (lf 1004423676470984774) (lf 62128917192721) (lf 62128917192721)) (lf 8658034793) (lf 1117024657037197347)) (node (node (lf 1035927981531660455) (lf 16644735096) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 67626206978123) (lf 8560262104693537964044) (lf 67626206978123) (lf 67626206978123)) (lf 3178761) (lf 8043483061248158040088))) (node (node (node (lf 11208351879) (lf 113260167282716) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023607) (lf 1004410478438940684) (lf 66524816023607) (lf 66524816023607)) (lf 1876165) (lf 3260771)) (node (node (lf 936836693155233932) (lf 117653516058668) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12175328513094792527882) (lf 107764957872184) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16175194319) (lf 878297596123529256)) (node (node (lf 270351) (lf 131953610063926) (lf 270351) (lf 270351)) (node (lf 118211795902611) (lf 1044949475577888848) (lf 118211795902611) (lf 118211795902611)) (lf 16980599027) (lf 92368640737296)) (node (node (lf 15637749897) (lf 1135023668155351118) (lf 15637749897) (lf 15637749897)) (node (lf 14832853205) (lf 1062942977796046890) (lf 14832853205) (lf 14832853205)) (lf 3522845) (lf 783709902341521432))) (node (node (node (lf 92369178460297) (lf 92363272060968) (lf 92369178460297) (lf 92369178460297)) (node (lf 1126004372998013082) (lf 105014500933670) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 13282196226605860044900) (lf 3457393)) (node (node (lf 1745049) (lf 119860995244076) (lf 1745049) (lf 1745049)) (node (lf 15906513093) (lf 122608700391484) (lf 15906513093) (lf 15906513093)) (lf 1085498367919587536) (lf 13087653934)) (node (node (lf 1826959) (lf 9298276008120105762874) (lf 1826959) (lf 1826959)) (node (lf 48934106587207) (lf 1062977062656868415) (lf 48934106587207) (lf 48934106587207)) (lf 68726792364093) (lf 100065222246416)) (node (node (lf 59926403964941) (lf 9150566962934502342742) (lf 59926403964941) (lf 59926403964941)) (node (lf 1843423) (lf 972885277557686328) (lf 1843423) (lf 1843423)) (lf 3506487) (lf 14228324376))) (node (node (node (lf 9887652997286160605194) (lf 1116985074618204200) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1564859) (lf 122606955495466) (lf 1564859) (lf 1564859)) (lf 1117024664621449384) (lf 3416479)) (node (node (lf 7896026202252887867526) (lf 11677466670) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 61028197556295) (lf 936856487451033668) (lf 61028197556295) (lf 61028197556295)) (lf 204517485248612) (lf 136352529055808)) (node (node (lf 15100813457) (lf 1135024762163740736) (lf 15100813457) (lf 15100813457)) (node (lf 66526963769369) (lf 7969930263337716285448) (lf 66526963769369) (lf 66526963769369)) (lf 8658067577) (lf 138548129792016)) (node (node (lf 1071961176664227982) (lf 1004379691844468744) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1013431976446263456) (lf 1062963868517138492) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3293509) (lf 8855446045267516456984)))) (node (node (node (node (lf 1597587) (lf 9297978754052024352796) (lf 1597587) (lf 1597587)) (node (lf 7583834129) (lf 1044940126038065160) (lf 7583834129) (lf 7583834129)) (lf 1876069) (lf 3424599)) (node (node (lf 9346855575561) (lf 1116992771199516716) (lf 9346855575561) (lf 9346855575561)) (node (lf 125358554259650) (lf 107764957872178) (lf 125358554259650) (lf 125358554259650)) (lf 16175177963) (lf 13087473688)) (node (node (lf 14698373275) (lf 9150593962542034059310) (lf 14698373275) (lf 14698373275)) (node (lf 16175079633) (lf 936859785985917002) (lf 16175079633) (lf 16175079633)) (lf 113643749955258445145505848) (lf 684626311150501904)) (node (node (lf 1384489) (lf 123159932829786) (lf 1384489) (lf 1384489)) (node (lf 104576584825608357357961242) (lf 1044926379994841126) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293449) (lf 756688303235072024))) (node (node (node (lf 1122313) (lf 131951865233436) (lf 1122313) (lf 1122313)) (node (lf 35737953443865) (lf 1004413776973873164) (lf 35737953443865) (lf 35737953443865)) (lf 7449927719) (lf 3211625)) (node (node (lf 5570256915) (lf 136347495432236) (lf 5570256915) (lf 5570256915)) (node (lf 8634058124478159274122) (lf 122609505796152) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040714415) (lf 107214061027372)) (node (node (lf 1319063) (lf 9298140897932261146678) (lf 1319063) (lf 1319063)) (node (lf 8929206034056095482002) (lf 1004421478253002834) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846315739) (lf 79169132527632)) (node (node (lf 90068884478223274941366282) (lf 1008923978503028822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15101305045) (lf 8707908131370195288106) (lf 15101305045) (lf 15101305045)) (lf 3522847) (lf 8855220865286147522584))) (node (node (node (lf 5033517067) (lf 1134999473395957800) (lf 5033517067) (lf 5033517067)) (node (lf 33539064438813) (lf 1004410480183771174) (lf 33539064438813) (lf 33539064438813)) (lf 13282196226605860028456) (lf 3277173)) (node (node (lf 3691192343) (lf 138552693194796) (lf 3691192343) (lf 3691192343)) (node (lf 15906513037) (lf 122609505796156) (lf 15906513037) (lf 15906513037)) (lf 132506990739664) (lf 107214598045750)) (node (node (lf 2214830097) (lf 16107044928) (lf 2214830097) (lf 2214830097)) (node (lf 103367511432038939215151126) (lf 630578718380752904) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16980590812) (lf 9664200720)) (node (node (lf 59927477723149) (lf 9150593986731289870426) (lf 59927477723149) (lf 59927477723149)) (node (lf 1843297) (lf 990910671452045368) (lf 1843297) (lf 1843297)) (lf 3506491) (lf 131951596797976))) (node (node (node (lf 10537279629) (lf 9150666016837537234984) (lf 10537279629) (lf 10537279629)) (node (lf 96718788228421268288241696) (lf 909832139498405930) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 7181262891) (lf 3441023)) (node (node (lf 84628054252200188107210760) (lf 1080959575597252654) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 100949364644900102929432590) (lf 990899682979577924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16712130803) (lf 14362894422)) (node (node (lf 417827) (lf 1135030259721961536) (lf 417827) (lf 417827)) (node (lf 136904298930391) (lf 7969759128750899150860) (lf 136904298930391) (lf 136904298930391)) (lf 8658034785) (lf 1008922874427998224)) (node (node (lf 7583686701) (lf 105012487667720) (lf 7583686701) (lf 7583686701)) (node (lf 942183) (lf 1062970465587003452) (lf 942183) (lf 942183)) (lf 3227975) (lf 756690502258327580))))))
set_option maxRecDepth 524288 in
private def p17560 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x30de2d885e8984b12e40fa4c23897e07d2603c38107e524ce19083f68f4b185c64346858ab21a0e32a86288d030f141fa467f8bee16ea33ec13b0c7119ee25b830a8cef10ac63e4675893a020404b81f08cdf12e40f940e784f2039a334c3cf1849198e13d8c648253058c09440438506010a32fc375184519662138c368a4308f4290463f841a24ca14dc025053508ee11d87a48c630f5c62b462584de3152311c2831895173e23f85ce850b0a1431f41bf82fa06fa1f5c3cf07d50a9614282a4845309cc114418d82f606320c5c17b031506260bd8188856f0a1c15b41e984ea07a2111c17f044517b61378c0684ff09bc13f432f85120cba151c28505450cb6144832c85fb0f5417e45b98bda16e22f5c5ed0bd5172e2f685ca827718c409d45b58c6216d2309c6310c25178631886228b6318c42d840138bc2004a2d5c5e10b5516862f085a08ba317842e845a98c4a16a232bc6590cad184632c86108c3f19a430f46558cee19d231ac67d0c69162633e85888c3b19f430e460f8cfa183a2e9c67d0ba5192632a865e8bb319542ec46098cc618222d3c6630b4d16fe33785be87a319bc1e846178cde185a2b0c6810ac118ee34285608c731a0c2b046378cfe158231ac67b0ac112063248480880f18dc20345bf8c6a101a2dec63b080d16ee31c8406827716f409d45b98b7e04ea2c9c5bb027516262dc813a8027164c00943d18b12004a127c271049d0e7e1e8839e86bf0f4c1af436187a60d82180c3d506010bfe1ea82fe85730a1c15c433185120cc21f4c3cf07d1252e0b6894a98b70f6c62d4c7384ee31ca338c2850ce1310e1ec8c428ccb09ec3324c8d885e304a0f9c27b03e50c361ee830c87430f641d042bf851e0afa183c3dd060d0c161ee830486170f74185422d84f208b2118c2790461094e13b825284a309dc128433f85220cfa19ec29106790ab614682ac86db0f6c1b6436b87b60daa1b4c3db06d108ae13c822a845f09e411742ab851a0aaa153c28d054d0aa614682a886cb0f6c1b2436787b60d9a1f9c3d707e50ea61ec83a8874b0f641d243a387b20e8a1d3c3d9074d0fc61eb83f087df0f5c1f743f587ae0fd2157c28d055d322e21a8182985709e46154c8989721372643c65b09e5321607e8c838c5616be33485ae8c4318c431045d58cd21752640c4b909b131fe0b980b898fb13cc14e8c7b8bee1982157c03b089e0aba63cc099012e008263bc2790a0a03a4117494b879e161c1f44933841e08443b348ad84f6024c332486d8812060a434c16104b6042409545b78bda16da414c8290e62085439c48298426087c42d43ed879e0fb23e1c3db07ae0e1a225c44b08e51e8e25a84b308391e8631586678cd2199a11dc23b0f861e8c11b87a08f87090c11e88688477091411d82410f851f2621b81828f4b1f243d2481390da20d44148259102521b64a588bf04b622b212ac27704a91f263e4823f046a21b23e4c877047224ca3d2c7c90f4a08cc3ea4c7587b60f5c1c5422182fe08824a5c25f04ca252a639c53d04a931c6322859f8c4a167a637c173020531b61468449055531ae225819684af09dc12b4b9384ee14f412b4b81891e01b40e541f784f607da5becb8116fa074c5c94b8183b6073c5c04bb783b22eda634c42508b5319e399873504121ce2632c1f318c712f425d841c852f0a0c14b4c6186ea0dcc4d3429b884a0a6a62fc0a701522d7a62ec5630a51316e07583688533009c14c45f78c4a17da62cc13d028e040a62bc32107e931562bd827e98a70a0c14cc429053130662138c1898a314dc2ba4c4f851a0f741ed82ae988b05dc62245cf80be06fa05dc66f0b9d02d605d81410169089e13982268087009414c8043189b16642f84c4b804a0a62073c0e7045d312621881828b9b19f42e64c47828605540594129879e0fac09485b38c5214e633b85b28a430ddc29045378a7214dc20e4c45812602e2184c3dd01360c22621c53f06720e92620c5e90c5f18c43174c3f8186008261ec2770a8612cc2ba4c33880e30cc24d4671888600c415245998ce2166261dc47b17b130e630e867d0b5930de2a8849a852b0a0c14a4c35880e30ce325866f0c690a76141829c986317cc327c6630c9d30be21d8c2d899211622c7c58f0cbe13d2615c50f01ea08ba302c6050cde17ba614c4c9092d309e2688574984b058c09d83e90b7219f43134c2381c213e4610c0ff0a3e16c4318866a983f121c20e801d0395199625c81f68a4309cc06f84fb0452147c2e9867d0cc91276032808087ef0f5c1fb44998a4215d21fdc49d07f6126260ec4f307fe116a062c007000a3072061c0c50186056260dc1d318350c2625f830883eb09ec0fa460d8012000c3064c1d89ca08822e3c3dd061116562ca85c68c07189430145fb8cde18122c5c58b0bf530560038001087a062a303c007000a30522e4c66f0b9117f62fe86069837001c001847d037d30662a9849a8bb716542ed461b8b1e186a60bc009000218fe21d82a28b1b163431f4c158496139411145fd8b1a17f2306c47b056d07c613d81f08b2316443064c13869e0a7a2e0c66f0b810a7e145829e982310f422d4c0f81de03cc01040e781e203b401040e581ce039401045dd8bba19f43394c0d809a00825dbc1dd03a22eda605c4cd09962f92604c4cb099a3002603c16d04fd) (q (ReplayFast.packedGroup 6 0x6fc21084c903ba27f44518a5b141a29f40518cf900ea01745854a03884230bc51c49fd887611620dfc6510b52192c2e4805b03ae06fc03a84c9040e22f22d1c05f0b462b644518a5b0ae605540a18195193202c453c8a8f13fa29f451480a305ae0b2c1858a8309ba33a453f45a3832e017c56c88a314b606545018b031632287c52682d70596028c0e8805b166e2ca467e82f308fe168c2fd82b694072b3416582d7114606540cf8a0315752b36451819515b2282c4fc8a350146074432285a919f92aee0aa814301622b644518a5b157627d4520ca41015233ca55dc57315b213744518a5b1202028c022859b0b4e074467e4a03914606540aa81430162296c55d82cb159a0b5c5014acd93ea00bc51c4abb941600bc5774a038ae62b6445184dd032a296c480802f15de228c52d8b0f02aa15cc185814305c20fd418b490182aa15cc1858a0d142a284426680a705e61de20d5c0a90355065e0cb88a2835709ec0d78c6680bf228c0ca829315b2228c68281ab143e33ec14e85ef0bf217c42e485ab0b1a173c22c84c9099a288c50a8c99058a0b7c4fe8a1113ea11fc02f81d100ea082c0df45cf835a280a0d5c1ab035e06ac451829315b2341431185f10b1a17e42d585a114b6173c55d890114f92aee0e288a292032b644518a5b04f209ec5668459087206740148abb1202011a566c8a314b613242668b1d161e0b1416f8b0b1472017c05181d100e9173e0d5829315b2341431185f10b1a17e42d0827b005e10ec02284590416087c47b41ab91460a4c56c8d050c4617cc32785f90b4217bc2e48a5b16320714547802f02fa06ac02280a30152293459b82df058e2d64594847d03a6173c105849683572b640d58acc98d721c4103886095b3228c13c827b036a31aa52cc929047a2582503ca7919f22bca4ffc025053a3134022460189aa11ba2c7c58f0c0127e652d8aef08762adc0cf8d050a36116a480c56f0a4a146c67881cf15b121b62b7802f1a02011429280f904f221b467888ef847a090c44a486d84f6084c0fe88ef1201181e0ca8cff0c0e33ec0cb819f18d227e43224607838a06544fe8cfb032e067c634863d017627fc3038a06832f09e413d886d032d071613b827904f6071c52c81c49a0b108c2158b02832b06cc0ca4d038c9213ca680c02f008d33fe28d8a0299fb016c03a4cfb94b609e413d8439087606740198a0c99f309dc13d81cd891e01b40e646218c4218e2317c47d0b7d175e31785d693ab0ddc4ea4cf7854a0cbc4efc61b0c011e361b989de8f0b0dd41bb87848f0f1e1c39383730f1933d61ea808d02751c8e39182370e4933ce2b9830f09ba05541858a4d147228f4674c2f3099a1de252dc27904f6113c01d819c94b3104400a819c94af029c03a4a55898e125a4fcc5f7053923be13c827b11de08f43db48a384ee27e45348a5514b2295c52d824b039e228a52cca5904fa296a536c4dd05be1362534c27704f633a2512c437053d27e652d8a2514da29642b789f914d2149428d8cf293f328945368a5902aa050c62481b713f202c413e80a30e7d33ce13b881319e2034c3da4a6d83be07545364cf184f2227e45f8235113d29b65368a55193309dc13d8c9899df073c12588ae99db0c8c05b4ceb80b601e2674c0650389339e21d802f0549339621d8c6899c710bc14f419584f209ec01981948cf70c7433d4ccf86ea333a138c2710a6618d24c4c5d30bc518ee2f5863a862f338c18b8989062a1dc218bc31706221db2671c77313160c4c4d2433b88260aac19d836c99c311b426c4cdf8a66156266ec177064a0fd266dc177064a0fda308c16b010e18441f64cd980fe05bc09a4cd7805a00940238cd5989a0a5a669c11f0a8a0e92668c08f01220082127c26b037a093a667c0e109f20d7a61fc065187d1e3e4d3878f13553336188883e8b67058c08583af0b660fa265ec23d1979332e11e80df09f608a2664c5190a3a2f924dfc375137d1f763ee8cc798c226621cfc531073d331607a836c990705a4641479d875a1e72342c5310d09330e0b480fe8fb333044ce83770fb133061b883730fc132f606f8cbc997f005402a4cbd8afe05a41bb8c82937b045412b478f862226323bdc77b13ce1e3c18989bc8ef71dec18b831513751dee3c683110ef532ee0328487039111de0e4806900ca02da23ac475081211da065c0cb004132e6016818c874f12fc1d34cb78a621562308c2fd0c2218b265ac0eb06d51a162bc8684984731e40fb461585220a3c1d143a7813607da15ec3091702308a08ec2bd023a0e9a2dcc5b90c2916de2db812c9967109414e439f82160e7a658c149074d32be0c781f7029e08c2656c44f00760ab2611c09b184532ae01f818508a206e20b8c17107e932a60a480b88cf307240e2848f0cf1329e30e862707d9329601980208ca716ac3294ca38a0e15d2650c54104a9327e2f4862f8c5e0fb264ec3b30af20faa64dc56504ad093e0848533049d326624381c6992f17841cf4c8387da320c07f43c3878618c264ac1f103ee12ec0e54c3784fe30dc07f4c938a8a0ea20b9c05102e602c2648c0e9045d323e2a0811904ad19e608f83a68b6f16dc33c46858d0a0faa340c1710d010aee15d8308990f024c0fa45b38b6604b2632c0931849315e62083ea98ab04240964c4b8b6a04b2318c1770c61) (ReplayFast.packedGroup 6 0x17cc327819716ba0b143f28b3907c2232a0cbc1d7032d010e3f783dd07b20a5c52782c7059a019c15f84110fd60b445a98b0505a62d74214857109ae2ce414787970ace040451080430ab61fd2021c3d707ba032c0148317013a010a3facb5d01a61544247c3d707b2212c4e483af139d0a5e3cb80d30f2e0a5c5ae848f16a61fd406b8aeb0aae049c42547f5852e123c2b3855a891f1e5c14b8289091d194632885f70531123e5ae806d1522075c23e8aeb0fea123c1a88b0505321fe66188c188feb159c2ae448f87ae0f644fc406d87b20f74036848f057d0a5e1ec83dd058a12141658b39057e2c1402c806d004e2a4414b85f90b56295c3f2c1d515d51e5e3cb87e5169a0d343f28b4d0fe30f5c1ed83888fcb1fc41b787e48fe31e5c1a887ef160a10ac3f88371052a17d432487f389e6139455747f18ada0dbc29183d70ff2147456747e987a200a415447e387ae0f743f147e785aa2c12045c08901160f423f2c7ef07ae15b45a685230fd20dc43f347e38fc60dc43f247eb87b60f745a68357054e2c6a3cbc5670abe2d4c1eb856d0a4a2b3c1ed87f30f2e1fc43fc479787ae0f643cb83ad01b21faa3f9c3d707b215b42928acf07b61fcc3f8c51d13211e5e3cb87fb0fe20ecc3fa47fb875e0ec43fd4991871e2d323f7c99107ae0f6c2b687ef140714941c747ef87b62644567856d169a14a428e87ee9323035c4c849f981a60f2a4c8c3db132127d6252855a93bf129426c4129821604a24ccc3d707b62662409c51107ae0f6c1bb8cc68c87204c5248a4f0a32190a4a8c3db07b213842718a451203031c19f4643884a28c451681ad09ca211c27986490c85228e1ed83d90679204e5278a330ace05342b688a3004a27dc0808a310a4a095428d8c7501b2204a451ca4f11461094518829d0be2163428d8846914706b4518433d818e0cf2436c0350551211e21283db07ba339451d82af1822289a41bc3ad108d0316215865b0cc202ec2fb80c50539166e23d84290b3520ae18f86808f3b333441b47978f2e1e743cc4787835e30b23c2c7850f0d0cbe197800b05490cb64ef832c8ef330d452a453b8a760e823acc05d00e919b602e866c854710ec01782a28cdb11ec15b4659887a32e2326cd03080d19062878cc48c1b098c27a45a98b5229e2303c0c109ce0cc2300ccf50c7117fe5348a788bfb17ac33645d192a2254c1d7882a8b9f088c2e885bc8b53079402f45a787260cc22cac5950bf1169613c827b11050a4e02f827b039e0a4a2cdc29d0b3330c424b4495885a1802149c1e504fa22120dfc51b09e506ae27084f2832f11f432c419580ba0e4c15c405f95b2228c02f81ab032e29340ca8023143d065e451819500be06ac0cb88a314b606fc0118a39087628bc0d885a90c82193c53e847d08f61d620dfc8a300be06ac2cd89f514b62834149819709222b642b98155028602c426c85cf0992280c320864f14fa11ec2d341ab832e017c56c81bf035600942148a1f0c0e228a0d5c1bf032e124456c88a314b615cc0aa8143092a06ac16882cd058e0fd457b830b09ae02e418b449595b205540a18b0305b202e42cc41ab837e065c2488ad91146296c2b981550286169424a8aef035628322d2c49115b215cc0aa814315e628440d5c2d909ae17f405c85a5035512560cb847b087606fc02f81c50bfa0b6416e8a0b15fe10840d784c908b219043278551092917f60aa814315ee10dc05c85a503050716179860d0bfa305a0dfc1951145065e02f88a3032a065c0df81c50b37166c01280231469166e505802713e90716451819515b2296c2b982d70596311c26e81c5143e24044fa41c595b2228c52d8023148106fe52880231445065e0018ad91146296c0cb82d9059a0b9459d8b2d16b22c741798c170bfe182415b847f038a2a4a0cbc8a3032a2b646828197004a181c50f419791462b6452d857302aa2bbc5818b0705a60b7c1868af315ee0bcc26e84cd1315017e56c88a314b6017c0cb819f037e19340ca859b14162bbc58189f9156e19142cf886c8b37228c0ca8ad90ae605540a182d905ca135c59d80b916b2288c26680a90b35193624881bf032e017c56c88a30ae605540a184d9032a169405c81c505b22c0c53c84c903a623322d2c57315b2124426c88a3032a166426485a50b3611f423d8a0705b20b3458f80a91421166656c8b030b320b3459445a5914606542b98ad9092213640cf8a5b084213242cd85a5092e19342c689f905b2280c58780a91419169613d85a383fa084c47f459b84f61d9c3a981fb0e9116662b988a314b60554158830d15b2124426c8b031632287c16c8b3709960bcc0548778837f065c0cf805f15b2228c52d857302aa050c2d18195016213640df8b031632287c5ac8a4d005e028c0ee874909962cdc1608b2900ba01d42d28599008906fe2b98ad9114613640aa8143032a02c40cf859b037e11f423d87590992169a3acca2919f228f22d3c8a3032a07743a480a3014e282c50a82c11421166e2b98ad909b205540a180b11146296c13d8b07163a288c5688a51087600bc05180450b3616842d386470eb2133459d82c1165a017403a81ff0ea11d6613c845d0ece08dc3ac41bf837e29f621088a30992125c0e981dd038a28a2501c43b0b53108461641bf914606540cf8a5b0ca219342d4858d1406))) (q (q (ReplayFast.packedGroup 6 0xace21e817b0a32108c143839315f6228c15482b309c2193217ccafd0a3227b41ed83dd055e0be4578435987320e5c33e42f987ae0f6c1e683d907ba26344d389a1133a0be417b83e507c60e641cb835b06b219f20d5c56d0a4600a400781ab09ef146c28c8ac688f30f6c1ee8a65055e2c5219fc42507fe009c63e42b387ae0f6c1ee82b3137626e41d78373108a03543f142a987b60f6448041ab804e10941eb83d9053a17d432481ab06a6271c4e683ad09ed06ae21283db07b2031c0d5833e8053003c593805d084600a415485bd160211e45a082b5155a2d2427286078a3231f223ccb2700ba00a400782a90b7a2c04211829d0be216342fa86490bde138c303851109e2151c5938609050e01bc17686190b7e11e438784c1086a12a2387c60908ad181e0148b2700ba003c15485bd064e0d4c5808423053a17c42c686070a362b2a303c00f0c12108c22d8607035e2872303c3d707b604041c745bd801e108c2b68067069e2d042918b490a32182414383d707b60f641ee85bd06ae2c5c15787fb14ce28740bd802d0352116c31e864507a2167c195878d008d16f61ed899c855318240008005004e008c5808a1d00ce0d3c3fd8b4116922c5c271835719ed00a60148027144a2c02014c8a31682138c007860908462c9c02e828707b615b41ec82a916aa11ec2198523169214644e089c70e1e0cac1ab85bd0052004a219c56d10950aa61548b0108660a7a154c61911462d04271860908462c9c02e8287053a17bc30b85bf0552181c55642a991462d0414383db07ba0aa415989ae8c3305fc556460987b60f7421e843b0903299c1578b16805300a458b42a986560f440148b1706ae00bc5a48481143900a601483db07ba0aa2240c3d707b604041c443e1890e12a21a5c2fd0c2612021a2c3930c0d0d062c68456852f0ddc4df400f8ace0f641a58b05052e0d145a682e316a6003c1a08b43059a0b94595886d16b9003e1a28b4d001e03e43f84345852e0d2c582856707ae0f6c1a282e505c60b641f043458ada0dbc291800f07ae318214bc34b160a003c1eb856d0c322d342918c6106962c143048619169a15b42918297068a2cac2b383d707b60b2416082cb07c32d4c59c8b5d0ab60f842a889da868b1fec58d800f0f2e2d4c1a28b4306ae1dfc17982d516711dfe1ed83dd102626e21a2c00f07b60f741a282d516720bcc4da8375135d186600780f90fc918261a58b05001e03e43f2860916560d2c582856d169a148c1608a21149e003c07c815707ae0f6c0a28b39016602943c2460986962c1400780f90c1218645a9877f0fcb0d3c3f8477f8f2e0a5a30cc34b0fcd18263048a21149e0d2c5828157028a2ce405980a50c321e5c5a983510ae20f5c3bf831105c2135c3c047978726019c5a1461987b21dba304c34b160a18242b383dd05ae0b545ae8b530ab615444c746099442293c0ab814507ba2ce405980a50ed90d2e1a58b4d001e03e421cc3d707b615b4501434b88560a542fa8649159e14743f9431582d215fc1f487a10a3d0ad61a188a2852f003c1eb83db0ada0f645a68523052e1e344eb429787ae0f6c1ec837513a9010e288838e801f010c59587e508f60a5c582800f16a60ad45a18393062a138c198800d000a0ae43028c52862b11ec30c861b0c1217d415c800318a50ad63fa8796801f0ad400783471685003e0218b2b0696003c18a85ef056a1f9414b8b05085211ec14387ef069a138c2df84390fd50d2e0218b2b0fca11ec14b8b05062a17bc2fd82b9056a10a414387ef068e0d345a18b4d06560ca41ab87e91636001c01285bf144210e401a8c4e862b1f9414b8b0508520a5215ac7e509220c5459c8991056a27143f28297160a10a43f7832b06520d2c51089850bde0a524c2c7e5052e2c142148043165611ec14383db07ba17ec15b82f316360abc01a8a6b189e05ec21c85be86971f9414b8b050852010c595847b050e0f6c1ee80250c4617bc2fd82b705e62c6c1578a6b02f600b41e842b580862cac1ee82b513090c561eb83d9062a0f2c0908297160a0b74527802700862cac02e87e518a617e42d5807903be2baa18ac297160a0b74527802700862cac3f2842908f6151c62985f30c9e077424d4297852e0b8c16a85710fca124426b8b390696010c595815707ae05141ee89f91366272c17983151636281c3bf49f98ae21f9424884d716720d2c0218b2b02ae05144fc82f306220c4c58d8781140f1fec05949f987ba26124c8c3dd07b226c41eb89c30ae22ce426b8990852f0d2c0338297168527961c9855113910d2e1a5806716861f94248804316561fbc2b383d70ada0f645a6852306a22d4c2ad83930aa227941b889e08697019c5a1804316561f94248856707b20d2c5a9886d8ab60e4c2a889a28ff70f6c1ee886c8fcb1fec3f289c591462d0a4c8c31113891f963f28a4f16ba0b9c14bc29716a51f965ae87e516a61fec4518b4309c61e5c1eb83d905c22c14013842b053a17d432484f50a8e27e2425c5250f851fee06b87968fd30f741ed87ef06ae2c6c1578a6b02f6010c59582870fd11f963cb87e516861fd606b88a28fcb1e5c06b829780862cac1c983d91325019e1a488a280870f5c1ed83d907ba01b454880431686228c1a480c706860d1c582833f169a2d4c20b842b057e019c5278027053a) (ReplayFast.packedGroup 6 0x11e0138421069a0a7423e81d700b6009c023408988420a0c14c85f50c9213c42a98a7680eb01cc007806d00ea022453d8027151a108414e85f50c92022c2a884f08117138415484e315090226039800f0116138415480888117029403a8073001e10842b3856d0ab6148c059833f011502ce23e81d702fa10841ad8b010aa21c7461940a580e6003c15a808881170a0c23e817d0149022623e817d0842022c14180890c122d0427180a58cfe0a62045c47d03ae05f42108afb06b60294580407580e6003c210806d01160ad403a8a7b15f60d6c580817d03ae11f4052c2890aa2138c619407580da01d4050c51b14e501d60eb8027056a02245a084e300e9022e036800f0a322a2457e8b4901130a0c328819680eb11f40be842105060a742f785f30b7e193c229849680e728941a7806f001e13dc2b6834f0a46159c1a8855b001e15c426c82c102ae0f5c0a283dd016e1dec59a8551099227aa015c00f08460024036806f0056009c039402b801e0024036806f00560a74039cb09059201ca033c06709e501ce5aa8a950ace0f5c0a2814d07b2156c12b8aed026a2ac412585550ba100ae0158b450bea192456984e3037d019e28d8ad28057019c15a82a916122d4427084250047009c303400d875e27a2004c00d0056009c00482e100ea0222004c00f0046009c008808b00122c8457d8a170ff60b5458881c5166100260398421004e00240038af506b611ec0ee8c290c96138c2df408b961201ce1a88a2480570034008800f0ae215b4039802b09b22d14271808b16a2148c28c80a116120d4416a89d1099a2cf2050c519084631f2045c34d086500ae00680110056159c0a6856d086a060c12a84ed0116027e0ec81d114ed022e2b88157090e071c60f819303ed01d60ec8ad68057003417080890022003c2118567029a095404f829d0bde17e42fa80bb0b561924015808b00e9027e02c8029013d022e05382db16622b7c55284e30115027e02e805b1501022e27a80c104c6088a044cad7001e15b42928ab904fa146c45f40738ae2124426c800f00e6077426488da808f0f5c1ec85f90be616ac0234073801e00341a8834d01120774039408988420ff4201847b15ea2c9426482990a320d042f84073801a0d440078421002201cc5908af5051213242cc829880e715b4006834d0a460d442b8849109b2003c008828700e6108457d835b15fa138c28c8c290992192c38b85be80e713242cd40478c9e01e424d81210a8e0f2a021c51b158100ae03c8ceb00b201745408029890e072a008c34711450036014800d008e004401580670ada148c02183d9167e0e4c4d04011805200340238067001e01cc2118519167e138c1c9806f001e055c0a283d907ba261c0448479162a10f43fd8011143611ec5a882d7166602cc052876e811310ec1798011166611ec16b8b5080e714441eb83db069e0e1a023c00f00e6011c28d8abc80e715b42924047808600ac592404387ae0f6c1ec89a1134e26744cb8cc1075e0354420402b869e10ca006c029001e06ac15a82f905061094013800d00562c84271829d0bde010c2df817f1545010e1ed83dd087a10ec53082af161900ae013800f084a0a0c15a83db079a0f7402e807313e2010c14d802b0bde17e42f8858b0b8217ec2d085ab0b1a0ae415b80a1072e06bc0238b11055e298c21e802d0cb2062c66b845b08b213ec25780df0a2e0d62023c43b005e0bdc02382a480e7009c0ca86050539010e15a8101142d003601481ab05f2009c0078425056a0034590805d053a17d43248073142e10040214073856a028c039404788b6011c28985170c42333a039c027084a0a742fc85ab00e6049c570402b884a00ac04f89ff03622b02006c401005206ac17c8027001e10941e6829d0bde17e430b85ab068a27bc1e88a1301120cc4006800b017a02fc04584b1026e0284092809f13fe06c455e41258b720bf2050c027024a0284039413780de0c3c175408b87b20f744c3408993de009c212829d0be216342f785c10b160ff41ed83cd07ba14d41ca808905462c341578a61005a06a432c818b19ae116c4ff845909f612bc06f8517013e028433e40898a6a27bc0138425053a17bc2fc840505060dbc1e6808913320cac09d808b00b604da09dc3db07ba0cac1508013161a00b41578a60826f01bc1a5408989620e5429a8027084a0a742fa86490bf216ac2f786170b1610041d684f10a26145c31a86390c4e184c044830102760d741974089826e02241cc83ec8277184c09d83e705f90f4601481ab05f2003c20083e2869712c417682eb09220c3c1a5432f88020ff419742a186560a841e84399804e0ebc1cc4101820210e21f1c027084a0a742fa864900850e661898072868b100401481ab05f2009c0078425053a17d43248345008713cc08083d707b6010a1a2c02903560be4013800f084a0a742f78617068a0e4c02e85f10b1a17d432485f90b560f5c1ec8a01133e0e6428d8a988733264c20083fd09e2268422d838307661f6c020807285f3003c57a82f90a362ae2008c393050e065430585910c3616ec008833086b70f6c1ee843d0876297c1578af085f30ad457d800f08462a8427187a506890ace06b838e835700a4007856d0a4606ac57a8afd0a320be452f82b314be054c2b683d9154208c449e82251571)) (q (ReplayFast.packedGroup 6 0x2ff416e8b9105862fc45f480270eb216ac2fc819480f713ec28f40778aba2342001c07b000601da01ac03518d90cc6109820f10e90cae10a8493042221e2180c85f0436230215ac21d0e7e086c39842a39162086c42c421d843a087c42b429982de01fc058428980b60a64218818117ca09f42b2855d060207640e78b99177e0a8c5d481a105120ad2180cbe504fa15ac2928b5716b612ac45e88c1117e215c2a7854b199214541228205180a158445a87ab110a195c1c084bf099e22ec18888b285ab024c0f842cf8c5a0b2632b84ce853310c4600405b85320b2421b818108a215ac29284c9059e06b402d42cf83a6076c0ee84c90816107c5e28b831756019415181c91736078c0d282d4856f1d2414dc207111d0a6614c81810602073c2b2855d05360b3c0d6832b05462eba14dc5650aba084414d82b7065f045412a430188a215ac2928bd50a3606b40c082a190fe085443b4299830211442b585250aca157418082a105322164195c1a5035a2e8214cc4510ad6149418085650aba103c15182570236046414c81ad035e32945b942a185420cac22a821b117d0cae42b885f04ba2152180cbd50a3606b442e42f9827a0524058429b842a21e4130886e8533217c14d8855022a0a6217bc03505550b5621e84590c7a19142e085f7182a0a72167c88104ce21d2164c4c911990b062ca829c8547102c20482a2856f085415ac87904d62002157c16f01610a6642f82990ffd0a9610c88bc854707b40cc801503910a8647588ab04ba22f214dc25d10ad0a661348856851301fc41488750e6a085c42b40e78836039a0dfc423037d0a1e1d68684844f0c4c308406786e2019a111c0270539075613a8cf483630ddc4cb41ab8afe14820d4c0e90461065e0b18c9c832b0a0c14c417d8b0e17b209dc0950cf504a61dd8128826f13ec113412b886206e2030c06500c207d2094c333022d04960db8c48822f045c1d241018ad6159427687a281ab005c077833a817f122415f40bd817a02a40538b62817b2ddc0518b948167085c10f88b0814b059c07e40a18a221f7204fc0650395022e12a81470455022619184da80f3058c095407582c604b2039c3d707b2267c41d83b31345019e2bf8169194e333a02cc57f0b65011e117823a801b1144002400980ca0722002c00d000a0b9c0078005001a011c008805900122d1427182950bea19240334009801a001416e857109ae04cc2b6852500e615b429280050756002400784f707ae0f644d58841134e268426284c7025101ce1a687c280b315c416e84d705c60b440078047002215b4584835b15722bec57a8af9098e0a2423d85250a36138c38b85bf0c7a115a023c421084a0b8c584400d800a0024007804714a610840088a450512054c2b68a3100b208c4513817b087a069c292851b12a201cc1a88a37108e18f42df800d08f628ac0368a3e80e724ec1128a2c80b30f741ed82af147628c40238a53001e15c42b681ad09b2132402c81b30a4a016e28d887e80b3132421d8421002229141448157028a27dc058802f0f0e18f42c582a506ae0164524800d069a28ac4b7878100da084c51f847b0d9e16fa02cc01109c62912023c64305c228da006c17d084218ba002c567000a156c002800d008e15442aa8aec808f2d54011c55315d10036002857109b2003c2b68525001a1324569851b11da08544c1400d808e15c40ab83d707b223ac4f189eb1302003427b81fb13a60ad41a78923004601b40fa404796aa2b2c264851b13d50036006884e80470bb4021807f0045010e59783931689008e26488eb0f22084c4c0400580120014011800f0ace05342b6855f00860b7c56f8abf04aa14942aa851b12ae23b412c89828087190c51b82d71485008e52582df16690016004830f086a15c42b38005090e157c26e84a8800b001402c8023029a159c12b800f0ada14942af82e5145628cc51680471461008e1728a4a800b003c14184250c86008c1698c8b000e00140218b27151a18245748aad08fe139412585ce8087109402d84f7056a010c14a85ef0c2e146c27185a71579016e0cf8425052a17d42f886490b1a307202cc14d0ace095c007856d14f62c0456b85250abe2a8455c80478aaa092c28d89568047003c65985f50be2322c324858d033e008c3048acb0a3631a2011c425004613dc15a80430a3600ae27184f50aaa2ad2011c42518d20ffc63e4009801e0f641ee800900da008c1678485058a0b2c15f8059008e00ac5468a7b196629dc2fc81270b56027c03c404780de003c2b8815707ae05140a683d9004e2c0457c80b709ba029c26687890f1604d41d7872c80570f641ee8485057e016416582c5059e003c0158b3515f232cc56f85f90b56011a015c2cb058a0b3c007805b005632ca02dc06f028a05345808ad7026a075409380a700de055c0a280b70e51011e0ea812700f100ae2fc85ab03a2029c67e4023801e00ac210800900da01cc03a801100b602240078009005601cc03a805b008e1084011405b8022100404584e30842009c14e85f30c9e01b454281d714aa0b0c5984047802201b402d808b09c62a140238b3e811700442718afa80b70044210806d00b6022653d835b15f605f40eb847d05121de41618af880b701b402d80a10111016e141842102fa11f402382990bde16fc21e843b08f1) (ReplayFast.packedGroup 6 0x1eb21afc077016605dc499805b0c9a01dc19d835f01650dfe1e2863086bf0dfc45886c3118e161463183c3097e230c1ea816704de12ac2b588d10cfe225c11a84fd0c7e179c31b854b04fd0cee03b80b306b60cea08bc339022d0d6e1df86308677016c326807701660cec0bb8093064211641fb8c4500fa014434c80d581aa0e3219dc0f900b6193403b80b302ee024c190845907ee311403e838d0d8a035625f856b18c60354606412b8aca15ac19a84ec80ef01dc46540e5867213b203bc64d0c8601dc05980930f5a05cc02886c300fa03946378383118901de32180770b4604ac4678371118d04ae02d84bd09761934095833b0126160c458816d08f218ac313835f119e0d6c13783cf0aca12ac27d82370c6a0a242a5863f11c61ec428a855c86bf15ac32687ad0352225a19dc6c3083904ae32684bb097a12fc02d856b0256122419d8625035211fc1af8371116e087c3a2435f89f60c441af821f02da1d1423c86518c7e18aa1afc2730622160c1e7856509561cfc45b816b010e089c0718479056218ac313861f0c6a16241af8105073a0c9c1d4c3a9117101de32184bb097a12fc02d856b00ee19441b786ce80ef168c32180b30126160c1e7864d0aca12ac2b588b10f5a233c1ad826f02da05cc0d48c7f08f2225c16f862709f608dc31a82890a9601da328c651083a03ac148828d06d9190e32186710d191c5e2b585248c4b189410f86c10839190e25d84bd097e016c2b5868d06de190c20e86cf918a0cd4079c36906ca03cc155468d8d1a1c3c2d186ce8e1f22c411a88968d9f05a42c1867b112d1b1e148828d06c91a3632686858ad619fe0c7822c8cfb23bc44f467b81be0cfa338c373118d196646583111185195e1d28cbd195601ea328c699083918fe27e80e30aca15ac30f863e8c9b12e4151464385220a34366836506e61b1a31fc35f064e13b2317c33518b51896346841c8c37186c0fd86128c331d2c10388908ba317443a345b98c32221a02dc05b0c2216e2310c4b90c25186e30981fd0ebd186610387408c2f00240e4806902e5184e47b82130ea1184625183230862137a305c069039107e6305861103f607e443c461192060834433460b9126217c10088c08c03038427c86008c13099c14446058c1207e4302460991fa0834431460784ce090c312460583f621ca301c603041a07e447b460390c207ec43845fd8a5e061c2e745f790b222c410088868be31c840fd87248bdb22cc10388888baf1e9c10387aa8ba322ec103888c8b7306042dc45bd86ee16ee2bf83ec8407080c2dd85bd041a07e43a745bd8e7e080439d45bb84061cc439981fb0e69080e635820f040516e602d84b90b7216ec3a881f90e6d16ee02d85b9097207f410788608b7321643a0805b0972080e10188868b6f30e407f45b391d620442d5c3b304d20a822d3c45905ce18c22d1c8cb0622082c25f88c28b33037c641459581be04da2c8c16304be31522c5c58718ae05f22b0c57f0749016e21a805a86c313e41b0454f8fbe26ac49b89a5107e332c13285d30a43178c0be43a582d20e9223cc58307d90e9666583770bad0e661d2808b0e920a6e14d88bc865711e41cc832b117a080444745178802082c466451598fe0b7c0b94513842a1f3227bc4f703fe08543db44f78fa607ec3df421d843a27f2278c0c301ed135e10a8311083e12fc4ac42cf8b060b3c1f644cf89f6037c61044c781ea08c2262c01700a512be1df8c06891322cc10f8742890b0f3405988cc88ff225410f873c85470a8c466447987320cac42d445982ee0c8405b4331821616dc65b42b58a6218da152c331056a216c152874888af0ea41e5445386e627721a2c44300620d140c54439842a085c3b04433823230321e8c58107a10e961d28215042e07fc3a743e598162f742648bda834b0f945b881a516c90f960d781a3173d0f460b38c36879b0f441e64331866218fc1f244018802107e10a81ff11ed10164d587df134a0ddc4d6895f134a20fc1d982a087330e640ff821110c10ff61fe8403842a08444384401921207ec4af43ff823e095a1ccc39910ea07ec43243fd90f608344af43e7989a012a1f2c2170e6d0d0604b834086bb16040b3835c87c709fc2fe851e87a3085c10a875e879b1dcc109895e836306c43eb43a58b461d9c0fd8752873308340fc88fe86630cc431f8738814302844e643978afe05a41bb83ec851305b41444303860600ec15540b381661d021cac8cf048622c21aecccb131209fa1adc0b30f5a01443a04359846e1ea21abc32118890d2e0bb8932868b17143018670868301940f8433f990a0fb219dc7ab043e1c7a195c32b0412086c428432b90ae08144424301829e02c2150c94b188205f2144c587193e05f210ecc710089082e4588209110d068601789fe825722fc10f874a81570f1c2ad408b8116082c104873e8117221410f873a80b7016c144821d03a6076c0ee840b0aca15ac218855d0a4a2f4c5c88bb5013e01940e481ed17460684055812b03020a8411b808b10d504ae0c088748157076c0ee8b910996085410b849306562fd43b580ab0255087602d821d051106a60c781a8843b15942b584310aba149410e88bd11d623a42a9843117a609040c0885a843b0c042a9821d06030604180421d8862132c21b833b0302087219dcbf50aa2)))) (q (q (q (ReplayFast.packedGroup 6 0x23c0ac80b101ba00fc07f429b876e334a02cc3b30afe0164139c1dd196d0936148828f07421b62113c7a3020204ac1938339199e0e7c48b4211883e019a088c48b038d039626080e381aa100403340d581ca09341ad805b0972019c07180e5049a0444106887d09721c3406a41118972257a06ac17701260c8422c807d188a03541fb40e581c6044425c89a481c7038c12683c300ce0854088895c81c7019c10a811101c609341bf895c81c7019c10a82110222016c071822706b612fc2b2856b12fa20c4379887312ce25fc2be826b18c60f54249867f125e09cc29880e484e713ec1398565095615ac31a86730ab20ec4072c0e512f1089e033821512b5038e02d84b9078a019c10b82150222038c3b2876b0e56318c249826b08720efc5ff85650ad60ec4072876283ab0edc6214111822212e43ef81110a26019a088c4b9022226ac0888067042a2582088c067049a075415a829b0562089c25c82c906ee12fc49b895f0e0a037c17c803f07a2099c13289ad02221e7217cc95f01260f7c05c80b5053204f403e879d0a9e09940c2840518e63252113c4b9044d0b2611e82431261089e49b823d044d0ad60ea84b905360ad411e82430d0a24c215ac30f03aa12e41588227844e24da158c685053712e413fc3fd00cd07560338403042a075411e86851251075603384d7042a09fc0ea892884ff019c3428402849b12e41e68066845308a40ed81cf175d08a65d581d317a9089e0b483770afe19ea105cbb716f9065e2b2855d05ce157a09cc4930b06065c316851b059101d60b183eb0c5618a42ea8539045204e403a41d582d20ddc2c1867a822f0eec08b41878aca15ac49580e5125905f611e82b082471a7411e86de81d31bdc10a871881c7038c37a82130d29038e10a82170d1d01de37c82150e35019e03381d500ee032e236871680cf233c4628067019605d425740cb918a019c02d856b03aa12cc25a80770416089c091818700a203a412684d3016a31fc0418091011e038c36680ca8247016c03388c503aa089c2b584b3096a082c03b818700a2093426884d318fe0244047827e81c7089c2b584b3096a082c45888c702da09bc1e786c3112e1e8c11b80e30c7e179c315859300fe05f44a58123100d09fe1a6834f01960a3c174424d8ad6324446588c7116209bc27c857f079e12ac36188970f4608dc19d863f061e179c315863709be12940be894b0a9a2342113c56b05fa0df436387a281d301440748c6e8417232c3618371083a0bf446341f98b7222c203bc0770bed075610588cc8333220c103873c80cf019c462835b030f22c403b85b8826f12cc2b283a4820f13ec06f82750aee05742e985890c6a332c09b81070bf9044e02d87a280cf1eb403388ce822301fc1e48cd90226044460682f881eb0c8c03f83c9094a137c67182ee80cf019c07a856508fd03d6105839d11b5019e105807700b612ac2b5806711ca22ec36688e7096e160412181670f46234c1ea8187022a22a412e827f0bc609c427d84f91136238407a822e830f0f5427088bb02ce090c2c0826f11ce223436486cb0956203c134827f0bce17a42f185d50b9a066444d80df09f60d7409b81d504e218d40c381070a5e13bc2e74199811a1594255856b045e08b406e8147030a07540f481090376095c45440678416016c1138067048622f446080d90535019e11380d900ce089c1bb820b00b6093446883770afe0f3c0cc826f0b56200c27d86a30f4612ac095810110160ce431f82b5101906661bb857f02d2201427e83b30689019e11380d900cd03c6117822d01e20662033c22706ee019c10580770ad609341c581f90da20c8c23cc22f027e053c07683a9817202dc03e8c0c87170ddc02d829b0b56201a14dc3770afe05a42b2856b0d8220143d183b307d204ac276862b116e0c9c30f8cce849b16cc45e42278956089c33e83a9022a2344126857f079e226427d88b5114e09c42904115822a11e2113c48900ee082c46d84b30aca145419781c706ee12ac113824d18560e2c5d68cef1781093645a825d114d089e1bb857f079e30ac1c58ac3175a2f0414d88c1115e238c0be824d044d0a6e2bf83cf116a229c14d88d48a2b0ea4244c24311690ea61bb88df116a16ac40443a588f2094c08d81c8873711dc12b40ab8aca02aa067c323019d0d1631583e8819f01fc05b80cf19a102ae25280aa85ff0c8c05a406780ce1d02158c1690b7a1e84244429b8a6605f4113c4f90c75019e03b83a50a2a17440b48203033e082c02d84ab053612dc2f68087062616f431586270cce183c17f80670cfa0d1424482071129019e03b85150ba205a4105829b096e17b418985bd0c4e15fc2558377044e0ac404383cf0aca15ac2a58243110a09d411780dd028e03d42c488b700ce0c9c1cd83a88a9715ac03b85150ba205a4105829b096e17b418983770afe08bc06e833e8a2b175c38f43a58c3222fa1a2c1690b7a18ac1bb857f0d7e220c3d183a50c7e0d1227ec6c1112a1e8c31f812b116d12261bb857f0cad11fe252855c88f3159412a43c5890612a21cec565078e157a1c1c44508dd082e03b820a86bf222c10488b486970c8463f433b82da161c1b8865107d90bf61be862e81670e7417e407780ee12e4466407780ee0cec1b7834b01650cee19d8077016605dc1af8933070a) (ReplayFast.packedGroup 6 0x39637b82350dc9033e08d8432818f20c44a3826312fd02ae06380da811b033c055808d01ca0dc43f640ab819e02ac22980e8819f033c04680e506e21f3c10487ba811b0ddc1ba808c819f02ac0748373019d04de5fb84c917e904b604a8306825716041f1411d812200f208ac4290341044e017802d174d044619b8368821305b40b181690f29041e1d7899281eb04fc18040e981d21ff2078c9811066098c4a440e98faa08243e040e58fee1f4410487bc81c71f643ee40d58fa2057441840a183620282067c91b041225d2046c08d123102fe21489fe8157279c4be8209123d02364ec820912e501ee24581c880eb01d413f807500ef12e4301806680eb01ec03383cd001201d402883570ad6016c004805100f601d41c18c91011a06e40ce8091069501d600480ab00b6019c03d8075042a02fc38a8076817f01440498c7f097a05cc1c181b906060c3c16f856b035202fc03b80cf0e361c6437182370c1102fe1b78cb513560dc44cd40ab80ce01ec2004075801215ac64880ab001201ec02d807511fa1bcc03b4075801202ac03d806700b602fc03a80e900ef01440498173070606e403e819101b901d606a857f0012014405580bf012631fc187817300de01ec033805b09560e0c14c81b900fa06140c880dd0dea01dc36f86a904d60ecc09c84fb00e90376064802081ab02ac05f8009012605cc0288c7f05be033e2b282dd0ab502fe03d821111fd02ae03d806703c61002046c445089a06e203dc067011a00242b58c910972019c03d896103f6242a03dc5650ae615c42b5807b064a002402884b9096a05d405c8091033a06e461384b30c2e019c05580c90452334436982370da902ae03d8325001205d402880b919b60e0403381fb01921bb4668407b80f6019c046c62105f2019a03dc0090ad6324425a84b9096e15ac191805118fe053c0488c6f033a035c06481b918da0e1c1b6829119a10026033800901aa1ee40fd87cc80b304f4654400981c6002403380cf03f62582004c0090156033c03381fb12b5002603380cf03f6002402c80d91059016603380cf03f6258c0048067019e07ec1648059064a1a04417405980ce016413081d9039e033c0fd808d001212cc16480d500f605bc191807f08ee0e445bf407b826e208202cc059001212dc03380cf03f60b2402d832300f620bc0b7807f016e023c14f80bf05d501ee02c8067019e07ec04680d50aca047433c807b037a0e445d8408d86ee25b203dc06703f615941ff894280b30b241918009096612d425b8067019e07ec06a856b00b20f2c0b7811500fe11dc05b80b5029e023c05f839105ee0dac14b8943037a2ef45dc8bbb05e6256202cc3bd105d0026164800906b6019c06781fb12e2019c06781fb00b6035407a815d0592002466e83ab0aee01640bb84b3064a11dc03d86ed022501ee1be894480b3093c08482fd0bbe0774625400980b6019c06a80cf03f603d425b82c90ad60c8c004805912ce1bcc30287a301ca25fc03d811101e2251a03dc3d50aee057413a84ab03aa25e4095810b0a6218044b940598592016c03380d5019e07ec07a84b701ba016437c89690f4602341bb857f04ea01ec088894d01e306f45d5407b83aa25ec09582b501c225da02cc3770afe0f3c0ae806703f6016c2b2833b07660fa431586270c52195402c812d0f46159409680f109c2199c2ea84ab00f61654665863f084605fc0f3810702561bba06ec3770afe057425b8067019e07ec13a805b0ad608f40c386f912d224d43d1808d045e037408082b5067225ea0c3c06703f615fc02d80d501ea0b242b283b307d218a432a805901e204b6148828f0de20edc1d040f18ad60c8c25a87a3030e04b409f814f01da0ea4078412d8ad608bc0c340f584be09ac09b894c80130b241918067019e07ec06a800912d90396379823d08f224ba004c15d096612dc03381fb0aca12ac2b5857f06ee25944b8808d06760ecc4a283e90c56189c31480e50b5e173432a805912d6047c12b81bb00120ac40f480b5027e061401f82311986037c49540e58aca15ac11e892b045e051c09f839a819f033c06a80e51211033e06a890b019e0b2406a812d015603d440b412d819e0b241e180d5120e1294033856506ee04b4121826505420eac2ad412d815623e2067c0d5121604b416480d5019e20ac1ad8818819f035411380cf1219089e06a8906819f04b416480d500ce0ddc11382730486099c2b282a1075a0eac12680cf102d09ce36a8815019f05bc067422781aa2412096c2c901aa019c1a2822719ba0eac1ad83b5122a05742bb826b11f22444303810b0bd217942da865504e604b21bec41b064a05dc25a8565191e095c0a4811b0172169c606847309bd089e0ae806711fa24842c086070bce17a42f1861f0bc2244c02d86db0f4612dc48783d50956089c479827109f204ac48c42278db61e8c0ea8227076224721a2c0d5121a0ddc2bf815d00ce016c13583b307d218a431985390caa17ac02c860711f61b543d1834503aa0edc08888f1176616440eb8cde868b05742bf837707660fa431985eb0c0e23e219dc3b3049e0bf42ef81dd0b6a1642193c5f103fa084c3db42c981aa0b2217ec26b049e177466f42c980ce0b2417cc1fd03f61d7a164c61300cd075608f81d4856b0ebc0858668856315cc2b881c900ca)) (q (ReplayFast.packedGroup 6 0x1bf419680d701d60dcc34f432d8dfa0efc38142b784de1baa104c70b01361b6a075c6ff06de03ac15b82090d3e1c0c1bb870684130efc37e40eb851a0a4407541958856109c601408b8d861bac146828f042608540fd86910e0a1b5c0ca832301261bec045820904ca1aaa192c27d0dd500c62218030863b0b7c05c43058012321a179c01f0032007415842f185160a441a942e38d4a190435742cd841e1b0a162c28f052214ea15cc2b907620ecc38842b98d660eb435840eb81d60d9a15bc5030d8d026e25f828d051e026c18642b3896e0c12143c16d04ba0a1a14dc737042621c210cc21911610a5618d82aa8507097466f426d84ca1cba113cc63083a121c0fa40b782ee0fc417380b68363120c2438c8681e303c40d8882704d225520d8c25b036104462818110844715ac2944137981204da02dc1f70cca016c1e241df890e00a40e3806903ed074e1ba80e10b6e012a0e6c09303ed065604a84b7063a171a0bdc487013d04360b585ba80171394005404190b21d0402087ac81830cb4673405d88ce0bda01ac18f03ed008e1d8833080272aa4009802300be05442b481550286052c13c8ae305f2089401a82e305c2291c5a7855d03be154c450403580be050c0a5815102aa0be4112856f0a4e2b8c2b4827704f22d1c2af8555128224d4493824304b61f2c069881e8027004c5a78c99150e05440aa814302962b8c14982f8802710a4141827704f6074c54381cd164611ec5348a47004e065402e85ef0bf217d42fd8649057219b4178805f02f627cc1368aa909ca16fc221843d088210fc5898b4b006a286401680130182043427984f50aee15242a88c970c71074e214805f04460a740f28c1b0b92192c0e942238be6193c0e9c47d03a63064571422187b6328a104c16f00fe33b20ebc3330535069e66e832505ce136a0ccc0c106ad0636232846b083902fe2788158815304e4113408b97da2fcc1798bee8047008c583808b03ba074c2ff8a3481172adc0cc80230ae602a4045818d011202fa0c6cab700be09e413d818d110502fe0118ab70332022c0aa82790b520824534889d02e608d43d9408b8ae609ec04580bf19c20ada0ccc05f04f222540c6c225153d02fe13c827b0c3208dc0cc40a98ae609ec19580890405008e56a8c9914f20a4c55b400f852a31ec0df400b887a08940d3845b0c7a170405d818d00160882006c005001e2c040068125143a0e2c01280a900462d54645819f19aa0112011c00d001e2c040928a1d01520e2c21880bf033e060a007c00d061e15c40ab83d7028a0f7401182cd059602dc0074023964e008c5aa839b162e0034179830f0ae20f7426d84cb1315008e172839b162e0034179814502ae003418780b714960f74053876c801f136c18b400d966a00140068b01001e2c9c03682c7151a292c1628b55085206540eb847d0be6193c011849a801f003458083d707b6003c5258acb08560e0411185f50c9213cc288851d16920acc1c3400f801e00345808ae908560b7c5aa847b03b61fe414e400f801a2c040128125143900361eb83db0ada00340078a25191a035c5a4852701c50e6e1ed83dd06fd0e5617284da87170f6c1ee802d005e12021c1cc7b00ed0e062728aac85af0b5c26e437f88920a9a08fc11f0a8a0952183c305060e15ac0a7836c86fb0c14183856519610dae08f8c928617025418540db888e141c20e4017802e036a1b0c13f06cd0d660da8c4886af139c110434b82da162a1a3c2790a0a15d21a2c4b9053d0aae01d82aa8677119c230841c8557113c15543398a160daa180c4b90cca0c040f943378822102c239432f802a025c0cd8664860713ac27485748603025c0e542fd863e137203cc26900f10be65638ac502b10bde28084ff08390b76281837b0a45012e070837506c1000e1fd865300050126281836a8003012c00080488067008463c803303ed0b2603f8484856b0a3c1458419081e12a417442b18d860082156c409082212a201cc2ad0072171a150c56509b10a7e23684dc843b00bc2648421035e08720d8c25d109d031e0d880c6815704cc05542998a1219fa08bc53f022d0a5e2a0832e84ff143c263421b89a2086a02ac01700a909d604980b084e71964466426390ae1e7c121885c849f0b6c2af424d804a19da055c347015508a6324807789c613d2004c00900ee002413f421b888a10b423842058452086c37a82050da9086e10d82010db908a635e86b704121ae20dec623004a0f9a004c0090aca15720d5c1ab105a22c412f894281ab06f406a42278cfa1eaa0d5c1ab04ca096c45241ab900e096441141398cfa0d643da4109827206aa06ac10901a907560ea881104b2209a09cc2430271084611b82430f8d03a61ca87ac81cb03a4072400980120b6c0f4c5650abd01e608583af00f100260f481250011079e4ae81e712bd00260f48051001107a60cb80b480131c5c004412386d6038a074c0e90486048a0f3c31112b10756132825b1155072646583770f5906f6084816702c21e620d8c1b104ba09a441241b192a6096c42641ab903a08d43cd40e581ca1a820d4cb8501462db2018c031031906862b283c10abd04ae27d8237025506760ce8723048608f43aa419d8ed21c9c11a875a830f06c44ca417f869213b20bac4cd035504e63ca82370f2503a609182370d35) (ReplayFast.packedGroup 6 0x155456d4107873600940928a0e80db04b4021810700d904b60a9814502ba040c09d81570ae207dc2b68231026a010c1d583d707b60534293846f01c6104c17c8139073204b416c80b082bb15b40db852708e904e61eb83dd16661e3c0f38211042a04e209dc1b5026a15b4293844a826b010c1d5840d085e04b2083c3ab0ace27d2039c2d9072901b606c83d707b2007c03983af075a210a021c5670756010c036855a8087010c083848e80db010c083848f094a0f5c03688d9139608544b6410780860f5c1ec8107106e2122083c3d707b20ecc1d889c280db0f64083883900870f6409d804300da237c1d688d680db05341d58145026a04ec0b1804300da33640ae83ad0f06084c4b8415d87b22724133896a80db228c1ec8ae115be0b1c16f8add13ca2bb2021c163029a0eac0a2813507ae0f64021816500da2b7c163815d15b905961eb88d880db04ec02181650ace0f5c133826102d20e4c0b3894f00da26f20b4c3d707b225e2021c16302760eac0a2814d114604d41eb8ae1166205a416382df0086155c4e7416987ae0f642aa89e082c704ec0a683ab19b2058c1eb899482cf155456e416587ae273a0b1c3dd02c60eb44db83130f05058e1ec83dd0efa0c4c4d8413b875604ea0aec393138504ee2b3855e825b0aa41a94121831e0a640c0809b01d6042a08ec49f09460132065c0cb053d04460b38581099d043e40d8795106205f441a410d88be0fe422e4007800e089a085c00718450176003805c820b001c0c640db800e036a019c0070065040600382f6819f001c06740dd800e037207fc007020103f60038cd081db001c61f40eb800e318a073c0070cc503960038c5081c3001c29b40df800e303a059c007181900860038020809b001c20e404b8af6012a00cc04d003102961bd8110813703b41154095800e31e2045c50901cd021e11a835c80df02542e340318856009411282c10061007e4d4883d0762267a00ec0070a82150c19d401983220472003c6c3000e08543754007803e006400e80070562022c3828c8901fa1baa003c01d003e00641588705061e001c03780eb0dd6182404d4007810e1c2400387050196277c045c0070116021e05980870d761c143488019082a066c45686eb04021b5a043c2f3010e1bac10686ba81370c7c381408b88da1c12037c0a5000e037c375809b0d3e03ac04583850e06161c0b683250d8608540fd87050dae11b40498c65068a32040b981bb061e124403783ed03c2172c31940df803e006400e86910dd6084c15840b3859a1aea052c0a50d761b8411986ea814b001c04d8c770d3d026e04d86eb042a0bca04dc09b0dd608fc35d8087800e1414043870481371bac11a86e0810f11b429240858a0a08c2041c5630abd01e600484da80970a0c341894a800f001c37e402f80120732003c70701ae001c381804b005e1a7c187828d052219042bf80eb010500be017815d00f100be146829100961904003870300f2058c1478085060e021c017857f01d61a7c041c6e101be08f404140878afe0f3c18b809b0d22189c0b5869f0e0a1c0415b86e10df6183c06f84fb095a021c2c480b30c69021604286ea813703ac1cb810d0d110216187828d0522012c32080070e06039434f816d051a0a44320857f01d60bc419f408382d20cfa025c00700f20a2c148838f078e0d4a003c00700f20f0437f828d05220de41b083f2805f04b4382400781ae1a7c03c800702c61c02003c07901c2036427c83d301d60a341478205000e00bc09d86eb04de160412183d101fe074c2d685af00960f040d0855f0a5a14f431b80850b12020c17d830d0dce096c356408582160412025c6b3056e1a4c08580850b1100be0038079021e1bac07084f907a6151c075858102ce03fc0e9865f0b5a16bc2d8842308761874667832900ee196c32e86490b1a00bc21d826f050227f40cf809b0d0e16fc29a863709621bea017c58104de13e41e98281098618e429a8687080d001e27c83d300f2151c0758281014a16b42d8861d0cd6333c0258329005e048404e810f0dd609bc2c0851f035e108c21d816509ea196c330865d0b3e163402289fd000e12b42df85350c71048630e8ccf0652012c07584f90a8e1bac2c082430a3e06bc21184f50cba163409089fc814b03ac070810f014a1baa102c3550621043e12186ea820b04140878c730d4d0596211858f0509058e1dc82c482bb0a2c14784a5078e0ba209dc15d02ca1a2a01ac093006901e606b807881fb07ec36b409b851a026c09d820480f301e406c86aa80f301e407e8702810b021c04282088243087c34840fd8242007407e8081077e0c8466e82b481fb103c20c828b051e03f425483bf063e0baa07ec28b051e0efc17640798d3e1c2407e80790dd603ac1d9857902c60fa43148539051e0a442d582430e260dac43486e880f315e41d980eb02c60fa4314853900f21baa07ec0fd01b21a5a07ec0fd01b21ad207ec1690e1215e41ef83cf01d60a34147829101fa16b42d7861d0c560e5c1f4830f0756036417182b906d618541d0837d0d4e051c2b186ad04e20db417a804b0d5d03f6146829101fa1904188c3df01d60e3c04540fd81ca05a407580d901fa037c35242f181be1b82171c28d052213e427d82e281d703ac1b782f10df904b6146828f061e0c4409686fa81d7))) (q (q (ReplayFast.packedGroup 6 0x1616f8001024a01640da8047197601fc0b540018002186c00084010646001200fc01f17a101ae0ae81fb00d502b607e82ae800b00040024053833206840fd82590e99001620080cb00ea1372000c001000a002e0b184d8800300040b181cd09090006002816309b2001402980ad041607ac06084850366065c0c48173001600040ee8b91171e132407d87de818312140028053036602b40cf80b5052a02740cb80e503ba2e2c08a8b8c815b00140b184d9000a014c10581eb0326064407681b3090a02c40b781aa80a700140b184d902c60304242819102c600140d98193031e014c0f580ed00fe07ac13d849d170202b404e85c7026e31fc155895f0fbe24dc11a816c80a7058c02980c1990e1212029c1eb0326064407682c9035500160b1800503ee073404c80c10206014a060c1b9000b06f40dd8181031e06440df8005184a025c06e818300e2127c0074071833a084c035ca590f9900160de818102c6121c00782d70009003e0808524800b06040c981eb000e13840c8816700d603b45c081bd037e063c0dd816304f6071426e80bb061e121c0d984c1018a0b6c18f82ab000a03640698391030e2fe45f38bcf084a003a002c19f020e001407c80c102a6084c038882c81832f4c5b38bc501460632002c179000a0d54060819d00e20422060cbd317922f445b38bc7179a0e4c06041079706041c5c841c589c207640d580d901a613044158391030e2e1c0838b96837f06cc0dd82fe837b058c0a48163037a321c1e641bd832606ec0c58485030203840d9824f016906ee0b181bb008e033608580cd0ce906ee03081930322059c0108c87035f033404040fd819a03f20d6c0cd021506863ae82610ed5066610981fd11e20984481419796ea07745b0416982d215720cacb7903ba2e920a4c1f7029207cc0c58c7303bd05ae128816b042a07520c5c43507c103b6076818b004105960b2821303fa240c135881482cf00a4010416582ce05920c4c18903b607645c4418d884a06f20c1c183039e07645bd40298052062e08c806c83132e0c0ee8bd483072e0c0e88baa82db2f2c5b38bd317aa2f245e381c5043900060008bfa81cb2dd40728c0082d705ac0ff816c82d705ac419416d91e2097c40a416b84d6097c4c08b93129101b60e1818100d9016e02d829a82d3158c292411382d2044c416416984ce0994421416784ce09b2023c093008d0596395826b0ed5058e2b5852500e9016e106820f0ebd011e02d819703ed01160808046805b00b401280450b2e16842e085f903160fe4311411384d6258a00fc01f022624340fd896282bb23dc3dc824312150566231842d00d9055e308818282a71d5c3ba82370ebd0536231811c821f05343a041098212043a0a6c8c30626232a0a2c2370f9904ee2b7852682731ddc4c78313135104d613e8934825b1994101401d84ee0074015411b919e231c1b888ca82270ecc1d6883a821b046401041078a3606fc0d6865d0b1a0432082c46d1901040e064809481db070408d8c9b03e903965ea851b17861394072824d17d503965ea851b08a2002c5fd852b0002233a005c437182500063e4819f001630040928b7517aa00042e285c30b3e176428e810280031f240cf800b180204945ba81b5174a2f5407d8001044a2f0a000c02d031207f40fd800101ca091a005c5190f9203b432286470b3e176c5ea810316ea06cc5d28bc30846002a081c0fb0002084c12440ed8f922f5428c810d0846116c21e8ba503662dd410b821501f6000412480e58bb21672062c4b70632171c184860a817f01ac00640ad815a01da002c005017d030e00284988177001418140a1800a0d1a03bc00501d9011e00280e48087001461e4031800a030a015c0050ae900360ac8005800a0494006401184d20d2a006c07701420044015800d069a055c0a983d707b605140a6856d0a4e010a008c0bb0ada149c00880a102a6011a008c0a107ae0f6c2b680110176149c01840bb80ee00ac1a6800c802301dc015800d069a15b40a98005036a08c403b802b001a159c0a680bb01f6299400880d906a22cfc12a8aab15ca2bf4271822504fa10ac06289250c1a206a05dc0a10ada054c00281b50462149c05481570ae207dc0cf83d707b6051427b832708c6027405c80b10736038c24a82d9022606544ff8afc8143035c03bc0bb00ee054c1eb83db028a15b4002822f0f86040c050823b15562b940da8a65044a09f449540bb805600342b383d707b615b41ec85250a4e0044276838901a60f2c2ae84a1020a312203bc3d707b601dc1c48077140a00ac00683d707b2034c0088005191a0f2c5608ab90a8e10ac0128383053901de0ab815307ae0f6c0a2814d0ada149c08180a105f101b6650804c805700ac002404381c60be2018c0e3143500ae021806d069e010c06c802b15720eac2b3815307ae05342b683d906b208c452f8aa10abe2b5c12a82250aaa031c49f83af103d00ae015819f189100ae09283590856010c0368343005627ec53186230bea192403b855514b900ae015804300da0d0c083812d0aaa10ac0188a17140201dc112865b01760662018c42b0c4600c42fa8229154d04b60158107153a00c4504402b80da010c21583431582049450286230bea1924015410787362bc4215806d0736010c1a18b11020e0a742fa864900ee) (ReplayFast.packedGroup 6 0x21c03084a900ba06c40d78094810f12e41e24059860a019c03081af00b102165ef8555179d01ee04c8032800706d40db800280f300040c280251196225c46787ad0612043c2b0400580020012034c8cf112e22c404387ac800b02640288897119e232c3d680051199008e01188c8807700041af88da804300ec010406380aa0db201bcc25006e07ca02dc48b00b5006600c807a80bb0ab4052800680b707bc3054047808e08ba022c0e7191e02540f84017832607b4022400d801a005a02cc09503e90036098812f001900ae2b1856b005501562b1856b0ade00aa001c00301920174013c051004b00040fc401580d202fa001c0030372005200ec113013d005664580268007000c013801d08da10b424f80cb00d9000e01384d500a2000c0668058800700742318027023a000c415846d085a1354228805101020b9c24e806307ea0fbc0ad813f06de00040628015112e06ac467812b11610076013801d00aa009c21680c0803b10b42688051093e00740124055804e135402d802709aa000c02882e701be0fd2013c0d50007009c0dc800100060144044814f010a01540d2885880eb1c3c3d64027800611b46244025805a080a001c003000203a2001c02500061354013805b819a014402cc0010e81009e001800100a21d04013866f110e081c4584027885a32ec0bd83a7011e043c02d8c488007000c012c1b9034a0282001c0250002009c03a830f00b21304001838f04fe016a020c71f0e961d1c0be873c800700045b78be3170e2f3c051807900060b0c5ef402780ea009402884c100ae0e441c7833700822da45b98b5f10b2009c10180890b360c64180809701b2075c15f4075804a114402880cd00021d2c38f874705de0eac03a84f909f61d1413f873c804b312402c80d3004a0e3c13f8001061e016a012c4c116de2f5c5f1802500020b1c2cd8bd8818308ec24f80ca811f070c065405986de015c0dc846d0181013602c804d01b6023a06ccb9d03462daa02ec4b9021500e601c837e80af0374070852b01c2014402b80d9043613541fb814100ba07d410140e180ae038403382fc81c3015c02880d9085a135422583f701bf050404440d981b2037600082a281b3015c06ac31f01a7019c26d40a18002216202ec48700b9015e02b809981ae024600088c480af015c624852a80af000442c80d301223124000809900ae2f82048cc490002034c048822318ba028402a805101a9024606980510002024406ac04116dd034e62480010a56022a066cc5f0351032e023822c8173024c30540ad84a609540e0810c814b105c05240a980a20cac03381cc811304b4152405790b2233c22a88cc8093012404d405580aa0222001c557024e000a02ac0ad112a08e43d5403380ce015465f805700660caa052c40d0951027e04f88b080df0c6c037405780a2015a00fc051003d027607780a480cf000403340918132098a03cc07918762f8a047c0bb06d101fe1b7812280f32f5c5c38be317b210a401384970ca61d6202ec05d0a4d00f606f83630079014e46788b1046e225a028c32302ae014c0288c7f011e024406e405380f2014a02dc7ad019a232a029c00100fe0d6c45a800100fe0d6c029809d0172336c02d8323185602a446e84510f5e2264088803f016a019c0d3407f80a600040748053013a02e400080cb064601fc09280b4819b233c0be889681730c8c05c4053819a0c8c02940cd88da055a029c71709b900ae029802a80f30c8c03c40cb900e234446585ab1161031e3d688970b32232a062c49f008e08c203cc4a500f10306000808a8173000403384dc815b08fc11987a8813f23441348806813b00041b78cdb0115026e3d686711195026604c88bf047e1ed204cc241048a1eaa045c1c9119d022642b879f046a214a03ec8b10512232a00ec101003901d61bb831480e30cbc0e3406d80da1f840a287c480db296411a8243127101ae079814f0b8d016e1c7835b0719016622483388087010c02c40158a82095a004c015001100de01b819a80b3150402640538442142c02640478a1a1424026402d83be07ca00dc4870099002600d80f6800b05d42b04001800200140ab805a800b0ff4000c02d0c360014023820b00020624016800908da01d40da8665021601a404c809b01ba01c2023c02d000200242368075036a033430d402d801200042368075000a0222014c0e10ab900260048484803312ec075829703950026200809d000a00040da812508a206040cf81e3074e073416a80930ad612ac2b28075097a12ec07580090a4e0dbc00c809f016a02b40b98459061e03540148197032a00b4023817f1449011e5f581dd171500a60ed80c7059e03c200cc09301da01b40a384ed00320d8c1534005800206d4002804709a2118c30d866f0cca042c0348028808f1214002c005000206d40928181016a135400f81cd0801007e00483c4800b000400280c1036a134423180c50c350016000812501721354029805909a211b40da8047000a01f40a682d305ce01fc252808b017633741d1806b0042032400f406b80b20e8c0488c7f003f01ac00f40b9800206d4023840080a7050c0aa80b8800b00040da80050182134423180c5029a12940b2829700a503161a0866f0052042a060c001036a06041cc81490cea0f141e481e8800b001403f84a50225)) (q (ReplayFast.packedGroup 5 0x321c01a8001061e02bc02780090166027404d807511621614063400985ba0022014c07507c9009e0138013016602c200cc02902d1005600a85050a4d005600c8003097201ec00a401980323202012c03d00a2037200ac46708c2005401b8025091a00c2003c007190d00c603881ca800706d42348003144a0d2407f80d10216005a017c36f0092022a00fc01f021d00ae028802b0ee2257410988ca8057014401c83b311a21ddc10989628037201c0b0815f0e7d002600d8008804f006c018401580360052012c563008500461d98010804332b404e8020803f0144139401b84f6005a00cc0270a55004e0098076800f01440034017804a014428b4007802e001c24380b9064202da00bc017086a0f8424380190076071a00cc07b019e31ca00bc4350a2e121c00380570172006409f804702de04f41f0801f1932026401780170326006c650817b170202d403782db055606ac041807f00da2f3a00cc31d0161001e00385170126169a003c019031600ac28b80930132019c0fb803301ea129c18d800701b900ce16f8019805602d400c85168057062c28b8099090e00ac04c80330126019c0fb818f030a049429280048057129c015403b813200cc0d9802e800f09ec2438193002e0aac0038391071e0cd403140398002201a015c05502020e3a00ac0c300ad004e0158013002a09ec1df803a802700ac00a81510ade09ec0208039069a004c1b4813b0132023201cc02b008204cc2b4814b05a20b9c01c4041813202aa01cc55d08ad00ae0158a6900be15a413b827b0abe00e45598a71152e15540f2824b11e900e6534805f04f2000401c82250b4a079453a8555026900e654d829314dd00ae5348a8b15920a4c57340158ae629b400a857300e6000a00ac05f030a09ec022400980120052013c05909aa009c1f782e10005009e02e805908c611b401384d509a210b40018125144a0b9417080d7094a053424f82cb0176010401c802b0099010602882b300b6038c05e8041033a021409c40418002010202ec05909a201440a68509195e009202dc02b06c901660928056804f09ec013404d889200e4035804c809f014446640458152080a014c46508d600a201ec0010e82086442c400d801a019c016400d886a09ec6458045038201642b5856501d6021c02d855f09da31cc056811f078e051c19e800d009e00f462c4059991610d4022848702160464639818b03ee05640dc81030989006621a8c8b00ba01640bd80650a7a01e40178081003206b203cc191015901766458435010e018402e805105a6020416f82e702e20d140d68193031e047414b817b03ea040c03c405d886a) (ReplayFast.packedGroup 4 0x5090a009400180170972277c00b84b900060bf400080170972000c09080090016124446888b10af6201c00e801b0e82128c24f800f000e0c3c00f80a70576008a005c00309be33841878006801300240018017052e002c08e81930019002600b81210972000400480111162232c46888a504ba004c248802d050e064c46488c5022e0472009c8cb1162000c1508ce100a60d2c03e88c5075a046c09488c88023005c000830f0025002600b800100120044009c2bd003d004600b8345024200040034009802e0484000830f0012001e02980068013005c0008105002a124445888cb11a200ac452836f0095001e0038806800b001400b400791a2232c00888b0800b00940338035039a061400380130009001e0128067000e0064004401387860026004800100ce009401a81cd032206146438093013222c44688069000a09740bb88a50382009a004c09106b600240128067039a064464380930042004c13a402180420244004816f005204fc0128067039a00d404c800106360aac0174021812200240b78029027e009403381cd006a026405a806100020084017c02f00ea007403e402980ce0734000830f016a0184187805104e600841854009801202640338025024a00d400380010052013a004c09900ce0094092803f0122)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17560 : (runProg 6 (evenMask 217) (s17560,get4 s17560 0) p17560).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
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
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h24 h36 h42 h58 h74 h82 h86 h88 h90 h96 h100 h102 h122 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u90 (R u82 (R u74 Z1322 74) 82) 90)
  have u92 := (R u90 (R u82 (R u74 Z1328 74) 82) 90)
  have u94 := (R u90 (R u82 (R u74 Z1331 74) 82) 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s17560 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5062 u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1187 24),(R Z5980 u89 89),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u49 Z2518 49),(R Z7730 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3647⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z5311,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨Z1659,Z6320,Z1659,Z1659⟩,Z2724,Z3884⟩,⟨⟨(R u74 Z606 74),(R Z5462 u96 96),(R u74 Z606 74),(R u74 Z606 74)⟩,⟨Z2003,Z6556,Z2003,Z2003⟩,(R u127 Z3049 127),(R (R Z4572 u36 36) u100 100)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),(R Z5751 u96 96),(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,⟨Z2281,Z6944,Z2281,Z2281⟩,(R u63 Z3271 63),(R Z4886 u42 42)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R Z5127 u96 96),(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R Z1259 u26 26),Z6020,(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2542 49),Z3722⟩,⟨⟨Z364,(R Z5351 u86 86),Z364,Z364⟩,⟨Z1783,(R Z6412 u89 89),Z1783,Z1783⟩,(R u102 Z2787 102),Z4116⟩,⟨⟨Z671,Z5505,Z671,Z671⟩,⟨(R u102 Z2071 102),Z6608,(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3105,Z4736⟩,⟨⟨(R u24 Z975 24),(R (R Z5781 u36 36) u100 100),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2342,(R Z7341 u92 92),Z2342,Z2342⟩,Z3359,Z4924⟩⟩,⟨⟨⟨Z158,(R (R Z5155 u36 36) u100 100),Z158,Z158⟩,⟨Z1412,Z6074,Z1412,Z1412⟩,(R u49 Z2609 49),Z3795⟩,⟨⟨(R u1 Z426 1),(R (R Z5372 u86 86) u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u102 Z1951 102),(R Z6472 u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2859,(R (R Z4272 u86 86) u96 96)⟩,⟨⟨(R u79 Z744 79),Z5652,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2164,Z6660,Z2164,Z2164⟩,(R u127 Z3163 127),(R (R (R Z4789 u36 36) u86 86) u100 100)⟩,⟨⟨Z1063,(R Z5841 u42 42),Z1063,Z1063⟩,⟨Z2386,(R (R Z7573 u89 89) u92 92),Z2386,Z2386⟩,Z3498,Z4964⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z5212 u36 36) u100 100),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1509,Z6264,Z1509,Z1509⟩,Z2678,Z3848⟩,⟨⟨(R u15 Z519 15),(R Z5404 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1967 102),(R Z6512 u94 94),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2912,(R (R Z4432 u36 36) u100 100)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5715 u36 36) u96 96) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2214,(R Z6720 u94 94),Z2214,Z2214⟩,(R u63 Z3247 63),(R (R Z4852 u42 42) u96 96)⟩,⟨⟨(R Z1101 u18 18),Z5865,(R Z1101 u18 18),(R Z1101 u18 18)⟩,⟨Z2465,(R Z7679 u92 92),Z2465,Z2465⟩,Z3613,(R (R Z5019 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5081 u42 42) u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1191 24),(R Z5988 u94 94),(R u24 Z1191 24),(R u24 Z1191 24)⟩,(R u113 Z2525 113),Z3665⟩,⟨⟨(R u15 Z315 15),(R Z5319 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6332,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2738 113),Z3976⟩,⟨⟨(R u15 Z621 15),(R (R Z5470 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z2027,Z6564,Z2027,Z2027⟩,(R u127 Z3057 127),(R (R Z4588 u36 36) u100 100)⟩,⟨⟨Z938,(R (R Z5764 u36 36) u100 100),Z938,Z938⟩,⟨(R Z2290 u100 100),(R Z6980 u92 92),(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3317,Z4895⟩⟩,⟨⟨⟨Z88,Z5136,Z88,Z88⟩,⟨Z1366,Z6042,Z1366,Z1366⟩,(R u49 Z2547 49),Z3759⟩,⟨⟨(R u24 Z372 24),(R Z5359 u86 86),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1813 u100 100),(R Z6430 u89 89),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R Z2801 u86 86),(R Z4148 u96 96)⟩,⟨⟨(R Z693 u10 10),(R (R (R Z5598 u36 36) u96 96) u100 100),(R Z693 u10 10),(R Z693 u10 10)⟩,⟨Z2095,Z6618,Z2095,Z2095⟩,(R (R Z3122 u92 92) u128 128),(R Z4752 u86 86)⟩,⟨⟨Z980,(R (R Z5785 u36 36) u100 100),Z980,Z980⟩,⟨Z2347,Z7395,Z2347,Z2347⟩,Z3378,(R Z4939 u86 86)⟩⟩,⟨⟨⟨(R Z166 u36 36),(R Z5174 u42 42),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1420 u26 26),Z6084,(R Z1420 u26 26),(R Z1420 u26 26)⟩,(R u113 Z2623 113),Z3808⟩,⟨⟨(R u90 (R u74 Z488 74) 90),(R (R (R Z5377 u36 36) u86 86) u100 100),(R u90 (R u74 Z488 74) 90),(R u90 (R u74 Z488 74) 90)⟩,⟨(R u102 Z1955 102),(R Z6478 u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u24 Z2872 24),(R Z4297 u86 86)⟩,⟨⟨(R u79 Z748 79),(R Z5660 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u74 Z2171 74),Z6676,(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u58 Z3182 58),(R Z4796 u86 86)⟩,⟨⟨(R (R Z1072 u81 81) u86 86),(R Z5846 u42 42),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u102 Z2394 102),(R (R Z7635 u92 92) u94 94),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3517,Z4989⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5236 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1516,Z6282,Z1516,Z1516⟩,Z2686,Z3861⟩,⟨⟨(R u79 Z544 79),(R Z5415 u86 86),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u102 Z1971 102),(R Z6520 u94 94),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u113 Z2952 113),Z4508⟩,⟨⟨(R u15 Z765 15),(R Z5731 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2238,(R Z6819 u92 92),Z2238,Z2238⟩,(R u127 Z3256 127),(R Z4857 u96 96)⟩,⟨⟨Z1155,Z5870,Z1155,Z1155⟩,⟨Z2477,(R Z7694 u94 94),Z2477,Z2477⟩,Z3618,(R Z5040 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5085 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z1195 24),Z5998,(R u24 Z1195 24),(R u24 Z1195 24)⟩,(R u113 Z2530 113),Z3684⟩,⟨⟨(R u79 Z331 79),(R Z5325 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6340,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2753,(R (R Z4012 u36 36) u100 100)⟩,⟨⟨(R u79 Z645 79),(R Z5489 u42 42),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z2038,Z6580,Z2038,Z2038⟩,Z3071,Z4696⟩,⟨⟨Z949,(R (R (R Z5768 u36 36) u42 42) u100 100),Z949,Z949⟩,⟨(R Z2294 u100 100),(R Z6989 u94 94),(R Z2294 u100 100),(R Z2294 u100 100)⟩,Z3326,Z4902⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5144 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1393 u89 89),(R Z6056 u92 92),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u113 (R u82 Z2571 82) 113),Z3763⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5363 u36 36) u86 86) u96 96) u100 100),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1871,(R Z6444 u89 89),Z1871,Z1871⟩,(R u63 Z2820 63),Z4172⟩,⟨⟨(R u74 Z710 74),(R Z5605 u96 96),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z2108 u42 42),Z6632,(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u63 Z3127 63),(R Z4768 u86 86)⟩,⟨⟨Z990,(R Z5818 u42 42),Z990,Z990⟩,⟨Z2358,(R Z7439 u94 94),Z2358,Z2358⟩,Z3437,(R Z4946 u86 86)⟩⟩,⟨⟨⟨Z184,(R Z5193 u86 86),Z184,Z184⟩,⟨(R (R Z1494 u89 89) u94 94),Z6094,(R (R Z1494 u89 89) u94 94),(R (R Z1494 u89 89) u94 94)⟩,Z2647,Z3816⟩,⟨⟨(R u90 (R u74 Z495 74) 90),(R (R (R Z5381 u36 36) u86 86) u100 100),(R u90 (R u74 Z495 74) 90),(R u90 (R u74 Z495 74) 90)⟩,⟨(R u102 Z1959 102),(R Z6486 u92 92),(R u102 Z1959 102),(R u102 Z1959 102)⟩,Z2886,(R Z4312 u86 86)⟩,⟨⟨(R u79 Z752 79),Z5701,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u74 Z2180 74),Z6684,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u58 Z3194 58),(R (R Z4803 u36 36) u100 100)⟩,⟨⟨(R u24 Z1079 24),(R Z5850 u42 42),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z7639 u92 92) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3561,(R Z5008 u96 96)⟩⟩,⟨⟨⟨Z261,(R (R (R Z5258 u36 36) u96 96) u100 100),Z261,Z261⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6302 u92 92),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R Z2696 u100 100),Z3868⟩,⟨⟨(R u79 Z555 79),(R Z5443 u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1977,Z6536,Z1977,Z1977⟩,(R u58 (R Z2986 u42 42) 58),(R Z4536 u96 96)⟩,⟨⟨(R u79 Z788 79),(R (R Z5737 u42 42) u96 96),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2248,(R Z6826 u92 92),Z2248,Z2248⟩,(R u127 Z3260 127),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R Z1176 u88 88),Z5930,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2502,(R Z7709 u94 94),Z2502,Z2502⟩,Z3633,Z5047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5095 u42 42),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1199 24),Z6010,(R u24 Z1199 24),(R u24 Z1199 24)⟩,(R u113 Z2535 113),Z3701⟩,⟨⟨(R u79 Z343 79),(R (R Z5345 u42 42) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z6404 u89 89) u92 92),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R Z2777 u38 38),(R Z4060 u86 86)⟩,⟨⟨(R u79 Z656 79),Z5495,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u102 Z2059 102),Z6590,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u58 Z3085 58),Z4724⟩,⟨⟨(R Z966 u81 81),(R (R Z5775 u36 36) u100 100),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2304,Z7034,Z2304,Z2304⟩,Z3352,Z4917⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z5150 u36 36) u42 42) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1402,Z6066,Z1402,Z1402⟩,Z2594,Z3773⟩,⟨⟨(R Z404 u88 88),(R (R Z5368 u86 86) u96 96),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1896 u38 38),(R Z6456 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z2841 127),(R Z4212 u96 96)⟩,⟨⟨(R u15 Z731 15),(R (R Z5615 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2115,Z6644,Z2115,Z2115⟩,(R u127 Z3152 127),Z4781⟩,⟨⟨(R (R Z1021 u88 88) u92 92),Z5826,(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2380,Z7456,Z2380,Z2380⟩,Z3460,(R (R Z4956 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5198 u36 36) u86 86) u100 100),Z194,Z194⟩,⟨Z1502,(R Z6246 u92 92),Z1502,Z1502⟩,(R Z2670 u36 36),Z3830⟩,⟨⟨(R u90 (R u74 Z504 74) 90),(R (R Z5399 u42 42) u86 86),(R u90 (R u74 Z504 74) 90),(R u90 (R u74 Z504 74) 90)⟩,⟨(R u102 Z1963 102),(R Z6498 u94 94),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R (R Z2907 u88 88) u128 128),Z4352⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5709 u36 36) u96 96) u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2197,Z6702,Z2197,Z2197⟩,Z3201,Z4835⟩,⟨⟨(R u24 Z1090 24),Z5857,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7662 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3585,(R (R Z5015 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z272 u38 38),(R Z5267 u96 96),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6310,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2700,Z3879⟩,⟨⟨Z565,(R (R Z5457 u42 42) u96 96),Z565,Z565⟩,⟨Z1990,Z6544,Z1990,Z1990⟩,(R u63 Z3024 63),(R Z4552 u96 96)⟩,⟨⟨(R Z810 u96 96),(R Z5743 u96 96),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z2269,(R Z6921 u94 94),Z2269,Z2269⟩,(R u63 Z3267 63),Z4880⟩,⟨⟨(R u24 Z1183 24),Z5966,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u49 Z2509 49),(R Z7724 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3641,Z5052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5075 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1188 24),(R Z5982 u92 92),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨(R u49 Z2519 49),Z7761,(R u49 Z2519 49),(R u49 Z2519 49)⟩,Z3649⟩,⟨⟨Z300,(R Z5314 u86 86),Z300,Z300⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6322,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2727 113),Z3885⟩,⟨⟨(R Z616 u92 92),(R Z5463 u96 96),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z2009,Z6558,Z2009,Z2009⟩,(R u127 Z3050 127),(R (R Z4576 u36 36) u100 100)⟩,⟨⟨(R (R u82 (R (R Z913 u66 66) u81 81) 82) u86 86),(R Z5752 u96 96),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z913 u66 66) u81 81) 82) u86 86)⟩,⟨Z2284,(R (R Z6971 u92 92) u94 94),Z2284,Z2284⟩,(R u63 Z3272 63),(R Z4888 u42 42)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5128 u36 36) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1260 u26 26),Z6022,(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u58 (R u49 Z2543 49) 58),Z3739⟩,⟨⟨(R u24 Z365 24),(R (R Z5352 u86 86) u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1788 u36 36),(R Z6420 u89 89),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u102 Z2791 102),(R Z4128 u86 86)⟩,⟨⟨Z681,Z5507,Z681,Z681⟩,⟨(R u102 Z2072 102),Z6610,(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3118 u122 122) u128 128),Z4738⟩,⟨⟨(R u24 Z976 24),(R (R Z5782 u36 36) u100 100),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2343,(R Z7350 u94 94),Z2343,Z2343⟩,Z3372,(R Z4926 u96 96)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5156 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1413,Z6076,Z1413,Z1413⟩,(R u49 Z2610 49),Z3797⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R (R (R Z5374 u36 36) u86 86) u100 100),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u102 Z1952 102),(R Z6473 u92 92),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u24 Z2866 24),(R (R (R Z4276 u36 36) u86 86) u100 100)⟩,⟨⟨(R u79 Z745 79),(R (R (R Z5653 u36 36) u96 96) u100 100),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u74 Z2166 74),Z6664,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R u127 Z3165 127),(R Z4791 u86 86)⟩,⟨⟨Z1064,(R Z5843 u42 42),Z1064,Z1064⟩,⟨(R u102 Z2388 102),(R (R Z7586 u89 89) u94 94),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3503,(R Z4980 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5218,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1510,Z6272,Z1510,Z1510⟩,Z2680,Z3854⟩,⟨⟨(R u15 Z531 15),(R Z5407 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u102 Z1968 102),(R Z6514 u94 94),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u58 (R u49 Z2920 49) 58),Z4460⟩,⟨⟨(R u15 Z762 15),(R (R (R Z5716 u36 36) u96 96) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2217,Z6726,Z2217,Z2217⟩,(R u127 Z3253 127),(R Z4854 u96 96)⟩,⟨⟨Z1129,Z5867,Z1129,Z1129⟩,⟨Z2466,(R Z7680 u92 92),Z2466,Z2466⟩,Z3614,Z5032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5082 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1192 24),Z5990,(R u24 Z1192 24),(R u24 Z1192 24)⟩,(R u113 Z2526 113),Z3666⟩,⟨⟨(R u15 Z318 15),(R (R Z5320 u42 42) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6334,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2739 113),Z3980⟩,⟨⟨(R u15 Z622 15),(R (R Z5471 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z2028,Z6570,Z2028,Z2028⟩,(R u127 Z3061 127),Z4636⟩,⟨⟨Z940,(R (R Z5765 u36 36) u100 100),Z940,Z940⟩,⟨Z2291,(R Z6982 u94 94),Z2291,Z2291⟩,Z3318,Z4898⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5137,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1388 u89 89) u92 92),Z6044,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u58 (R u49 Z2549 49) 58),Z3760⟩,⟨⟨Z392,(R Z5360 u86 86),Z392,Z392⟩,⟨(R Z1814 u100 100),(R Z6432 u89 89),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2806,(R (R Z4152 u36 36) u100 100)⟩,⟨⟨(R Z694 u10 10),(R (R Z5601 u42 42) u96 96),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z2096,Z6620,Z2096,Z2096⟩,(R (R (R Z3123 u92 92) u122 122) u128 128),(R Z4757 u96 96)⟩,⟨⟨(R u24 Z987 24),(R (R Z5786 u36 36) u100 100),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2348,(R (R Z7423 u92 92) u94 94),Z2348,Z2348⟩,Z3380,(R (R Z4941 u86 86) u96 96)⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z5177 u42 42),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1452,Z6088,Z1452,Z1452⟩,(R u113 Z2624 113),Z3810⟩,⟨⟨(R u74 Z489 74),(R (R (R Z5378 u36 36) u86 86) u100 100),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u102 Z1956 102),(R Z6480 u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u24 Z2875 24),(R Z4299 u86 86)⟩,⟨⟨(R u79 Z749 79),(R Z5661 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2173,Z6678,Z2173,Z2173⟩,(R u58 Z3184 58),(R Z4797 u86 86)⟩,⟨⟨(R (R Z1074 u81 81) u86 86),(R Z5847 u42 42),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2397,(R (R Z7636 u92 92) u94 94),Z2397,Z2397⟩,Z3534,Z4990⟩⟩,⟨⟨⟨(R u65 Z237 65),Z5244,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1520,Z6284,Z1520,Z1520⟩,Z2688,Z3863⟩,⟨⟨(R u79 Z545 79),(R Z5416 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u102 Z1972 102),(R Z6524 u94 94),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u113 Z2955 113),(R (R (R Z4516 u36 36) u96 96) u100 100)⟩,⟨⟨(R u15 Z767 15),(R (R Z5733 u42 42) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2240,(R Z6821 u92 92),Z2240,Z2240⟩,(R u127 Z3257 127),(R Z4858 u96 96)⟩,⟨⟨Z1167,Z5872,Z1167,Z1167⟩,⟨Z2478,(R Z7695 u94 94),Z2478,Z2478⟩,Z3619,(R Z5041 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5086 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1196 24),Z6000,(R u24 Z1196 24),(R u24 Z1196 24)⟩,(R u113 Z2531 113),Z3686⟩,⟨⟨(R u79 Z334 79),(R Z5326 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1712,Z6342,Z1712,Z1712⟩,Z2768,Z4036⟩,⟨⟨(R u79 Z646 79),(R Z5490 u42 42),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2039,Z6582,Z2039,Z2039⟩,(R u58 Z3073 58),Z4704⟩,⟨⟨Z950,(R (R (R Z5769 u36 36) u42 42) u100 100),Z950,Z950⟩,⟨Z2300,(R Z6990 u94 94),Z2300,Z2300⟩,Z3327,Z4908⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5145 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1399,(R Z6060 u94 94),Z1399,Z1399⟩,(R u113 Z2573 113),Z3764⟩,⟨⟨Z401,(R (R Z5365 u86 86) u96 96),Z401,Z401⟩,⟨Z1885,(R (R Z6450 u92 92) u94 94),Z1885,Z1885⟩,(R u127 Z2834 127),Z4176⟩,⟨⟨(R u74 Z715 74),(R Z5606 u96 96),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z2110,Z6636,Z2110,Z2110⟩,(R u63 Z3128 63),Z4769⟩,⟨⟨(R u82 Z999 82),(R Z5819 u42 42),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2364,(R Z7440 u94 94),Z2364,Z2364⟩,Z3452,(R Z4949 u86 86)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R Z5195 u86 86),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R (R Z1495 u89 89) u94 94),Z6096,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,Z2652,Z3817⟩,⟨⟨(R u90 (R u74 Z497 74) 90),(R Z5393 u86 86),(R u90 (R u74 Z497 74) 90),(R u90 (R u74 Z497 74) 90)⟩,⟨(R u102 Z1960 102),(R Z6488 u92 92),(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2891,Z4320⟩,⟨⟨(R u79 Z753 79),Z5704,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z2183 u122 122),Z6692,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u58 Z3195 58),Z4810⟩,⟨⟨(R u24 Z1080 24),(R Z5851 u42 42),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7640 u92 92) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3572,(R Z5009 u96 96)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z5264 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6304 u92 92),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R Z2697 u100 100),Z3873⟩,⟨⟨(R u79 Z556 79),Z5450,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1978,Z6538,Z1978,Z1978⟩,(R u58 (R (R Z2989 u26 26) u42 42) 58),(R Z4540 u96 96)⟩,⟨⟨(R u79 Z789 79),(R Z5739 u96 96),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2249,(R Z6827 u92 92),Z2249,Z2249⟩,(R u127 Z3261 127),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R Z1177 u88 88),Z5935,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2503 u128 128),(R Z7713 u94 94),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3635,Z5049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5116 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1200 24),Z6012,(R u24 Z1200 24),(R u24 Z1200 24)⟩,(R u113 Z2537 113),Z3703⟩,⟨⟨(R u79 Z346 79),(R Z5348 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z6406 u89 89) u94 94),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R Z2778 u38 38),Z4072⟩,⟨⟨(R u79 Z658 79),Z5497,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u102 Z2060 102),Z6592,(R u102 Z2060 102),(R u102 Z2060 102)⟩,(R u58 Z3086 58),Z4728⟩,⟨⟨(R Z967 u81 81),(R (R Z5776 u36 36) u100 100),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2313,(R (R Z7332 u92 92) u94 94),Z2313,Z2313⟩,Z3353,Z4919⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5152 u36 36) u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1403,Z6068,Z1403,Z1403⟩,(R u49 Z2597 49),Z3774⟩,⟨⟨(R Z405 u88 88),(R (R Z5369 u86 86) u96 96),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u102 Z1899 102),(R Z6458 u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2847 127),(R (R Z4216 u36 36) u100 100)⟩,⟨⟨(R u15 Z741 15),(R Z5636 u42 42),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2125,Z6646,Z2125,Z2125⟩,(R u127 Z3153 127),(R Z4784 u86 86)⟩,⟨⟨Z1023,Z5833,Z1023,Z1023⟩,⟨Z2381,Z7463,Z2381,Z2381⟩,Z3463,Z4960⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5205 u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1503,(R Z6250 u94 94),Z1503,Z1503⟩,(R Z2671 u36 36),Z3842⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z5400 u42 42) u86 86),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u102 Z1964 102),(R Z6500 u94 94),(R u102 Z1964 102),(R u102 Z1964 102)⟩,(R (R Z2909 u88 88) u128 128),Z4356⟩,⟨⟨Z758,(R (R (R (R Z5710 u36 36) u42 42) u96 96) u100 100),Z758,Z758⟩,⟨Z2198,Z6703,Z2198,Z2198⟩,(R (R Z3224 u122 122) u128 128),Z4836⟩,⟨⟨(R u24 Z1091 24),Z5859,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7670 u92 92),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3587,(R (R Z5016 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z273 u38 38),(R (R Z5274 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6312,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u49 Z2706 49),Z3880⟩,⟨⟨Z585,(R Z5459 u96 96),Z585,Z585⟩,⟨Z1996,Z6548,Z1996,Z1996⟩,(R u63 Z3025 63),(R (R Z4560 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5746 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2271,(R Z6934 u92 92),Z2271,Z2271⟩,(R u63 Z3268 63),Z4881⟩,⟨⟨(R u24 Z1184 24),Z5968,(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨(R u49 Z2510 49),(R Z7725 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3642,Z5053⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5077 u86 86) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1189 24),(R Z5984 u92 92),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u49 Z2520 49),Z7846,(R u49 Z2520 49),(R u49 Z2520 49)⟩,Z3661⟩,⟨⟨(R u15 Z308 15),(R (R Z5316 u86 86) u96 96),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6328,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2732 113),Z3886⟩,⟨⟨Z618,(R (R (R Z5466 u36 36) u42 42) u100 100),Z618,Z618⟩,⟨Z2024,Z6560,Z2024,Z2024⟩,(R u127 Z3051 127),(R (R Z4580 u36 36) u100 100)⟩,⟨⟨Z917,(R (R (R Z5761 u36 36) u42 42) u100 100),Z917,Z917⟩,⟨Z2287,(R Z6975 u92 92),Z2287,Z2287⟩,(R u63 Z3273 63),Z4890⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5134,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1343,Z6038,Z1343,Z1343⟩,(R u49 Z2544 49),Z3756⟩,⟨⟨Z366,(R (R (R Z5353 u36 36) u86 86) u100 100),Z366,Z366⟩,⟨(R Z1789 u36 36),(R Z6424 u89 89),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u102 Z2793 102),Z4140⟩,⟨⟨Z686,(R Z5587 u96 96),Z686,Z686⟩,⟨Z2076,Z6612,Z2076,Z2076⟩,(R (R (R Z3119 u92 92) u122 122) u128 128),(R Z4740 u96 96)⟩,⟨⟨(R u24 Z977 24),(R (R Z5783 u36 36) u100 100),(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2344,(R Z7351 u94 94),Z2344,Z2344⟩,Z3373,Z4935⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5170,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1414,Z6080,Z1414,Z1414⟩,(R u113 Z2621 113),Z3799⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R (R (R (R Z5375 u36 36) u42 42) u86 86) u100 100),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u102 Z1953 102),(R Z6474 u92 92),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2870,(R (R Z4288 u42 42) u86 86)⟩,⟨⟨(R u79 Z746 79),(R (R Z5656 u42 42) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2167,Z6668,Z2167,Z2167⟩,(R u127 Z3166 127),(R Z4793 u86 86)⟩,⟨⟨(R (R Z1070 u81 81) u86 86),(R Z5844 u42 42),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u102 Z2389 102),(R (R Z7633 u92 92) u94 94),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3505,(R (R Z4981 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5219,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1514,Z6276,Z1514,Z1514⟩,Z2682,Z3858⟩,⟨⟨(R u79 Z539 79),(R Z5412 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u102 Z1969 102),(R Z6516 u94 94),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R u58 (R u49 Z2921 49) 58),Z4464⟩,⟨⟨(R u15 Z763 15),(R (R Z5725 u42 42) u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2236,(R Z6767 u92 92),Z2236,Z2236⟩,(R u127 Z3254 127),(R Z4855 u96 96)⟩,⟨⟨(R u24 Z1130 24),Z5868,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2467,(R Z7685 u92 92),Z2467,Z2467⟩,Z3615,Z5034⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5083 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1193 24),Z5994,(R u24 Z1193 24),(R u24 Z1193 24)⟩,(R u113 Z2527 113),Z3668⟩,⟨⟨(R u15 Z320 15),(R Z5323 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6336,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2744 113),(R Z3988 u86 86)⟩,⟨⟨(R u15 Z631 15),(R (R Z5472 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z2029,Z6572,Z2029,Z2029⟩,(R u127 Z3062 127),(R Z4664 u42 42)⟩,⟨⟨Z941,(R (R Z5766 u36 36) u100 100),Z941,Z941⟩,⟨(R Z2292 u100 100),(R Z6983 u94 94),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3320,Z4899⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5138 u36 36) u96 96) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1389 u89 89) u92 92),(R Z6052 u89 89),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u113 Z2568 113),Z3761⟩,⟨⟨Z394,(R Z5361 u86 86),Z394,Z394⟩,⟨(R Z1815 u100 100),(R Z6436 u89 89),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u63 Z2814 63),Z4160⟩,⟨⟨Z695,(R Z5603 u96 96),Z695,Z695⟩,⟨(R Z2104 u42 42),Z6622,(R Z2104 u42 42),(R Z2104 u42 42)⟩,Z3124,Z4765⟩,⟨⟨(R u24 Z988 24),(R (R Z5787 u36 36) u100 100),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2351,(R Z7429 u92 92),Z2351,Z2351⟩,Z3432,(R (R (R Z4942 u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨Z173,Z5189,Z173,Z173⟩,⟨Z1465,Z6090,Z1465,Z1465⟩,(R u113 Z2633 113),Z3811⟩,⟨⟨(R u90 (R u74 Z491 74) 90),(R (R (R Z5379 u36 36) u86 86) u100 100),(R u90 (R u74 Z491 74) 90),(R u90 (R u74 Z491 74) 90)⟩,⟨(R u102 Z1957 102),(R Z6482 u92 92),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u24 Z2878 24),(R Z4300 u86 86)⟩,⟨⟨(R u79 Z750 79),(R Z5662 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u74 Z2175 74),Z6680,(R u74 Z2175 74),(R u74 Z2175 74)⟩,Z3187,Z4801⟩,⟨⟨(R Z1075 u81 81),(R Z5848 u42 42),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2401,(R (R Z7637 u92 92) u94 94),Z2401,Z2401⟩,Z3536,(R (R (R Z5002 u36 36) u96 96) u100 100)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5245,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1553,Z6286,Z1553,Z1553⟩,Z2691,Z3864⟩,⟨⟨(R u79 Z550 79),(R Z5417 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u102 Z1975 102),(R Z6528 u94 94),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z2961 u89 89) u122 122),(R (R Z4528 u42 42) u96 96)⟩,⟨⟨(R u15 Z768 15),(R (R Z5734 u42 42) u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2241,(R Z6822 u92 92),Z2241,Z2241⟩,(R u127 Z3258 127),(R (R Z4860 u36 36) u100 100)⟩,⟨⟨Z1168,Z5914,Z1168,Z1168⟩,⟨Z2479,(R Z7700 u94 94),Z2479,Z2479⟩,Z3620,Z5044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5091 u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1197 24),Z6002,(R u24 Z1197 24),(R u24 Z1197 24)⟩,(R u113 Z2532 113),Z3688⟩,⟨⟨(R u79 Z335 79),(R (R Z5341 u86 86) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6344,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R Z2774 u38 38),Z4040⟩,⟨⟨(R u79 Z647 79),(R Z5493 u42 42),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z2040,Z6584,Z2040,Z2040⟩,(R u58 Z3075 58),Z4712⟩,⟨⟨(R Z964 u81 81),(R (R (R Z5770 u36 36) u42 42) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z2302,Z7017,Z2302,Z2302⟩,Z3328,(R Z4910 u96 96)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5146 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1400,Z6062,Z1400,Z1400⟩,(R u113 (R u82 Z2574 82) 113),Z3765⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5366 u42 42) u86 86) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1886,(R (R Z6452 u92 92) u94 94),Z1886,Z1886⟩,(R u127 Z2837 127),Z4184⟩,⟨⟨(R Z721 u94 94),(R Z5607 u96 96),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z2112,Z6640,Z2112,Z2112⟩,(R u63 Z3138 63),(R Z4773 u96 96)⟩,⟨⟨(R u82 Z1000 82),(R Z5821 u42 42),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u102 Z2376 102),(R Z7441 u94 94),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3456,(R Z4950 u86 86)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),(R Z5196 u86 86),(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,⟨(R (R Z1496 u89 89) u94 94),Z6234,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2665,Z3823⟩,⟨⟨(R u74 Z498 74),(R (R Z5397 u42 42) u86 86),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u102 Z1961 102),(R Z6494 u94 94),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2897,(R Z4328 u96 96)⟩,⟨⟨(R u79 Z754 79),Z5706,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,(R u58 Z3196 58),(R Z4827 u96 96)⟩,⟨⟨Z1084,Z5853,Z1084,Z1084⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z7641 u92 92) u94 94),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3575,(R Z5010 u96 96)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5265 u96 96),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6306 u94 94),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R Z2698 u100 100),Z3874⟩,⟨⟨(R u79 Z557 79),Z5453,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1983,Z6540,Z1983,Z1983⟩,(R u58 (R (R Z2990 u26 26) u42 42) 58),(R Z4544 u96 96)⟩,⟨⟨(R u79 Z791 79),(R Z5741 u96 96),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2252,(R Z6837 u94 94),Z2252,Z2252⟩,(R (R u127 Z3263 127) u128 128),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R Z1179 u88 88),Z5954,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2504 u128 128),(R Z7715 u94 94),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3637,Z5050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5125,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1201 24),Z6016,(R u24 Z1201 24),(R u24 Z1201 24)⟩,(R u113 (R Z2540 u81 81) 113),Z3716⟩,⟨⟨Z353,(R Z5349 u86 86),Z353,Z353⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z6408 u89 89) u94 94),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,(R Z2779 u38 38),(R Z4080 u96 96)⟩,⟨⟨(R u79 Z659 79),Z5499,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2066,Z6594,Z2066,Z2066⟩,(R u58 Z3087 58),Z4731⟩,⟨⟨(R Z969 u81 81),(R (R Z5777 u36 36) u100 100),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2315,(R Z7335 u92 92),Z2315,Z2315⟩,Z3355,Z4920⟩⟩,⟨⟨⟨Z139,(R (R Z5153 u36 36) u100 100),Z139,Z139⟩,⟨Z1404,Z6070,Z1404,Z1404⟩,(R u49 Z2598 49),Z3793⟩,⟨⟨(R u1 Z421 1),(R (R Z5370 u86 86) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u102 Z1906 102),(R Z6464 u92 92),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z2850 127),Z4244⟩,⟨⟨(R u79 Z742 79),Z5645,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2131,Z6648,Z2131,Z2131⟩,(R u127 Z3154 127),(R Z4786 u86 86)⟩,⟨⟨Z1025,Z5835,Z1025,Z1025⟩,⟨(R u102 Z2383 102),Z7469,(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3465,Z4962⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5206 u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1504,(R Z6252 u94 94),Z1504,Z1504⟩,(R Z2672 u36 36),Z3843⟩,⟨⟨Z512,(R (R Z5401 u42 42) u86 86),Z512,Z512⟩,⟨(R u102 Z1965 102),(R Z6504 u94 94),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R (R Z2910 u88 88) u128 128),Z4360⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5713 u36 36) u96 96) u100 100),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2204,Z6704,Z2204,Z2204⟩,(R (R (R Z3225 u94 94) u122 122) u128 128),(R Z4838 u96 96)⟩,⟨⟨(R u24 Z1092 24),Z5860,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7671 u92 92),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3589,(R (R Z5017 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u102 Z277 102),(R Z5295 u42 42),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1617 24),Z6314,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u49 Z2707 49),Z3881⟩,⟨⟨(R Z588 u10 10),(R Z5460 u96 96),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z2001,Z6552,Z2001,Z2001⟩,(R u63 Z3037 63),(R (R (R Z4564 u36 36) u42 42) u100 100)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5748 u96 96),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2272,(R Z6935 u94 94),Z2272,Z2272⟩,(R u63 Z3269 63),(R Z4884 u42 42)⟩,⟨⟨(R u24 Z1185 24),Z5970,(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨(R u49 Z2514 49),(R Z7727 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3644,Z5054⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5078 u36 36) u86 86) u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u24 Z1190 24),(R Z5986 u94 94),(R u24 Z1190 24),(R u24 Z1190 24)⟩,(R u49 Z2524 49),Z3663⟩,⟨⟨(R u15 Z309 15),(R (R (R Z5317 u36 36) u86 86) u100 100),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6330,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2733 113),(R (R Z3934 u36 36) u100 100)⟩,⟨⟨(R u15 Z619 15),(R (R Z5469 u36 36) u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z2025,Z6562,Z2025,Z2025⟩,(R u127 Z3056 127),(R (R Z4584 u36 36) u100 100)⟩,⟨⟨Z935,(R (R Z5763 u36 36) u100 100),Z935,Z935⟩,⟨(R Z2289 u100 100),(R Z6977 u92 92),(R Z2289 u100 100),(R Z2289 u100 100)⟩,(R u63 Z3274 63),Z4892⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5135,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1364,Z6040,Z1364,Z1364⟩,(R u58 (R u49 Z2546 49) 58),Z3758⟩,⟨⟨(R u24 Z369 24),(R (R Z5356 u42 42) u86 86),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1812 u100 100),(R Z6428 u89 89),(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u102 Z2796 102),Z4144⟩,⟨⟨Z691,Z5597,Z691,Z691⟩,⟨Z2083,Z6616,Z2083,Z2083⟩,(R (R (R Z3120 u92 92) u122 122) u128 128),Z4749⟩,⟨⟨Z979,(R (R Z5784 u36 36) u100 100),Z979,Z979⟩,⟨Z2345,Z7365,Z2345,Z2345⟩,Z3375,(R Z4937 u86 86)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z5173 u42 42),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1415 u26 26),Z6082,(R Z1415 u26 26),(R Z1415 u26 26)⟩,(R u113 Z2622 113),Z3800⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R (R (R Z5376 u36 36) u86 86) u100 100),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u102 Z1954 102),(R Z6476 u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2871,(R Z4292 u86 86)⟩,⟨⟨(R u79 Z747 79),(R Z5659 u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u74 Z2169 74),Z6674,(R u74 Z2169 74),(R u74 Z2169 74)⟩,Z3177,(R Z4795 u86 86)⟩,⟨⟨(R (R Z1071 u81 81) u86 86),(R Z5845 u42 42),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u102 Z2391 102),(R (R Z7634 u92 92) u94 94),(R u102 Z2391 102),(R u102 Z2391 102)⟩,Z3506,Z4988⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5221,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1515,Z6280,Z1515,Z1515⟩,Z2684,Z3860⟩,⟨⟨(R u79 Z543 79),(R Z5414 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u102 Z1970 102),(R Z6518 u94 94),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R u49 Z2932 49),Z4484⟩,⟨⟨(R u15 Z764 15),(R Z5728 u96 96),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2237,(R (R Z6818 u92 92) u94 94),Z2237,Z2237⟩,(R u127 Z3255 127),(R Z4856 u96 96)⟩,⟨⟨(R u24 Z1135 24),Z5869,(R u24 Z1135 24),(R u24 Z1135 24)⟩,⟨Z2469,(R Z7692 u94 94),Z2469,Z2469⟩,Z3616,(R Z5038 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5084 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u24 Z1194 24),Z5996,(R u24 Z1194 24),(R u24 Z1194 24)⟩,(R u113 Z2528 113),Z3680⟩,⟨⟨(R u79 Z328 79),(R Z5324 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6338,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2745 113),(R Z4008 u96 96)⟩,⟨⟨(R u15 Z634 15),Z5484,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2030,Z6574,Z2030,Z2030⟩,(R u127 Z3063 127),(R Z4665 u42 42)⟩,⟨⟨Z948,(R (R Z5767 u36 36) u100 100),Z948,Z948⟩,⟨(R Z2293 u100 100),(R Z6987 u94 94),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3324,Z4901⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5141 u42 42) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1390 u89 89) u92 92),(R Z6054 u92 92),(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u113 Z2570 113),Z3762⟩,⟨⟨Z397,(R Z5362 u86 86),Z397,Z397⟩,⟨Z1817,(R Z6440 u89 89),Z1817,Z1817⟩,(R u63 Z2815 63),Z4168⟩,⟨⟨(R u74 Z704 74),(R Z5604 u96 96),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z2107 u42 42),Z6624,(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u63 Z3126 63),Z4767⟩,⟨⟨(R u24 Z989 24),(R Z5817 u42 42),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2352,(R Z7432 u92 92),Z2352,Z2352⟩,Z3434,(R (R Z4945 u42 42) u86 86)⟩⟩,⟨⟨⟨Z175,Z5191,Z175,Z175⟩,⟨Z1471,Z6092,Z1471,Z1471⟩,(R u113 Z2636 113),Z3813⟩,⟨⟨(R u74 Z492 74),(R (R (R Z5380 u36 36) u86 86) u100 100),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u102 Z1958 102),(R Z6484 u92 92),(R u102 Z1958 102),(R u102 Z1958 102)⟩,Z2880,(R Z4301 u86 86)⟩,⟨⟨(R u79 Z751 79),(R Z5689 u42 42),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u74 Z2177 74),Z6682,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u58 Z3190 58),(R Z4802 u96 96)⟩,⟨⟨(R u24 Z1078 24),(R Z5849 u42 42),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7638 u92 92) u94 94),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3553,(R Z5006 u96 96)⟩⟩,⟨⟨⟨Z247,(R Z5247 u96 96),Z247,Z247⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6298 u89 89),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R Z2694 u100 100),Z3866⟩,⟨⟨(R u79 Z551 79),(R Z5432 u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u102 Z1976 102),Z6534,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u58 Z2976 58),(R Z4531 u96 96)⟩,⟨⟨(R u79 Z786 79),(R (R Z5735 u42 42) u96 96),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2242,(R Z6824 u92 92),Z2242,Z2242⟩,(R u127 Z3259 127),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨Z1171,Z5922,Z1171,Z1171⟩,⟨(R Z2501 u128 128),(R Z7707 u94 94),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3632,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5092 u36 36) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1198 24),Z6008,(R u24 Z1198 24),(R u24 Z1198 24)⟩,(R u113 Z2534 113),Z3697⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5342 u36 36) u86 86) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z6402 u89 89) u92 92),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,(R Z2776 u38 38),Z4052⟩,⟨⟨(R u79 Z648 79),Z5494,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z2050,Z6588,Z2050,Z2050⟩,(R u58 Z3082 58),Z4721⟩,⟨⟨(R Z965 u81 81),(R (R (R Z5772 u36 36) u42 42) u100 100),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z2303,Z7028,Z2303,Z2303⟩,Z3351,Z4916⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5149 u36 36) u100 100),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1401,Z6064,Z1401,Z1401⟩,(R u113 (R u82 Z2577 82) 113),Z3771⟩,⟨⟨(R Z403 u88 88),(R (R Z5367 u86 86) u96 96),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1894 u38 38),(R Z6454 u92 92),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u127 Z2840 127),Z4196⟩,⟨⟨(R u15 Z728 15),(R (R Z5614 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2113,Z6642,Z2113,Z2113⟩,(R u127 Z3151 127),(R (R Z4774 u36 36) u100 100)⟩,⟨⟨(R u82 Z1012 82),(R Z5822 u42 42),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u102 Z2379 102),(R Z7442 u94 94),(R u102 Z2379 102),(R u102 Z2379 102)⟩,Z3458,(R Z4955 u96 96)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u100 100),(R (R Z5197 u86 86) u96 96),(R (R Z193 u66 66) u100 100),(R (R Z193 u66 66) u100 100)⟩,⟨(R Z1497 u94 94),(R Z6242 u89 89),(R Z1497 u94 94),(R Z1497 u94 94)⟩,(R Z2668 u36 36),Z3829⟩,⟨⟨(R u90 (R u74 Z501 74) 90),(R (R Z5398 u42 42) u86 86),(R u90 (R u74 Z501 74) 90),(R u90 (R u74 Z501 74) 90)⟩,⟨(R u102 Z1962 102),(R Z6496 u94 94),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R Z2906 u128 128),(R (R Z4332 u36 36) u100 100)⟩,⟨⟨(R u79 Z755 79),Z5707,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2191,Z6701,Z2191,Z2191⟩,Z3197,(R (R Z4828 u36 36) u100 100)⟩,⟨⟨Z1086,Z5855,Z1086,Z1086⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7647 u92 92),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3578,(R (R (R Z5014 u36 36) u42 42) u100 100)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R Z5266 u96 96),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6308 u94 94),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R Z2699 u100 100),Z3875⟩,⟨⟨Z562,(R (R (R Z5454 u36 36) u96 96) u100 100),Z562,Z562⟩,⟨Z1989,Z6542,Z1989,Z1989⟩,(R u58 (R (R Z2991 u26 26) u42 42) 58),(R Z4548 u96 96)⟩,⟨⟨(R u79 Z793 79),(R Z5742 u96 96),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2261,Z6864,Z2261,Z2261⟩,(R u63 Z3265 63),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R Z1180 u88 88),Z5956,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2505 u128 128),(R Z7716 u94 94),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3639,Z5051⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5126,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1202 24),Z6018,(R u24 Z1202 24),(R u24 Z1202 24)⟩,Z2541,Z3719⟩,⟨⟨Z354,(R Z5350 u86 86),Z354,Z354⟩,⟨(R (R Z1762 u66 66) u100 100),(R Z6410 u89 89),(R (R Z1762 u66 66) u100 100),(R (R Z1762 u66 66) u100 100)⟩,(R u102 Z2782 102),(R (R Z4084 u36 36) u100 100)⟩,⟨⟨(R u79 Z660 79),Z5504,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z2070 102),Z6602,(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3096,(R Z4735 u86 86)⟩,⟨⟨Z970,(R (R Z5779 u36 36) u100 100),Z970,Z970⟩,⟨Z2318,(R Z7340 u92 92),Z2318,Z2318⟩,Z3357,(R Z4921 u86 86)⟩⟩,⟨⟨⟨Z141,(R (R Z5154 u36 36) u100 100),Z141,Z141⟩,⟨Z1411,Z6072,Z1411,Z1411⟩,(R u49 Z2607 49),Z3794⟩,⟨⟨(R u1 Z424 1),(R (R Z5371 u86 86) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1923,(R Z6468 u92 92),Z1923,Z1923⟩,(R u127 Z2852 127),(R Z4256 u86 86)⟩,⟨⟨(R u79 Z743 79),Z5646,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2135,Z6656,Z2135,Z2135⟩,(R u127 Z3162 127),(R (R Z4788 u86 86) u96 96)⟩,⟨⟨Z1046,(R Z5839 u42 42),Z1046,Z1046⟩,⟨(R u102 Z2385 102),Z7486,(R u102 Z2385 102),(R u102 Z2385 102)⟩,Z3467,Z4963⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5207 u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1508,Z6256,Z1508,Z1508⟩,(R Z2673 u36 36),Z3847⟩,⟨⟨(R u15 Z518 15),(R (R Z5402 u42 42) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u102 Z1966 102),(R Z6508 u94 94),(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R (R Z2911 u88 88) u128 128),(R Z4428 u96 96)⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5714 u36 36) u96 96) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2212,(R Z6719 u92 92),Z2212,Z2212⟩,(R (R (R Z3226 u94 94) u122 122) u128 128),(R (R (R Z4849 u36 36) u96 96) u100 100)⟩,⟨⟨Z1096,Z5864,Z1096,Z1096⟩,⟨Z2454,(R Z7678 u92 92),Z2454,Z2454⟩,Z3595,(R (R Z5018 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z5310,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1629,Z6318,Z1629,Z1629⟩,(R u49 Z2719 49),Z3883⟩,⟨⟨Z590,(R Z5461 u96 96),Z590,Z590⟩,⟨Z2002,Z6554,Z2002,Z2002⟩,(R u127 Z3045 127),(R (R Z4568 u36 36) u100 100)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5749 u96 96),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2274,Z6941,Z2274,Z2274⟩,(R u63 Z3270 63),(R Z4885 u42 42)⟩,⟨⟨(R u24 Z1186 24),(R Z5978 u89 89),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨(R u49 Z2515 49),(R Z7728 u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3645,(R Z5057 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17560 ok17560)
