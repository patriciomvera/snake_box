import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s29953 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293523) (lf 7305649320498383061004) (lf 90117)) (node (lf 128104447402121) (lf 95660598820880) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 9298023806540972556346) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 111225344864161882050265136) (lf 972870984376451114) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 9597722763) (lf 3408255) (lf 747687702123823140) (lf 9597722763)) (node (lf 7583834161) (lf 981901273039798288) (lf 7583834161) (lf 7583834161)) (node (lf 5973401625) (lf 9150666041026793046100) (lf 5973401625) (lf 5973401625)) (node (lf 66528440393833) (lf 127550328922172) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14429642899) (lf 927831143905607708) (lf 93464662769706) (lf 14429642899)) (node (lf 68723839311931) (lf 1117015860944044056) (lf 68723839311931) (lf 68723839311931)) (node (lf 140752589668568) (lf 105012756086796) (lf 140752589668568) (lf 140752589668568)) (node (lf 1007727) (lf 1004421478253002834) (lf 1007727) (lf 1007727))) (node (node (lf 1564827) (lf 963877535526600768) (lf 1044942872669356092) (lf 1564827)) (node (lf 12175328519691862294538) (lf 9150449844055423057960) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8121098345) (lf 1004393987374891044) (lf 8121098345) (lf 8121098345)) (node (lf 3490073) (lf 1044926382142717990) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3244381) (lf 945832893065068556) (lf 1204363)) (node (lf 8633913991695749628042) (lf 1080949679992307728) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327403610133) (lf 9150512907644345892928) (lf 64327403610133) (lf 64327403610133)) (node (lf 7718199347) (lf 122608700391472) (lf 7718199347) (lf 7718199347))) (node (node (lf 3154255887) (lf 102265520603152) (lf 945846087204601892) (lf 3154255887)) (node (lf 133603213631667) (lf 1117024657037197328) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117015867454570708) (lf 9150666047623862812768) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 141303956185305) (lf 1004421477313478724) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10537361555) (lf 1080956277062172707) (lf 97861903990832) (lf 10537361555)) (node (lf 1581121) (lf 7084387479601361141788) (lf 1581121) (lf 1581121)) (node (lf 1990887) (lf 972882532268441612) (lf 1990887) (lf 1990887)) (node (lf 2023647) (lf 1062968266563772504) (lf 2023647) (lf 2023647))) (node (node (lf 6509830161) (lf 963883583041880142) (lf 107758314192964) (lf 6509830161)) (node (lf 15839346828) (lf 8855446054063609479208) (lf 15839346828) (lf 15839346828)) (node (lf 1117024664621449384) (lf 909832139095752740) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3309861) (lf 127552476479536) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221568645) (lf 3244397) (lf 8707908114877520871436) (lf 13221568645)) (node (lf 7315267597) (lf 927837185984806928) (lf 7315267597) (lf 7315267597)) (node (lf 1098997070630109380) (lf 8043735292514105196622) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13724918087124272316500) (lf 129755190755376) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10035389090458612408332) (lf 107213658325016) (lf 8707745998485074772004) (lf 10035389090458612408332)) (node (lf 65424633258023) (lf 954858784151683096) (lf 65424633258023) (lf 65424633258023)) (node (lf 1126021967331868826) (lf 90169081061412) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16980598971) (lf 972886377539240006) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 1135002774548742190) (lf 107758314094640) (lf 85837127537679366701088780)) (node (lf 15369674949) (lf 9150512887853136592924) (lf 15369674949) (lf 15369674949)) (node (lf 7852564549) (lf 860280997248581652) (lf 7852564549) (lf 7852564549)) (node (lf 17249050873) (lf 1099008059235991647) (lf 17249050873) (lf 17249050873))) (node (node (lf 10773348921001831055364) (lf 1117009268907638868) (lf 1044953867785797712) (lf 10773348921001831055364)) (node (lf 1071978770998018190) (lf 8265006131814288850990) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 8389501035) (lf 1062954526426628132) (lf 8389501035) (lf 8389501035)) (node (lf 3391803) (lf 891820487486259268) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13355835527) (lf 3408249) (lf 882786895388966932) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1135009369000722448) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 135804250415303) (lf 9298167932724164952142) (lf 135804250415303) (lf 135804250415303)) (node (lf 16443547861) (lf 1044957721042681906) (lf 16443547861) (lf 16443547861))) (node (node (lf 10182981046451145187346) (lf 123158389325848) (lf 91263492030502) (lf 10182981046451145187346)) (node (lf 16711688361) (lf 1135020364117164056) (lf 16711688361) (lf 16711688361)) (node (lf 1826911) (lf 9127583836) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 122609103241290) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 778273) (lf 927843788759089210) (lf 134148203872304) (lf 778273)) (node (lf 7047012421) (lf 6862972514117985091624) (lf 7047012421) (lf 7047012421)) (node (lf 7047274535) (lf 122605479264276) (lf 7047274535) (lf 7047274535)) (node (lf 3326211) (lf 747687707224096804) (lf 3326211) (lf 3326211))) (node (node (lf 127005338427527) (lf 1117012562409111587) (lf 127005338427527) (lf 127005338427527)) (node (lf 102158438020456222141603906) (lf 9298167915131978907694) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 1004421475300212774) (lf 16175194343) (lf 16175194343)) (node (lf 3424585) (lf 127552476479568) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 286739) (lf 3359063) (lf 8560027917512914272268) (lf 286739)) (node (lf 15637749897) (lf 116553869885456) (lf 15637749897) (lf 15637749897)) (node (lf 64327403610195) (lf 9298113878533520130106) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192107241) (lf 1044940128319766570) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476787339) (lf 95668450910254) (lf 765702099828031524) (lf 11476787339)) (node (lf 62125695639569) (lf 1135023662652096528) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332287332377) (lf 9150566962934502342742) (lf 53332287332377) (lf 53332287332377)) (node (lf 13872528070710259515480) (lf 129757338239036) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 963870385950048390) (lf 981891931620196380) (lf 891806189405831210) (lf 963870385950048390)) (node (lf 4362575901) (lf 1135043453861691416) (lf 4362575901) (lf 4362575901)) (node (lf 843877) (lf 76972189777932) (lf 843877) (lf 843877)) (node (lf 909407) (lf 1044957723190165586) (lf 909407) (lf 909407))) (node (node (lf 1826967) (lf 1008913531800387648) (lf 111056849027132) (lf 1826967)) (node (lf 13893197963) (lf 9150512894450206359592) (lf 13893197963) (lf 13893197963)) (node (lf 136905372803303) (lf 105014366699556) (lf 136905372803303) (lf 136905372803303)) (node (lf 3440925) (lf 93467615821866) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1597587) (lf 3375457) (lf 1062926485121531916) (lf 1597587)) (node (lf 7315267627) (lf 837761893560287248) (lf 7315267627) (lf 7315267627)) (node (lf 64327135043605) (lf 8265105220901695832128) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 12818448432) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301985295) (lf 113260637044752) (lf 1062939679261065252) (lf 5301985295)) (node (lf 1466517) (lf 954848888546885656) (lf 1466517) (lf 1466517)) (node (lf 136354476007638) (lf 105014769737770) (lf 136354476007638) (lf 136354476007638)) (node (lf 9445854497302812360920) (lf 1044957722250641476) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 12550627475) (lf 819750800632234030) (lf 111055640952880) (lf 12550627475)) (node (lf 11806492703664705503264) (lf 8855274910680699322396) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 1925315) (lf 122604942491660) (lf 1925315) (lf 1925315)) (node (lf 1827007) (lf 1099000919121363032) (lf 1827007) (lf 1827007))) (node (node (lf 15101075617) (lf 1008919579315667022) (lf 8560262135479863541828) (lf 15101075617)) (node (lf 61028331806791) (lf 9298275998224501112872) (lf 61028331806791) (lf 61028331806791)) (node (lf 7181262891) (lf 945860936114782244) (lf 7181262891) (lf 7181262891)) (node (lf 3375405) (lf 97865662332978) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11074183301) (lf 3441009) (lf 747678906030800916) (lf 11074183301)) (node (lf 7315365901) (lf 1008901980485435408) (lf 7315365901) (lf 7315365901)) (node (lf 1098995421161226388) (lf 9298113889528636407886) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114419) (lf 134148203995184) (lf 16712114419) (lf 16712114419))) (node (node (lf 3422773267) (lf 102265520603160) (lf 8707773020082839044132) (lf 3422773267)) (node (lf 12282290327) (lf 927847081589604376) (lf 12282290327) (lf 12282290327)) (node (lf 68725987057755) (lf 107761267105860) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 1044943972181205062) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 927841589735833654) (lf 108857020432432) (lf 85837127663781805736230924)) (node (lf 5839118407) (lf 8855392004271011168284) (lf 5839118407) (lf 5839118407)) (node (lf 16443580645) (lf 122605479002132) (lf 16443580645) (lf 16443580645)) (node (lf 17249018097) (lf 765688911594078220) (lf 17249018097) (lf 17249018097))) (node (node (lf 1368103) (lf 1008923977362178134) (lf 1044953867785830488) (lf 1368103)) (node (lf 5436465169) (lf 7822347324439237607470) (lf 5436465169) (lf 5436465169)) (node (lf 16175177963) (lf 1098968476817285156) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 107761267081284) (lf 3375425) (lf 3375425)))) (node (node (node (lf 7305658333200028598407) (lf 3506553) (lf 945837291111677972) (lf 7305658333200028598407)) (node (lf 4362477615) (lf 981890277923356688) (lf 4362477615) (lf 4362477615)) (node (lf 9076798002144061571222) (lf 8043744303011894837332) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 107764957872188) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312403) (lf 136352529055768) (lf 882796790993616934) (lf 10537312403)) (node (lf 32439015923739) (lf 1080980466318344216) (lf 32439015923739) (lf 32439015923739)) (node (lf 778319) (lf 129751499767903) (lf 778319) (lf 778319)) (node (lf 1153060609606975724) (lf 1062972121162809418) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 188431) (lf 963877535123947578) (lf 1062968266563715120) (lf 188431)) (node (lf 5973352517) (lf 8264925063722461151272) (lf 5973352517) (lf 5973352517)) (node (lf 15638257863) (lf 972882532805312532) (lf 15638257863) (lf 15638257863)) (node (lf 3440913) (lf 882795696045457444) (lf 3440913) (lf 3440913))) (node (node (lf 8486322021408760414342) (lf 1080987066810892384) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 102158438020456222074355730) (lf 9150449851752004452406) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 1062972118746890278) (lf 16040943791) (lf 16040943791)) (node (lf 3260747) (lf 1044950571398529106) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 765688906493804556) (lf 1138821)) (node (lf 3959775243) (lf 138546786795536) (lf 3959775243) (lf 3959775243)) (node (lf 64327135158341) (lf 9150566947541339553850) (lf 64327135158341) (lf 64327135158341)) (node (lf 132507124990184) (lf 1062972119015325738) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1155085) (lf 107212852920336) (lf 7969759141945038684196) (lf 1155085)) (node (lf 63225878470707) (lf 1135024762163740688) (lf 63225878470707) (lf 63225878470707)) (node (lf 8120967257) (lf 9298167937122211463254) (lf 8120967257) (lf 8120967257)) (node (lf 136905775456473) (lf 1004411581708681284) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1261056275853262868) (lf 1116999920441557020) (lf 1062942977796046890) (lf 1261056275853262868)) (node (lf 532543) (lf 8855193845887406506012) (lf 532543) (lf 532543)) (node (lf 942187) (lf 891789698409218060) (lf 942187) (lf 942187)) (node (lf 2105583) (lf 1098993765584724050) (lf 2105583) (lf 2105583))) (node (node (lf 2214830105) (lf 1080971125838446656) (lf 115454895603772) (lf 2214830105)) (node (lf 8634058124478159274122) (lf 9150539916047970631720) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132506789388457) (lf 105014366797860) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359007) (lf 9127297072) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 76971183144972) (lf 2483134469)) (node (lf 4093992973) (lf 963862685005709328) (lf 4093992973) (lf 4093992973)) (node (lf 119311307530389) (lf 9298140903429819285568) (lf 119311307530389) (lf 119311307530389)) (node (lf 16846315699) (lf 122609640030256) (lf 16846315699) (lf 16846315699))) (node (node (lf 13892706439) (lf 123156241842192) (lf 90165322678308) (lf 13892706439)) (node (lf 16443138197) (lf 1134992876326060056) (lf 16443138197) (lf 16443138197)) (node (lf 67626206978123) (lf 118760074371160) (lf 67626206978123) (lf 67626206978123)) (node (lf 8389615707) (lf 1098986074036666436) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 954870335063883822) (lf 6174507056) (lf 14698373275)) (node (lf 614467) (lf 8265006121918684200988) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 1062926485121916940) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 129757338239068) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 1135020368882270286) (lf 972886377069412422) (lf 417827)) (node (lf 100949364644900102929465358) (lf 8855256906177794457646) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726059) (lf 972867685841567780) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 1062947377721999410) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1105927) (lf 3539313) (lf 81367887380500) (lf 1105927)) (node (lf 91277957943850287122169870) (lf 837769590141796368) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 65426915254355) (lf 9150548944137946316878) (lf 65426915254355) (lf 65426915254355)) (node (lf 139104933028069) (lf 1004410480989077554) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 113260637044760) (lf 8560262117887677497380) (lf 12013707411)) (node (lf 1499305) (lf 1116998268757737496) (lf 1499305) (lf 1499305)) (node (lf 68725718605853) (lf 111059801989194) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084829) (lf 1098987168514957382) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 720662262378037388) (lf 1008906383028650038) (lf 1062958370958917680) (lf 720662262378037388)) (node (lf 127007486173319) (lf 8265105201110486532124) (lf 127007486173319) (lf 127007486173319)) (node (lf 15906676933) (lf 122605479100436) (lf 15906676933) (lf 15906676933)) (node (lf 17248952513) (lf 972854494453497868) (lf 17248952513) (lf 17248952513))) (node (node (lf 30239724199943) (lf 1135024762163740739) (lf 9003074085033454960744) (lf 30239724199943)) (node (lf 7584096337) (lf 8265096203806836424750) (lf 7584096337) (lf 7584096337)) (node (lf 16980517101) (lf 122606686961702) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 108860778610758) (lf 3506497) (lf 3506497)))) (node (node (node (lf 92368171745412) (lf 3375485) (lf 7969876226739257507860) (lf 92368171745412)) (node (lf 26941189333009) (lf 1135012667535654928) (lf 26941189333009) (lf 26941189333009)) (node (lf 53332287348821) (lf 9298122900026426048596) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130743) (lf 122609103093820) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 783715955829489692) (lf 1062940778772955174) (lf 117108525670533)) (node (lf 138001260109995) (lf 1008923970718318616) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 860268902083624972) (lf 1827023) (lf 1827023)) (node (lf 139105000128748) (lf 122609640030288) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 86441664369572614215221262) (lf 1080966176089964602) (lf 1062977062656868400) (lf 86441664369572614215221262)) (node (lf 12101532535098593296452) (lf 8855256902879259574312) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 16577781959) (lf 122605479362580) (lf 16577781959) (lf 16577781959)) (node (lf 3178773) (lf 1044925282631090212) (lf 3178773) (lf 3178773))) (node (node (lf 57727112241189) (lf 1135030262339436640) (lf 57727112241189) (lf 57727112241189)) (node (lf 133605361361107) (lf 8265123229802647207990) (lf 133605361361107) (lf 133605361361107)) (node (lf 8855513644349823500462) (lf 882810541734133802) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3457359) (lf 134149546344540) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 76969840869388) (lf 1138823)) (node (lf 837765199679471754) (lf 864776894657298448) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672078421) (lf 7896134310629814681664) (lf 64327672078421) (lf 64327672078421)) (node (lf 1990771) (lf 12818284592) (lf 1990771) (lf 1990771))) (node (node (lf 10537246859) (lf 95668450738192) (lf 90163980402724) (lf 10537246859)) (node (lf 12282388627) (lf 1135026961187029008) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 9298167939321234718810) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249018101) (lf 945863686705791044) (lf 17249018101) (lf 17249018101))) (node (node (lf 1946378259) (lf 819747502097350696) (lf 1062942977796309034) (lf 1946378259)) (node (lf 1581247) (lf 7084333436405832597532) (lf 1581247) (lf 1581247)) (node (lf 1990885) (lf 122604942393356) (lf 1990885) (lf 1990885)) (node (lf 2056431) (lf 122610042765400) (lf 2056431) (lf 2056431))) (node (node (lf 2214797329) (lf 1135014321366990912) (lf 1099008059235991612) (lf 2214797329)) (node (lf 15906414733) (lf 9150548923247225389096) (lf 15906414733) (lf 15906414733)) (node (lf 9150666052579048063144) (lf 1004410480049553444) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522847) (lf 9127460912) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3260771) (lf 1044912086343712780) (lf 4630814725)) (node (lf 3288637453) (lf 1116985074618007568) (lf 3288637453) (lf 3288637453)) (node (lf 134704738771141) (lf 9150666030031676768320) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867109) (lf 12818546736) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10035244966473436872716) (lf 136350381572112) (lf 1044925280483246116) (lf 10035244966473436872716)) (node (lf 16443023509) (lf 1008898681950502936) (lf 16443023509) (lf 16443023509)) (node (lf 138003407855819) (lf 105013293678612) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255135803) (lf 1004413780866187334) (lf 8255135803) (lf 8255135803))) (node (node (lf 33537050976269) (lf 1008913530592428078) (lf 891820483057057840) (lf 33537050976269)) (node (lf 1663171) (lf 7896134290838605381660) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1099000914021089292) (lf 7047258149) (lf 7047258149)) (node (lf 8658034753) (lf 1062977070374420584) (lf 8658034753) (lf 8658034753))) (node (node (lf 1466531) (lf 1008922877850550356) (lf 1098987168514932806) (lf 1466531)) (node (lf 131405532684431) (lf 7600923345159537033262) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250155) (lf 122606553104420) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 9127460924) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10134560903) (lf 3309941) (lf 81370034864148) (lf 10134560903)) (node (lf 131403384971431) (lf 1135007169977434128) (lf 131403384971431) (lf 131403384971431)) (node (lf 103367511432038939215151126) (lf 9150566958536455831630) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114389) (lf 972875382422962226) (lf 16712114389) (lf 16712114389))) (node (node (lf 1220629) (lf 117660831105048) (lf 9003074047650059616292) (lf 1220629)) (node (lf 16711606441) (lf 981897974504865816) (lf 16711606441) (lf 16711606441)) (node (lf 68725718556701) (lf 115457848500306) (lf 68725718556701) (lf 68725718556701)) (node (lf 68726792364093) (lf 1004418179181199434) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 87971467526284) (lf 1135007172595253302) (lf 118753162035248) (lf 87971467526284)) (node (lf 1035945575395639430) (lf 9298140883638609985564) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369543845) (lf 1004411578487455764) (lf 15369543845) (lf 15369543845)) (node (lf 3260675) (lf 882786899952435220) (lf 3260675) (lf 3260675))) (node (node (lf 96218610196615) (lf 1080983764853276707) (lf 96218610196615) (lf 96218610196615)) (node (lf 12396716473473078771728) (lf 8265105211006091182126) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7584211023) (lf 1004411579695415334) (lf 7584211023) (lf 7584211023)) (node (lf 3227973) (lf 1062958372838277190) (lf 3227973) (lf 3227973)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 1062930883168305172) (lf 5033271307)) (node (lf 4362477609) (lf 1008919572671741968) (lf 4362477609) (lf 4362477609)) (node (lf 6510288983) (lf 9298140914424935563348) (lf 6510288983) (lf 6510288983)) (node (lf 16577781943) (lf 118753631862844) (lf 16577781943) (lf 16577781943))) (node (node (lf 3691192343) (lf 837759151358033948) (lf 909820588183650346) (lf 3691192343)) (node (lf 1126004372998013082) (lf 1080983764853276696) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 106389051217826615441096736) (lf 1004393985764278284) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056879) (lf 129757338239056) (lf 1056879) (lf 1056879))) (node (node (lf 1564833) (lf 1135009371618508858) (lf 97861904072754) (lf 1564833)) (node (lf 1663051) (lf 9150422822457658785832) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1062972117538930708) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 801732002264268838) (lf 3375385) (lf 3375385))) (node (node (lf 92919941079177) (lf 1135043456478969976) (lf 92919941079177) (lf 92919941079177)) (node (lf 8929206034056162730178) (lf 7822284280641524072506) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 62129722499121) (lf 1004411579963850794) (lf 62129722499121) (lf 62129722499121)) (node (lf 3260753) (lf 6272631652368769122316) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 155653) (lf 3342675) (lf 738667310071709708) (lf 155653)) (node (lf 11342749833) (lf 100059182202896) (lf 11342749833) (lf 11342749833)) (node (lf 1744981) (lf 8265069188806141919290) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991998988336) (lf 105014769713194) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10403029131) (lf 3441023) (lf 747687703466000420) (lf 10403029131)) (node (lf 7583703057) (lf 1008922871206674448) (lf 7583703057) (lf 7583703057)) (node (lf 66526426882073) (lf 9298239993616737894484) (lf 66526426882073) (lf 66526426882073)) (node (lf 66528306077785) (lf 127558314950716) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12282159239) (lf 927848736091652124) (lf 1062942977795948586) (lf 12282159239)) (node (lf 4094124061) (lf 1135030259721961496) (lf 4094124061) (lf 4094124061)) (node (lf 123709958062240) (lf 122604942131212) (lf 123709958062240) (lf 123709958062240)) (node (lf 1007711) (lf 115455097012306) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 981890282822516800) (lf 1062957271447273532) (lf 1826971)) (node (lf 99740291233317385788735498) (lf 9298023796645367906344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 860280998322323492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 93467615559722) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3277149) (lf 972854491231944716) (lf 1335435)) (node (lf 3288686629) (lf 1134992876326060048) (lf 3288686629) (lf 3288686629)) (node (lf 64327672045637) (lf 9298086860234290741312) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577896691) (lf 108864469516336) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301739535) (lf 102259078152208) (lf 972867685371478052) (lf 5301739535)) (node (lf 133603213598867) (lf 1135039055815114768) (lf 133603213598867) (lf 133603213598867)) (node (lf 123159866687700) (lf 9298240000213807661152) (lf 123159866687700) (lf 123159866687700)) (node (lf 17249018089) (lf 107758515617860) (lf 17249018089) (lf 17249018089))) (node (node (lf 10537361547) (lf 1080956280485314600) (lf 972875381952888880) (lf 10537361547)) (node (lf 11806208975238779502624) (lf 7600896313666168111132) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1892547) (lf 972854491702034444) (lf 1892547) (lf 1892547)) (node (lf 2023615) (lf 1062972122102333528) (lf 2023615) (lf 2023615))) (node (node (lf 6510092321) (lf 981897979403911246) (lf 1062957271447371844) (lf 6510092321)) (node (lf 129755929673868) (lf 9150593959243499175976) (lf 129755929673868) (lf 129755929673868)) (node (lf 1925227) (lf 1004413778584485924) (lf 1925227) (lf 1925227)) (node (lf 3326245) (lf 129751499767856) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3260781) (lf 738671705970737172) (lf 10000375941)) (node (lf 4093943821) (lf 954858784151683088) (lf 4093943821) (lf 4093943821)) (node (lf 972894631594852500) (lf 8265096221399022469198) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13724936101522781798484) (lf 129749620613168) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1204243) (lf 107214061027352) (lf 9002893903664964468772) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1080959575597105176) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1126021967331803290) (lf 122606553464868) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16846315739) (lf 1004421477447696454) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 837769597188259894) (lf 1044942872669356080) (lf 85837127663781805736280084)) (node (lf 14295801989) (lf 9298086840443081441308) (lf 14295801989) (lf 14295801989)) (node (lf 7852564517) (lf 1004396185324437524) (lf 7852564517) (lf 7852564517)) (node (lf 17249050865) (lf 1099008066416705644) (lf 17249050865) (lf 17249050865))) (node (node (lf 11342749829) (lf 1135023667417153620) (lf 1098997064119550032) (lf 11342749829)) (node (lf 8781650092016033906830) (lf 8855301942174068244526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389533805) (lf 1062939679261450276) (lf 8389533805) (lf 8389533805)) (node (lf 3506491) (lf 107761266982980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3424633) (lf 891794094777925652) (lf 11208417415)) (node (lf 1071961176664227982) (lf 927847081589604368) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 9150666037728258162766) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513108) (lf 1062972119552196658) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981044251920580612) (lf 131952334995480) (lf 91264834207782) (lf 10182981044251920580612)) (node (lf 136352328237224) (lf 963886874261880856) (lf 136352328237224) (lf 136352328237224)) (node (lf 794719) (lf 14966390876) (lf 794719) (lf 794719)) (node (lf 114852675792886373586534460) (lf 1044946171204460618) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 221207) (lf 954865386523361338) (lf 115454895603760) (lf 221207)) (node (lf 5973352519) (lf 7084333443002902364200) (lf 5973352519) (lf 5973352519)) (node (lf 6912794663) (lf 945860935041040404) (lf 6912794663) (lf 6912794663)) (node (lf 3293453) (lf 765702105733611556) (lf 3293453) (lf 3293453))) (node (node (lf 6715398561535624495238) (lf 1117012562409111619) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 102157552558725185994768402) (lf 9150666020136072118318) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 122606687322150) (lf 16175194319) (lf 16175194319)) (node (lf 3457353) (lf 129751499767888) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 548883) (lf 3408215) (lf 8707601870102859120652) (lf 548883)) (node (lf 1044928033423917192) (lf 119852807421968) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 51132995625029) (lf 8043744288718243676218) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303419347177) (lf 1044928579018416170) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 11476885643) (lf 10938941456) (lf 765702100633337892) (lf 11476885643)) (node (lf 62126769446929) (lf 981902372551442448) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120901717) (lf 9298140915524447191126) (lf 8120901717) (lf 8120901717)) (node (lf 13872496543863466164312) (lf 134148203995196) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48929945346069) (lf 1008895937198424092) (lf 93463857561642) (lf 48929945346069)) (node (lf 8389140541) (lf 6420223628153316507676) (lf 8389140541) (lf 8389140541)) (node (lf 942181) (lf 882810539720867852) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 1062964968028889170) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564815) (lf 1080969471201902627) (lf 127550328799292) (lf 1564815)) (node (lf 15772377291) (lf 8043735271623384268840) (lf 15772377291) (lf 15772377291)) (node (lf 132506789404841) (lf 122606552743972) (lf 132506789404841) (lf 132506789404841)) (node (lf 3473693) (lf 1044928581165973546) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 882782497342455820) (lf 7158066364012550996100)) (node (lf 4093992997) (lf 864783491727163408) (lf 4093992997) (lf 4093992997)) (node (lf 102762974726248130400632852) (lf 8855401031261475225664) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880275) (lf 6375997488) (lf 16577880275) (lf 16577880275))) (node (node (lf 11745222795) (lf 116561319460880) (lf 882795691481989156) (lf 11745222795)) (node (lf 2007219) (lf 963856087935844376) (lf 2007219) (lf 2007219)) (node (lf 136354476007636) (lf 105015306608690) (lf 136354476007636) (lf 136354476007636)) (node (lf 2056315) (lf 1062957277017636932) (lf 2056315) (lf 2056315))) (node (node (lf 14698111123) (lf 837765199141748782) (lf 5369200688) (lf 14698111123)) (node (lf 140750441922720) (lf 9150422815860589019164) (lf 140750441922720) (lf 140750441922720)) (node (lf 1925283) (lf 1044912086343999500) (lf 1925283) (lf 1925283)) (node (lf 9445859000902036996286) (lf 127550328922204) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 123158188531868) (lf 1080977171206242382) (lf 9002983993249698086980) (lf 123158188531868)) (node (lf 61028331806735) (lf 7084369475098456277038) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040960235) (lf 945846088077295652) (lf 16040960235) (lf 16040960235)) (node (lf 3457325) (lf 945853787410153522) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3457393) (lf 765693303735009300) (lf 13221666949)) (node (lf 11068532865974057385996) (lf 1080959575597105168) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 1098997070629994644) (lf 8043744299713359953998) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139104664576213) (lf 134155384815664) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570453523) (lf 107214866432024) (lf 972867685371740196) (lf 5570453523)) (node (lf 16577388711) (lf 981890277923356696) (lf 16577388711) (lf 16577388711)) (node (lf 53332555816989) (lf 122608700948548) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 1044957722384859206) (lf 16846119099) (lf 16846119099))) (node (node (lf 86322065875085) (lf 954870335600754742) (lf 972886377069330480) (lf 86322065875085)) (node (lf 5302181895) (lf 9150539909450900865052) (lf 5302181895) (lf 5302181895)) (node (lf 15638241477) (lf 1004400583371014164) (lf 15638241477) (lf 15638241477)) (node (lf 17249018081) (lf 76974941143052) (lf 17249018081) (lf 17249018081))) (node (node (lf 30239724216359) (lf 1080981569252753494) (lf 1098997064119582808) (lf 30239724216359)) (node (lf 62128917192783) (lf 8265069182209072152622) (lf 62128917192783) (lf 62128917192783)) (node (lf 16980484331) (lf 1099000915631702052) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 1044942874817134660) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92368171745412) (lf 3539321) (lf 81370034962452) (lf 92368171745412)) (node (lf 3288719377) (lf 1008911876090232848) (lf 3288719377) (lf 3288719377)) (node (lf 9076798002144061472918) (lf 8265105231896812109908) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712130803) (lf 107758515421244) (lf 16712130803) (lf 16712130803))) (node (node (lf 117108525670547) (lf 138549404860440) (lf 91264834306086) (lf 117108525670547)) (node (lf 67623924949035) (lf 1117009263874179096) (lf 67623924949035) (lf 67623924949035)) (node (lf 1843423) (lf 129757338468460) (lf 1843423) (lf 1843423)) (node (lf 1153060609606975724) (lf 1098989367538212938) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 516119) (lf 981886984287633466) (lf 127550328897584) (lf 516119)) (node (lf 7047094341) (lf 8855220874082240544808) (lf 7047094341) (lf 7047094341)) (node (lf 15638257831) (lf 972858889748545556) (lf 15638257831) (lf 15638257831)) (node (lf 3457297) (lf 891802895300214820) (lf 3457297) (lf 3457297))) (node (node (lf 8486322024707295297670) (lf 1080987068958376032) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410953392339) (lf 9298023804341949300790) (lf 120410953392339) (lf 120410953392339)) (node (lf 16040911055) (lf 1099000915765919782) (lf 16040911055) (lf 16040911055)) (node (lf 3293515) (lf 1098993766927073362) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 765688907835981836) (lf 1204357)) (node (lf 7181131819) (lf 756690501989793808) (lf 7181131819) (lf 7181131819)) (node (lf 46734814781461) (lf 9298140900131284402234) (lf 46734814781461) (lf 46734814781461)) (node (lf 140753663541484) (lf 1098983323848310826) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1140957189) (lf 92361661374480) (lf 765702102780821540) (lf 1140957189)) (node (lf 11289920813158002606098) (lf 1008926169741606928) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510288921) (lf 9298239994716249522262) (lf 6510288921) (lf 6510288921)) (node (lf 16712130793) (lf 909834883244310596) (lf 16712130793) (lf 16712130793))) (node (node (lf 1261056276323049494) (lf 1134996726765027356) (lf 8707746001783609655338) (lf 1261056276323049494)) (node (lf 516155) (lf 9150341751067296202780) (lf 516155) (lf 516155)) (node (lf 106994141370981130044981282) (lf 1004411577950584844) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105567) (lf 1099000918718709842) (lf 2105567) (lf 2105567))) (node (node (lf 2214830097) (lf 1116998271643877440) (lf 129749620588604) (lf 2214830097)) (node (lf 15906463941) (lf 8043744278822639026216) (lf 15906463941) (lf 15906463941)) (node (lf 136904835899561) (lf 90166329311268) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440927) (lf 107761266884656) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 945832893065166860) (lf 4630618117)) (node (lf 7315365931) (lf 981877083783626768) (lf 7315365931) (lf 7315365931)) (node (lf 134704470319301) (lf 8855446067257749012544) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 118760074313776) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892968591) (lf 123158389325840) (lf 945846087204700196) (lf 13892968591)) (node (lf 1351829) (lf 783718697226534936) (lf 1351829) (lf 1351829)) (node (lf 51133398212635) (lf 12818571356) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615675) (lf 1098986069003329604) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 981880387217866798) (lf 127550328635440) (lf 1286173)) (node (lf 680003) (lf 8855301932278463594524) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 1062972117002059788) (lf 1876069) (lf 1876069)) (node (lf 8658067521) (lf 134148203995228) (lf 8658067521) (lf 8658067521))) (node (node (lf 1351843) (lf 963886881576763476) (lf 945864779573641286) (lf 1351843)) (node (lf 100949364644900102929432590) (lf 7084387489496965791790) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943819) (lf 1004421475165995044) (lf 16040943819) (lf 16040943819)) (node (lf 3162419) (lf 1098976174741028914) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2617368583) (lf 3178869) (lf 882786895388868628) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 864791188308672528) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426781003847) (lf 9298122896727891165262) (lf 65426781003847) (lf 65426781003847)) (node (lf 139104933028053) (lf 1004411580500721714) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14161191059) (lf 113262784528408) (lf 8707836070477622345764) (lf 14161191059)) (node (lf 2039991) (lf 1135012667535654936) (lf 2039991) (lf 2039991)) (node (lf 68725987057749) (lf 122609103601738) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 1099000917913403462) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 87971467575444) (lf 1008913531129298998) (lf 1098987168514752560) (lf 87971467575444)) (node (lf 1035945575865442498) (lf 9298122869240100470812) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15906676901) (lf 882810540257738772) (lf 15906676901) (lf 15906676901)) (node (lf 17248821441) (lf 1062926487001071628) (lf 17248821441) (lf 17248821441))) (node (node (lf 56628540203047) (lf 1135024766928781398) (lf 56628540203047) (lf 56628540203047)) (node (lf 6510223377) (lf 8855392014166615818286) (lf 6510223377) (lf 6510223377)) (node (lf 16980484325) (lf 1004400584578973734) (lf 16980484325) (lf 16980484325)) (node (lf 3522881) (lf 945864782526431302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11275411590) (lf 3391869) (lf 882786896999645204) (lf 11275411590)) (node (lf 35737416622097) (lf 954876376337989648) (lf 35737416622097) (lf 35737416622097)) (node (lf 5973401685) (lf 8265123246295321624660) (lf 5973401685) (lf 5973401685)) (node (lf 16577880279) (lf 14965932092) (lf 16577880279) (lf 16577880279))) (node (node (lf 14295474325) (lf 878297595318222876) (lf 8560262118987189125158) (lf 14295474325)) (node (lf 855786745484361882) (lf 1117010363385823256) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 1004384090159480844) (lf 1843297) (lf 1843297)) (node (lf 140754468897004) (lf 122610042732624) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 1319067) (lf 1080971125435793466) (lf 1099005860212703280) (lf 1319067)) (node (lf 1477237858288320580) (lf 9150404808059149271080) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 16577781927) (lf 1044916484390510612) (lf 16577781927) (lf 16577781927)) (node (lf 3277077) (lf 1062939681140604964) (lf 3277077) (lf 3277077))) (node (node (lf 57727649128487) (lf 1135030259721961539) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410819158163) (lf 9150566945342316298294) (lf 120410819158163) (lf 120410819158163)) (node (lf 1974385) (lf 882798991828877354) (lf 1974385) (lf 1974385)) (node (lf 3490127) (lf 1062977064535949416) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 882782497342357516) (lf 1204359)) (node (lf 1053944579064422562) (lf 927827290380009488) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51133264076821) (lf 8043708263219759530048) (lf 51133264076821) (lf 51133264076821)) (node (lf 7852679251) (lf 14965768240) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537246853) (lf 107214061027344) (lf 882795691481890852) (lf 10537246853)) (node (lf 12550824083) (lf 1080987063388209168) (lf 12550824083) (lf 12550824083)) (node (lf 136903762043093) (lf 9150666044325327929434) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905641238745) (lf 945863680263340100) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3959660571) (lf 837761900606865448) (lf 8707908131370195288106) (lf 3959660571)) (node (lf 1564859) (lf 7822203199355556839452) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 945860934504169484) (lf 1876163) (lf 1876163)) (node (lf 2056415) (lf 1044953867785855064) (lf 2056415) (lf 2056415))) (node (node (lf 4362346521) (lf 954876381639639118) (lf 7969885260326791331908) (lf 4362346521)) (node (lf 15839346884) (lf 8265123222106065813544) (lf 15839346884) (lf 15839346884)) (node (lf 1080992019110461608) (lf 891817740586237988) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3178789) (lf 115457848393776) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3309923) (lf 1062926485121630220) (lf 9463472261)) (node (lf 7315267621) (lf 1134999473395925008) (lf 7315267621) (lf 7315267621)) (node (lf 119311307415701) (lf 9298239982621621616704) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 6376095792) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10035389081661512728588) (lf 138549404860432) (lf 1062939679261163556) (lf 10035389081661512728588)) (node (lf 134152365310100) (lf 1080956277062172696) (lf 134152365310100) (lf 134152365310100)) (node (lf 138003407855771) (lf 81372988039188) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980599027) (lf 122608834707526) (lf 16980599027) (lf 16980599027))) (node (node (lf 51129237020685) (lf 1080959579020197934) (lf 107757508788272) (lf 51129237020685)) (node (lf 1728707) (lf 8043708243428550230044) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 860277698713649172) (lf 7852630117) (lf 7852630117)) (node (lf 8657969249) (lf 1099005865245966440) (lf 8657969249) (lf 8657969249))) (node (node (lf 1351717) (lf 1080980469741125716) (lf 8707908146763358076998) (lf 1351717)) (node (lf 1071978770998051014) (lf 7822284274044454305838) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 15772246187) (lf 1044940127917113380) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 9127559228) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208302727) (lf 3342709) (lf 1044916484390125588) (lf 11208302727)) (node (lf 131403384971407) (lf 864793387331960848) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215052822) (lf 9298140911126400680014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139104664461525) (lf 1004421476105519154) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15944596496403) (lf 119857706909720) (lf 765703199339659302) (lf 15944596496403)) (node (lf 1581225) (lf 1008919572671741976) (lf 1581225) (lf 1581225)) (node (lf 12839492374438441861204) (lf 122609640472658) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658419804) (lf 972888576562495562) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 1135014320695902262) (lf 6174670896) (lf 270363)) (node (lf 8486466157489704943750) (lf 8855446047466539712540) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9003074085041038983332) (lf 909808494965243924) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3285391) (lf 81372987916308) (lf 3285391) (lf 3285391))) (node (node (lf 127005338443943) (lf 1080983768276009050) (lf 127005338443943) (lf 127005338443943)) (node (lf 1728595) (lf 8265123225404600696878) (lf 1728595) (lf 1728595)) (node (lf 7584210991) (lf 1004413778718703654) (lf 7584210991) (lf 7584210991)) (node (lf 3260741) (lf 111059801866314) (lf 3260741) (lf 3260741)))) (node (node (node (lf 2885804043) (lf 3539325) (lf 945837291782946836) (lf 2885804043)) (node (lf 3288670225) (lf 1080977167783411728) (lf 3288670225) (lf 3288670225)) (node (lf 66526963769431) (lf 8855446078252865290324) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 122610042732604) (lf 16577650871) (lf 16577650871))) (node (node (lf 5838675991) (lf 878304192388087836) (lf 93463857463338) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 1117012562409111576) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 860280996711710732) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1056863) (lf 134155384815696) (lf 1056863) (lf 1056863))) (node (node (lf 1826977) (lf 927848738507571264) (lf 1044932977064640562) (lf 1826977)) (node (lf 58829979639883) (lf 7600923341861002149928) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032807) (lf 1098983322371915796) (lf 8121032807) (lf 8121032807)) (node (lf 3408153) (lf 91268592402470) (lf 3408153) (lf 3408153))) (node (node (lf 128104447402149) (lf 1135043458626453624) (lf 128104447402149) (lf 128104447402149)) (node (lf 8043744303020015894674) (lf 8265006138411358617658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129454063665) (lf 1004413778987139114) (lf 62129454063665) (lf 62129454063665)) (node (lf 3162451) (lf 738667307924226060) (lf 3162451) (lf 3162451)))))) (node (node (node (node (node (lf 548869) (lf 3391829) (lf 7969732107153134878732) (lf 548869)) (node (lf 15637749925) (lf 105557411430416) (lf 15637749925) (lf 15637749925)) (node (lf 51133264076883) (lf 8043735281518988918842) (lf 51133264076883) (lf 51133264076883)) (node (lf 111225898279995991730552880) (lf 93464864456746) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 11476770955) (lf 3506559) (lf 7969741127546529169444) (lf 11476770955)) (node (lf 35737416572945) (lf 1080980466318344208) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288981) (lf 8265123247394833252438) (lf 6510288981) (lf 6510288981)) (node (lf 113643749955258445950943320) (lf 129755190755388) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14429642887) (lf 954870333855924252) (lf 8707664936990316838954) (lf 14429642887)) (node (lf 8389107771) (lf 1117024657037197336) (lf 8389107771) (lf 8389107771)) (node (lf 140752589668512) (lf 1004400582834143244) (lf 140752589668512) (lf 140752589668512)) (node (lf 974959) (lf 122609640112210) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 981891934036115520) (lf 1098986069003108412) (lf 1237135)) (node (lf 14698537163) (lf 8043708250025619996712) (lf 14698537163) (lf 14698537163)) (node (lf 7584161833) (lf 765702102982148132) (lf 7584161833) (lf 7584161833)) (node (lf 3375389) (lf 93467615658026) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3293533) (lf 76971988353036) (lf 1597579)) (node (lf 4094042155) (lf 783718697226534928) (lf 4094042155) (lf 4094042155)) (node (lf 51132995510293) (lf 8855392024062220468288) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846332147) (lf 122608834625584) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723147) (lf 105564055535632) (lf 90166127886372) (lf 5301723147)) (node (lf 8929061901273685835922) (lf 1135043453861691408) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117015867454570708) (lf 9298276037806919712880) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 17249018073) (lf 122608700588100) (lf 17249018073) (lf 17249018073))) (node (node (lf 12550643867) (lf 1080956277062393896) (lf 1044932977064558640) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 7822257242551085383708) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 1004421473555382284) (lf 1892515) (lf 1892515)) (node (lf 1958111) (lf 1098997069152944216) (lf 1958111) (lf 1958111))) (node (node (lf 12953329821) (lf 981897981551394894) (lf 945863680062013508) (lf 12953329821)) (node (lf 15839297676) (lf 9150666016837537234984) (lf 15839297676) (lf 15839297676)) (node (lf 7315742795) (lf 105014366961700) (lf 7315742795) (lf 7315742795)) (node (lf 3162407) (lf 134149546344496) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 738671706776043540) (lf 11074117765)) (node (lf 7315365925) (lf 963865983540641808) (lf 7315365925) (lf 7315365925)) (node (lf 1098997070630109332) (lf 8855392031758801862734) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13724936103172250566740) (lf 129757338239024) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3422724115) (lf 100066497314840) (lf 891802891542118436) (lf 3422724115)) (node (lf 11437512784544503480342) (lf 864791188308672536) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9224371956382669815962) (lf 122606687682598) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 108858027245638) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 864791194952532022) (lf 1062957271447273520) (lf 85837127663781805736280076)) (node (lf 1026937276495052932) (lf 8043735265026314502172) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 6778560549) (lf 105013292957716) (lf 6778560549) (lf 6778560549)) (node (lf 17249050849) (lf 666609719791747084) (lf 17249050849) (lf 17249050849))) (node (node (lf 15369314469) (lf 981902379597906006) (lf 1099008059235991632) (lf 15369314469)) (node (lf 6510223439) (lf 9150449847353957941294) (lf 6510223439) (lf 6510223439)) (node (lf 13429788193594314408036) (lf 1062972118612672548) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522875) (lf 945863683014803524) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355901063) (lf 3449251) (lf 909808493555843092) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 954868679756480528) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798002144061571270) (lf 9298239990318203011150) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8121147479) (lf 1098976173398679602) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 131954482479128) (lf 972868784883105830) (lf 10182981046450943836164)) (node (lf 1531963) (lf 981901273039798296) (lf 1531963) (lf 1531963)) (node (lf 778331) (lf 127552476479583) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 1044957722653294666) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 221199) (lf 954870335869190202) (lf 1098993765584617520) (lf 221199)) (node (lf 7047094343) (lf 7600842277067709333544) (lf 7047094343) (lf 7047094343)) (node (lf 16040927463) (lf 945837291984273428) (lf 16040927463) (lf 16040927463)) (node (lf 3375377) (lf 90169080676388) (lf 3375377) (lf 3375377))) (node (node (lf 8486322024707362447522) (lf 1117012567442522202) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 102158438002440724053245970) (lf 8265006136212335362102) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 1044957720237375526) (lf 16175194287) (lf 16175194287)) (node (lf 3162443) (lf 134149546344528) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424599) (lf 747674507984289804) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 131948911722512) (lf 1400875) (lf 1400875)) (node (lf 64327672045651) (lf 8265105217603160948794) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153054011731837160) (lf 1044957720505810986) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624369291) (lf 13086425104) (lf 7231889378995314442276) (lf 13624369291)) (node (lf 1466419) (lf 1008923970718318608) (lf 1466419) (lf 1466419)) (node (lf 5973385241) (lf 8855446079352376918102) (lf 5973385241) (lf 5973385241)) (node (lf 13872528070710259417176) (lf 134155384815676) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10330573015638421454868) (lf 1008913529384468508) (lf 93464662868010) (lf 10330573015638421454868)) (node (lf 68723839311901) (lf 7084306414808068325404) (lf 68723839311901) (lf 68723839311901)) (node (lf 876647) (lf 882782499154460684) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 1062972121699680338) (lf 2105595) (lf 2105595))) (node (node (lf 1826959) (lf 1080969474624847936) (lf 129749620490300) (lf 1826959)) (node (lf 14698504331) (lf 8265096200508301541416) (lf 14698504331) (lf 14698504331)) (node (lf 136904835915945) (lf 860285396368900132) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490077) (lf 1062942979675488298) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3440993) (lf 891789696731414540) (lf 1089541)) (node (lf 2885984269) (lf 927833887449874448) (lf 2885984269) (lf 2885984269)) (node (lf 119311307530437) (lf 8265123235300205346880) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 14965932080) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892706443) (lf 119857706909712) (lf 891802890870947876) (lf 13892706443)) (node (lf 12013838485) (lf 981870486713761816) (lf 12013838485) (lf 12013838485)) (node (lf 1794139) (lf 107764958093380) (lf 1794139) (lf 1794139)) (node (lf 8389615731) (lf 1062957271447494724) (lf 8389615731) (lf 8389615731))) (node (node (lf 12550627467) (lf 864786796906020910) (lf 115454224334896) (lf 12550627467)) (node (lf 565315) (lf 9297996768450533867548) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 1044957718492545036) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 127558314950748) (lf 8658067577) (lf 8658067577))) (node (node (lf 303139) (lf 1117005968225271886) (lf 1098986069003305028) (lf 303139)) (node (lf 61028197556295) (lf 7822239238048180518958) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846266603) (lf 1004418176631062564) (lf 16846266603) (lf 16846266603)) (node (lf 3359023) (lf 97865662431282) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221798021) (lf 3482023) (lf 765693306687799316) (lf 13221798021)) (node (lf 1433647) (lf 1116988373152940048) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 8265105228598277226574) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 122607492366386) (lf 16980549875) (lf 16980549875))) (node (node (lf 10134659219) (lf 105564055535640) (lf 1044925280483409956) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 1008911876090232856) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 108860778733638) (lf 68725718605909) (lf 68725718605909)) (node (lf 9298289549712696230074) (lf 1062958370959122502) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 88521223348365) (lf 981884785264377910) (lf 108857825738800) (lf 88521223348365)) (node (lf 127008023109831) (lf 9298113862040845713436) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241445) (lf 81368088805396) (lf 15638241445) (lf 15638241445)) (node (lf 17249018049) (lf 76974941241356) (lf 17249018049) (lf 17249018049))) (node (node (lf 30239321546759) (lf 1117010366271782998) (lf 1062977062656868444) (lf 30239321546759)) (node (lf 53331750412305) (lf 7896161322331974303790) (lf 53331750412305) (lf 53331750412305)) (node (lf 139104396091621) (lf 860280998456541222) (lf 139104396091621) (lf 139104396091621)) (node (lf 3440961) (lf 1062957273326649412) (lf 3440961) (lf 3440961)))) (node (node (node (lf 9195012228) (lf 3187075) (lf 1044916484390223892) (lf 9195012228)) (node (lf 7583703087) (lf 1080969471201902608) (lf 7583703087) (lf 7583703087)) (node (lf 9076798001593970114710) (lf 8855401042256591503444) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130791) (lf 122608700391484) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 138551552344088) (lf 1098969576328626214) (lf 14295408787)) (node (lf 94905178124558541550600218) (lf 1135023662652096536) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 134149546344543) (lf 1827035) (lf 1827035)) (node (lf 140754468946164) (lf 1099000918181838922) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 778263) (lf 981891933633462330) (lf 129749620588592) (lf 778263)) (node (lf 7047159877) (lf 9150368779262130241576) (lf 7047159877) (lf 7047159877)) (node (lf 16040911047) (lf 1004421474092253204) (lf 16040911047) (lf 16040911047)) (node (lf 3490065) (lf 90169080938532) (lf 3490065) (lf 3490065))) (node (node (lf 1384489) (lf 1117015863829921888) (lf 1384489) (lf 1384489)) (node (lf 133605092925651) (lf 8855392018564662329398) (lf 133605092925651) (lf 133605092925651)) (node (lf 16040911023) (lf 105014769352746) (lf 16040911023) (lf 16040911023)) (node (lf 3342667) (lf 118756383359064) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 7969759128750899150860) (lf 1335429)) (node (lf 32438747488267) (lf 783712100156669968) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327135158293) (lf 9298167921729048674362) (lf 64327135158293) (lf 64327135158293)) (node (lf 140753663541480) (lf 1099000916034355242) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946296333) (lf 92369915805712) (lf 8560054952304818077732) (lf 1946296333)) (node (lf 11289920815357025861650) (lf 1080983764853276688) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 66526963769369) (lf 8855446081551400173658) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130777) (lf 1004413780731969604) (lf 16712130777) (lf 16712130777))) (node (node (lf 1261056276323049492) (lf 1135014318951071772) (lf 1062942977796210730) (lf 1261056276323049492)) (node (lf 516151) (lf 9297915703657241051164) (lf 516151) (lf 516151)) (node (lf 1892581) (lf 909804096918732812) (lf 1892581) (lf 1892581)) (node (lf 2105535) (lf 118760074346584) (lf 2105535) (lf 2105535))) (node (node (lf 4362346525) (lf 1116999922857476160) (lf 1062977062656868412) (lf 4362346525)) (node (lf 13624713357) (lf 8265105207707556298792) (lf 13624713357) (lf 13624713357)) (node (lf 136905372803241) (lf 882810541331480612) (lf 136905372803241) (lf 136905372803241)) (node (lf 3473695) (lf 108860778528816) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3539297) (lf 972854491232043020) (lf 2483200005)) (node (lf 7315218445) (lf 1008898681950502928) (lf 7315218445) (lf 7315218445)) (node (lf 117112149942421) (lf 9150593972437638709312) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056519836713138) (lf 118753631862832) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 927837190347636870) (lf 131952334995472) (lf 972867685371576356) (lf 927837190347636870)) (node (lf 2007205) (lf 864783491727163416) (lf 2007205) (lf 2007205)) (node (lf 104576584825608357357961242) (lf 127558314950719) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255332411) (lf 1099000917779185732) (lf 8255332411) (lf 8255332411))) (node (node (lf 51129237069845) (lf 981891932828155950) (lf 129749620326448) (lf 51129237069845)) (node (lf 1614019) (lf 9150449837458353291292) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1098983321835044876) (lf 7852597349) (lf 7852597349)) (node (lf 8658034801) (lf 134155384815708) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368227) (lf 981901280086278228) (lf 972886377337913414) (lf 1368227)) (node (lf 131405532717255) (lf 7822257252446690033710) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943787) (lf 105014367060004) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 107761266884668) (lf 3309875) (lf 3309875)))) (node (node (node (lf 4765048839) (lf 3228021) (lf 81369229557780) (lf 4765048839)) (node (lf 91277957943849737030778894) (lf 981884780365135888) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 47834326425623) (lf 8265123242996786741326) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980582645) (lf 1004413779524010034) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161436819) (lf 116561319460888) (lf 1062939679261425700) (lf 14161436819)) (node (lf 12953510057) (lf 954876376337989656) (lf 12953510057) (lf 12953510057)) (node (lf 53332555767837) (lf 14966390864) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366077) (lf 122609103142986) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 87971467575436) (lf 1080963977066709046) (lf 111056043720752) (lf 87971467575436)) (node (lf 963883583311200390) (lf 8265123215508996046876) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16443547845) (lf 882786897200971796) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 738671711876317204) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1008926174237950042) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7583965201) (lf 9150539919346505515054) (lf 7583965201) (lf 7583965201)) (node (lf 1135039063399416036) (lf 105014501015590) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3547567) (lf 972886380290703430) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11275411588) (lf 3416479) (lf 9002893894868871446548) (lf 11275411588)) (node (lf 62126769446959) (lf 963883575726948368) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426882133) (lf 8855419056655101018196) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577880247) (lf 122609640030268) (lf 16577880247) (lf 16577880247))) (node (node (lf 14295408773) (lf 819744752848519196) (lf 93462515286058) (lf 14295408773)) (node (lf 1126004372998078634) (lf 1135024762163740696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555800657) (lf 860277698176778252) (lf 53332555800657) (lf 53332555800657)) (node (lf 1056891) (lf 14966030416) (lf 1056891) (lf 1056891))) (node (node (lf 1319063) (lf 1116994973108994106) (lf 1099008059235991600) (lf 1319063)) (node (lf 1477237858288402502) (lf 7084387486198430908456) (lf 1477237858288402502) (lf 1477237858288402502)) (node (lf 15503777959) (lf 1044957719029415956) (lf 15503777959) (lf 15503777959)) (node (lf 3293461) (lf 765703205245239334) (lf 3293461) (lf 3293461))) (node (node (lf 57727649128485) (lf 1135030264486920288) (lf 57727649128485) (lf 57727649128485)) (node (lf 133605361377491) (lf 8855446061760190873654) (lf 133605361377491) (lf 133605361377491)) (node (lf 62129722695761) (lf 1004410480452206634) (lf 62129722695761) (lf 62129722695761)) (node (lf 3178833) (lf 1099005861554978920) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1335431) (lf 3178845) (lf 909804095509233676) (lf 1335431)) (node (lf 1053937981793255562) (lf 954848888546885648) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327403610181) (lf 8265069192104676802624) (lf 64327403610181) (lf 64327403610181)) (node (lf 7852679219) (lf 107764957872176) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771370446980) (lf 100066497314832) (lf 909817289648767012) (lf 85771370446980)) (node (lf 16308986035) (lf 1117015860944044048) (lf 16308986035) (lf 16308986035)) (node (lf 136904298930391) (lf 9298239996915272777818) (lf 136904298930391) (lf 136904298930391)) (node (lf 16712114409) (lf 1004418178778546244) (lf 16712114409) (lf 16712114409))) (node (node (lf 6107144219) (lf 864783498371137576) (lf 9003074050948594499626) (lf 6107144219)) (node (lf 1564855) (lf 8855220867485170778140) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 945832893937762316) (lf 1876131) (lf 1876131)) (node (lf 2056383) (lf 1044957723592818776) (lf 2056383) (lf 2056383))) (node (node (lf 6509830169) (lf 954876383787122766) (lf 945863679390908484) (lf 6509830169)) (node (lf 13557596300) (lf 8855419032465845207080) (lf 13557596300) (lf 13557596300)) (node (lf 1117020816129425576) (lf 891802892548751396) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3227941) (lf 118756383326256) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3342691) (lf 1062926485121794060) (lf 10000343173)) (node (lf 4094042125) (lf 819750793317302288) (lf 4094042125) (lf 4094042125)) (node (lf 134704738771093) (lf 9298276011418640646208) (lf 134704738771093) (lf 134704738771093)) (node (lf 112434676557187077582389332) (lf 14966030384) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 82209907429036952849072140) (lf 138551552344080) (lf 1098968476816998436) (lf 82209907429036952849072140)) (node (lf 1499191) (lf 1116985074618007576) (lf 1499191) (lf 1499191)) (node (lf 1126021967331868874) (lf 122605479723028) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 16980599019) (lf 945864779774967878) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569877) (lf 1080971124630487086) (lf 945863679390810160) (lf 51131384569877)) (node (lf 1613893) (lf 8265069172313467502620) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 738671709124853780) (lf 7315693637) (lf 7315693637)) (node (lf 8657969217) (lf 1099005860212703327) (lf 8657969217) (lf 8657969217))) (node (node (lf 2751766533) (lf 1080980471888609364) (lf 115454895603792) (lf 2751766533)) (node (lf 999912930287337614) (lf 7896071250339426730030) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 9224444023324234301610) (lf 1044925280483532836) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 127552476479548) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 1062930883168043028) (lf 13355786375)) (node (lf 855780147877691534) (lf 927843783054671888) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 119311441748167) (lf 8855446074954330406990) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549861) (lf 122607492628530) (lf 16980549861) (lf 16980549861))) (node (node (lf 46731190542357) (lf 119859854393368) (lf 765703200144965670) (lf 46731190542357)) (node (lf 2040001) (lf 1080977167783411736) (lf 2040001) (lf 2040001)) (node (lf 12839366271999406669852) (lf 118756383383640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672658419772) (lf 1004421477716131914) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 864793393975787578) (lf 127550328799280) (lf 270359)) (node (lf 5436399685) (lf 9298167905236374257692) (lf 5436399685) (lf 5436399685)) (node (lf 1892455) (lf 1004413777510744084) (lf 1892455) (lf 1892455)) (node (lf 3293443) (lf 945837294735736852) (lf 3293443) (lf 3293443))) (node (node (lf 100617059360903) (lf 1080983764853276739) (lf 100617059360903) (lf 100617059360903)) (node (lf 50033618231379) (lf 9150566940944269787182) (lf 50033618231379) (lf 50033618231379)) (node (lf 7449731119) (lf 122606687223846) (lf 7449731119) (lf 7449731119)) (node (lf 3293509) (lf 115457848393808) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033385995) (lf 3359103) (lf 972858889547218964) (lf 5033385995)) (node (lf 7583703081) (lf 1117005965339246608) (lf 7583703081) (lf 7583703081)) (node (lf 53332287348761) (lf 9150593983432754987092) (lf 53332287348761) (lf 53332287348761)) (node (lf 9150697582724241866934) (lf 6376095804) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 945849385739485226) (lf 5838921751)) (node (lf 4362575931) (lf 1135026961187029016) (lf 4362575931) (lf 4362575931)) (node (lf 106390194929471084095471648) (lf 765688908842614796) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1056831) (lf 972892981051457618) (lf 1056831) (lf 1056831))) (node (node (lf 1269911) (lf 954868685058244672) (lf 1062947375842721842) (lf 1269911)) (node (lf 12175328519692063694914) (lf 7822284270745919422504) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7047274537) (lf 1098959680724262932) (lf 7047274537) (lf 7047274537)) (node (lf 3424537) (lf 91268592566310) (lf 3424537) (lf 3424537))) (node (node (lf 11342766217) (lf 85763786211344) (lf 11342766217) (lf 11342766217)) (node (lf 8929188018558074372242) (lf 8855301948771138011194) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 111225898279995991999184976) (lf 105014769614890) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3227987) (lf 738667308729532428) (lf 3227987) (lf 3227987)))))) (node (node (node (node (node (lf 155659) (lf 3424597) (lf 738667310877016076) (lf 155659)) (node (lf 128104447385737) (lf 113254932348944) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933972369477) (lf 8265096210403906191418) (lf 48933972369477) (lf 48933972369477)) (node (lf 111225898279994892218925104) (lf 122606955757610) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 13624254603) (lf 3539327) (lf 8707610890496253411364) (lf 13624254603)) (node (lf 62126769446953) (lf 1117009263874179088) (lf 62126769446953) (lf 62126769446953)) (node (lf 66526963769429) (lf 8855419057754612645974) (lf 66526963769429) (lf 66526963769429)) (node (lf 13872528070710259515496) (lf 129749620613180) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 14429905047) (lf 963877533110681628) (lf 882798990016872490) (lf 14429905047)) (node (lf 68723570860061) (lf 1135039055815114776) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564909216) (lf 105012756185100) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 974943) (lf 1044950569250971730) (lf 974943) (lf 974943))) (node (node (lf 1564823) (lf 1008911880586788928) (lf 1062958370958917692) (lf 1564823)) (node (lf 15772278987) (lf 8265069178910537269288) (lf 15772278987) (lf 15772278987)) (node (lf 8121032745) (lf 1004396186398179364) (lf 8121032745) (lf 8121032745)) (node (lf 3391773) (lf 882798994580340778) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3318163) (lf 1044912086343614476) (lf 1335443)) (node (lf 3288686605) (lf 819747494782369808) (lf 3288686605) (lf 3288686605)) (node (lf 64327672045589) (lf 8043744292016778559552) (lf 64327672045589) (lf 64327672045589)) (node (lf 16443662547) (lf 111057050353712) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723143) (lf 107215269134352) (lf 1044925280483147812) (lf 5301723143)) (node (lf 1466533) (lf 864776894657298456) (lf 1466533) (lf 1466533)) (node (lf 136354006221012) (lf 105013293342740) (lf 136354006221012) (lf 136354006221012)) (node (lf 16712016089) (lf 1044942872669577284) (lf 16712016089) (lf 16712016089))) (node (node (lf 14698127515) (lf 1134999476013858856) (lf 107756703416368) (lf 14698127515)) (node (lf 96718788228421268288176160) (lf 8264979100320919928860) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1990891) (lf 76972190040076) (lf 1990891) (lf 1990891)) (node (lf 1958079) (lf 1098997064119607384) (lf 1958079) (lf 1958079))) (node (node (lf 15100813469) (lf 1008919577168183374) (lf 972885277826285636) (lf 15100813469)) (node (lf 44535523139655) (lf 9298239969427482083368) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742763) (lf 122606553006116) (lf 7315742763) (lf 7315742763)) (node (lf 3211559) (lf 882803392626851890) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 7231862348601457147924) (lf 13221601413)) (node (lf 7315169293) (lf 981880382318559248) (lf 7315169293) (lf 7315169293)) (node (lf 9002984002601856041108) (lf 9150539936938691559502) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104933028083) (lf 134153237332016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5570207763) (lf 107214597963800) (lf 8707755005684329529380) (lf 5570207763)) (node (lf 12282388647) (lf 954865381221548056) (lf 12282388647) (lf 12282388647)) (node (lf 53332555817045) (lf 12818907184) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250203) (lf 122608834805830) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 878307492667850806) (lf 1098986069003108400) (lf 85837127663780156267462668)) (node (lf 1630279) (lf 8265096193911231774748) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 81370236190740) (lf 15906709733) (lf 15906709733)) (node (lf 17249050817) (lf 738667313829806092) (lf 17249050817) (lf 17249050817))) (node (node (lf 1026913085091496068) (lf 1008923975214694486) (lf 972892974407680082) (lf 1026913085091496068)) (node (lf 7583965263) (lf 9298023799943902789678) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091627) (lf 1098983323445657636) (lf 139104396091627) (lf 139104396091627)) (node (lf 3350935) (lf 972885280779075652) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3473785) (lf 81369229656084) (lf 13356032135)) (node (lf 3288719401) (lf 963875879145439248) (lf 3288719401) (lf 3288719401)) (node (lf 8191327264458147414166) (lf 9298276019115222040654) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121147447) (lf 1099000916571226162) (lf 8121147447) (lf 8121147447))) (node (node (lf 10182981046451145187332) (lf 136350381572120) (lf 801731997163995174) (lf 10182981046451145187332)) (node (lf 33539064487979) (lf 1008922871206674456) (lf 33539064487979) (lf 33539064487979)) (node (lf 778327) (lf 127558315212904) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 1062960569982378058) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 778267) (lf 963872585778118714) (lf 1044953867785797680) (lf 778267)) (node (lf 7047159879) (lf 7822203205952626606120) (lf 7047159879) (lf 7047159879)) (node (lf 16577798375) (lf 1004418175557320724) (lf 16577798375) (lf 16577798375)) (node (lf 3408145) (lf 90169080774692) (lf 3408145) (lf 3408145))) (node (node (lf 8486285992611741450374) (lf 1135026965952036954) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 102158438020455122562727954) (lf 8855301946572114755638) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1062954526560845862) (lf 16040943823) (lf 16040943823)) (node (lf 3244363) (lf 115457848475730) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1106053) (lf 3473751) (lf 765688905688498188) (lf 1106053)) (node (lf 3959808043) (lf 136347495104528) (lf 3959808043) (lf 3959808043)) (node (lf 51132995624981) (lf 8265123232001670463546) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153054011731837160) (lf 1062954526829281322) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624500363) (lf 89620666875920) (lf 765702101975515172) (lf 13624500363)) (node (lf 32439284424723) (lf 1080981565829988368) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426865689) (lf 9150593984532266614870) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872528070710125199448) (lf 891820484734795844) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 10330573015638421454868) (lf 1080953531236483100) (lf 1044928579018129450) (lf 10330573015638421454868)) (node (lf 8389107741) (lf 7822176177757792567324) (lf 8389107741) (lf 8389107741)) (node (lf 942183) (lf 1004410478438940684) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1098993770618060882) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 1080969471201927232) (lf 134148203872316) (lf 8191210140627507527822)) (node (lf 129206509461643) (lf 8855392010868080934952) (lf 129206509461643) (lf 129206509461643)) (node (lf 136905372803301) (lf 1004400584444756004) (lf 136905372803301) (lf 136905372803301)) (node (lf 3522845) (lf 97865662087216) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 909804095509331980) (lf 1409392645)) (node (lf 7315218469) (lf 954855485616750608) (lf 7315218469) (lf 7315218469)) (node (lf 134704738771155) (lf 9150566950839874437184) (lf 134704738771155) (lf 134704738771155)) (node (lf 16846315731) (lf 115461539381296) (lf 16846315731) (lf 16846315731))) (node (node (lf 11745222791) (lf 119859854393360) (lf 909817289648865316) (lf 11745222791)) (node (lf 16443138213) (lf 1008892084880637976) (lf 16443138213) (lf 16443138213)) (node (lf 51133398278219) (lf 115461539487826) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615723) (lf 1062972120760156228) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698111115) (lf 878307492130979886) (lf 118753161871408) (lf 14698111115)) (node (lf 581699) (lf 7600923335263932383260) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1062954524816015372) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 129749620613212) (lf 8658067569) (lf 8658067569))) (node (node (lf 319523) (lf 1135020366734786638) (lf 9003074065242245660740) (lf 319523)) (node (lf 43435743043599) (lf 8264961095818015064110) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726091) (lf 972882533879054372) (lf 15906726091) (lf 15906726091)) (node (lf 3408175) (lf 1044932979212484658) (lf 3408175) (lf 3408175)))) (node (node (node (lf 7231862348606289805445) (lf 3506545) (lf 8707628896098669903892) (lf 7231862348606289805445)) (node (lf 26941189349415) (lf 1135002771930857488) (lf 26941189349415) (lf 26941189349415)) (node (lf 48934106587207) (lf 8855401038958056620110) (lf 48934106587207) (lf 48934106587207)) (node (lf 16443662549) (lf 882803389875388466) (lf 16443662549) (lf 16443662549))) (node (node (lf 10403094675) (lf 107215269134360) (lf 1062939679261327396) (lf 10403094675)) (node (lf 1581239) (lf 1080969471201902616) (lf 1581239) (lf 1581239)) (node (lf 51133398294557) (lf 122608835166278) (lf 51133398294557) (lf 51133398294557)) (node (lf 2072701) (lf 1062972120894373958) (lf 2072701) (lf 2072701))) (node (node (lf 720662262378037388) (lf 981891933365026870) (lf 1044943972181000240) (lf 720662262378037388)) (node (lf 118211393151111) (lf 8043744272225569259548) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443613413) (lf 81370236289044) (lf 16443613413) (lf 16443613413)) (node (lf 17248952545) (lf 76974941405196) (lf 17248952545) (lf 17248952545))) (node (node (lf 56628540153895) (lf 1117010368419266646) (lf 1099005860212703324) (lf 56628540153895)) (node (lf 62127843434513) (lf 8043735274921919152174) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175177957) (lf 105014500917286) (lf 16175177957) (lf 16175177957)) (node (lf 3473729) (lf 1098986070345678916) (lf 3473729) (lf 3473729)))) (node (node (node (lf 92368171745412) (lf 3219847) (lf 7748515297854340235284) (lf 92368171745412)) (node (lf 35737416622121) (lf 1116998268757737488) (lf 35737416622121) (lf 35737416622121)) (node (lf 1777753) (lf 9150548947436481200212) (lf 1777753) (lf 1777753)) (node (lf 16712130775) (lf 122608834625596) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 756694358065217564) (lf 1044926379995037734) (lf 10537312389)) (node (lf 102816351084699) (lf 981902372551442456) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827031) (lf 134155384979572) (lf 1827031) (lf 1827031)) (node (lf 140754468946156) (lf 115461539381328) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 778255) (lf 1008908582051905594) (lf 134148203970608) (lf 778255)) (node (lf 7047159889) (lf 9297942731852075089960) (lf 7047159889) (lf 7047159889)) (node (lf 16040911015) (lf 81370236551188) (lf 16040911015) (lf 16040911015)) (node (lf 3522833) (lf 972867688593031204) (lf 3522833) (lf 3522833))) (node (node (lf 26940786663461) (lf 1117015865977405536) (lf 26940786663461) (lf 26940786663461)) (node (lf 118211795902611) (lf 8855401025763917086774) (lf 118211795902611) (lf 118211795902611)) (node (lf 16040714415) (lf 105014769451050) (lf 16040714415) (lf 16040714415)) (node (lf 3359055) (lf 1044953869933412440) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 8707628891700623392780) (lf 1597573)) (node (lf 102816082649227) (lf 837755296490422288) (lf 102816082649227) (lf 102816082649227)) (node (lf 51133264076869) (lf 7822347334334842257472) (lf 51133264076869) (lf 51133264076869)) (node (lf 140753663525096) (lf 122607492284464) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 9887580933094851559428) (lf 92363473354768) (lf 8707628904894762926116) (lf 9887580933094851559428)) (node (lf 12550856883) (lf 1117012562409111568) (lf 12550856883) (lf 12550856883)) (node (lf 8120901657) (lf 9150593986731289870426) (lf 8120901657) (lf 8120901657)) (node (lf 141303956283609) (lf 122608700489796) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1269787) (lf 783718705078321192) (lf 8707836073776157229098) (lf 1269787)) (node (lf 516143) (lf 6862972507520915324956) (lf 516143) (lf 516143)) (node (lf 1925349) (lf 1004413776973873164) (lf 1925349) (lf 1925349)) (node (lf 2056439) (lf 118753631895640) (lf 2056439) (lf 2056439))) (node (node (lf 6509830173) (lf 1135012670153392192) (lf 1099005860212703292) (lf 6509830173)) (node (lf 15906463885) (lf 8855401018067335692328) (lf 15906463885) (lf 15906463885)) (node (lf 1117024664621465828) (lf 882795693293994020) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3490079) (lf 111059801817136) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3162467) (lf 76971988451340) (lf 4630683653)) (node (lf 4094042149) (lf 1080956277062172688) (lf 4094042149) (lf 4094042149)) (node (lf 134704470319253) (lf 9298167925027583557696) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 122610042732592) (lf 2007157) (lf 2007157))) (node (node (lf 44533509398541) (lf 131954482479120) (lf 90166127984676) (lf 44533509398541)) (node (lf 2007189) (lf 954855485616750616) (lf 2007189) (lf 2007189)) (node (lf 104576584825608357357895706) (lf 76974941528076) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8255266875) (lf 909835982755938374) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129505521685) (lf 1008901984982138926) (lf 134148203708464) (lf 51129505521685)) (node (lf 1630403) (lf 9298023790048298139676) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1098955282677751820) (lf 7047258181) (lf 7047258181)) (node (lf 8658034785) (lf 1062977062656868447) (lf 8658034785) (lf 8658034785))) (node (node (lf 1400995) (lf 1008922875703066708) (lf 8560262136579375169606) (lf 1400995)) (node (lf 113813078204559) (lf 8264979110216524578862) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250187) (lf 90166329573412) (lf 16846250187) (lf 16846250187)) (node (lf 3326259) (lf 108860778528828) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9597689991) (lf 3277173) (lf 945837291111579668) (lf 9597689991)) (node (lf 96218744414351) (lf 1080963973643681808) (lf 96218744414351) (lf 96218744414351)) (node (lf 103366625961301253300994070) (lf 8855419053356566134862) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16712114405) (lf 972882534818578482) (lf 16712114405) (lf 16712114405))) (node (node (lf 7748434236364146507923) (lf 117658683621400) (lf 8707908128071660404772) (lf 7748434236364146507923)) (node (lf 16711688375) (lf 963883575726948376) (lf 16711688375) (lf 16711688375)) (node (lf 68725987057693) (lf 115461539823698) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 945866978798223434) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 86321998758028) (lf 1116992774085738550) (lf 115454224498736) (lf 86321998758028)) (node (lf 1035941177349128326) (lf 9150566931048665137180) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16443547813) (lf 1004410478975811604) (lf 16443547813) (lf 16443547813)) (node (lf 3195139) (lf 81372987654164) (lf 3195139) (lf 3195139))) (node (node (lf 100617059377319) (lf 1008926176385433690) (lf 100617059377319) (lf 100617059377319)) (node (lf 62128917192721) (lf 9298113871936450363438) (lf 62128917192721) (lf 62128917192721)) (node (lf 1957999) (lf 1004410480183771174) (lf 1957999) (lf 1957999)) (node (lf 3178821) (lf 1044943974328762438) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1138699) (lf 3441021) (lf 891794096254402580) (lf 1138699)) (node (lf 62125695688721) (lf 981897974504865808) (lf 62125695688721) (lf 62125695688721)) (node (lf 48934106603545) (lf 9150566961834990714964) (lf 48934106603545) (lf 48934106603545)) (node (lf 16577781975) (lf 118760074313788) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 878301993364799516) (lf 882798990016774186) (lf 954848892909928580)) (node (lf 1126004372998078618) (lf 1008926169741606936) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 106390194929471084095537232) (lf 1004392886252634124) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 1056887) (lf 127558314950736) (lf 1056887) (lf 1056887))) (node (node (lf 1319055) (lf 1116999922454822970) (lf 882803388063383602) (lf 1319055)) (node (lf 1477237858288402500) (lf 8855274917277769089064) (lf 1477237858288402500) (lf 1477237858288402500)) (node (lf 9076870068535266164902) (lf 1062930883168428052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326229) (lf 91268592304166) (lf 3326229) (lf 3326229))) (node (node (lf 11342766245) (lf 1117024659922944112) (lf 11342766245) (lf 11342766245)) (node (lf 120410953375891) (lf 7600923351756606799930) (lf 120410953375891) (lf 120410953375891)) (node (lf 62129722695729) (lf 891817740988891178) (lf 62129722695729) (lf 62129722695729)) (node (lf 3211601) (lf 666609714691473420) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597575) (lf 3195229) (lf 76971183046668) (lf 1597575)) (node (lf 1053944578863022218) (lf 981870486713761808) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 48933972254741) (lf 8855365002464456196160) (lf 48933972254741) (lf 48933972254741)) (node (lf 8255332403) (lf 107758515421232) (lf 8255332403) (lf 8255332403))) (node (node (lf 1171471) (lf 102258473984016) (lf 90165322580004) (lf 1171471)) (node (lf 16308920467) (lf 1135030259721961488) (lf 16308920467) (lf 16308920467)) (node (lf 136904298930389) (lf 9298276025712291807322) (lf 136904298930389) (lf 136904298930389)) (node (lf 16712114393) (lf 972885278027612228) (lf 16712114393) (lf 16712114393))) (node (node (lf 6107389979) (lf 1008898686447255592) (lf 97860561813552) (lf 6107389979)) (node (lf 1564847) (lf 9297978754052024352796) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 1004418175020449804) (lf 1925351) (lf 1925351)) (node (lf 2023663) (lf 1062968272133914712) (lf 2023663) (lf 2023663))) (node (node (lf 4362346513) (lf 963883580894396494) (lf 972885277557784644) (lf 4362346513)) (node (lf 129755929673868) (lf 9150566937645734903848) (lf 129755929673868) (lf 129755929673868)) (node (lf 1117024664621465768) (lf 1004411579561197604) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3260709) (lf 9127559216) (lf 3260709) (lf 3260709)))) (node (node (node (lf 11074084997) (lf 3178861) (lf 8707836057283482812428) (lf 11074084997)) (node (lf 7315365937) (lf 864786790262095888) (lf 7315365937) (lf 7315365937)) (node (lf 134704470204565) (lf 7896161339924160348238) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250681428) (lf 127556167467056) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 10035389090458612408334) (lf 107212852920344) (lf 882795692287361060) (lf 10035389090458612408334)) (node (lf 30239992635415) (lf 864786790262095896) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 105014367420452) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 16980599003) (lf 1004418178912763974) (lf 16980599003) (lf 16980599003))) (node (node (lf 51131384569869) (lf 1116988376039227438) (lf 972885277557686320) (lf 51131384569869)) (node (lf 11953940565910645915652) (lf 8855364982673246896156) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7315693605) (lf 1004392886789505044) (lf 7315693605) (lf 7315693605)) (node (lf 8657838145) (lf 1099005867393450088) (lf 8657838145) (lf 8657838145))) (node (node (lf 6778331173) (lf 1117009263874179107) (lf 118753430536272) (lf 6778331173)) (node (lf 1071978770998050958) (lf 8043645202929371578414) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1941613) (lf 1044957720103157796) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 129751499767868) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11208351879) (lf 3375481) (lf 1098959680723877908) (lf 11208351879)) (node (lf 1071961176664260774) (lf 981886979388424208) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804250415315) (lf 9150593980134220103758) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980549845) (lf 1044932977064927282) (lf 16980549845) (lf 16980549845))) (node (node (lf 46730922074117) (lf 123156241842200) (lf 801731996492890150) (lf 46730922074117)) (node (lf 2039977) (lf 1117005965339246616) (lf 2039977) (lf 2039977)) (node (lf 12839492374438441811996) (lf 122610043125848) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 111057050501194) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 270351) (lf 878307492936286266) (lf 129749620490288) (lf 270351)) (node (lf 5973270597) (lf 6715398561528040243240) (lf 5973270597) (lf 5973270597)) (node (lf 7047274567) (lf 105013293219860) (lf 7047274567) (lf 7047274567)) (node (lf 3318163) (lf 81372988014612) (lf 3318163) (lf 3318163))) (node (node (lf 127005875364007) (lf 1080983770423492698) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033618214931) (lf 8855446057362144362542) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 1004418176765280294) (lf 16175194347) (lf 16175194347)) (node (lf 3342661) (lf 118756383326288) (lf 3342661) (lf 3342661)))) (node (node (node (lf 5033517067) (lf 3383707) (lf 1098959680724238356) (lf 5033517067)) (node (lf 4362477585) (lf 1135020364117164048) (lf 4362477585) (lf 4362477585)) (node (lf 8120901719) (lf 9298167936022699835476) (lf 8120901719) (lf 8120901719)) (node (lf 2039929) (lf 14966030396) (lf 2039929) (lf 2039929))) (node (node (lf 12282159251) (lf 878307490923020316) (lf 972870983906361386) (lf 12282159251)) (node (lf 35738222026781) (lf 1080987063388209176) (lf 35738222026781) (lf 35738222026781)) (node (lf 106390194929471083827036192) (lf 1004396184787566604) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1007735) (lf 972892974609006674) (lf 1007735) (lf 1007735))) (node (node (lf 1269903) (lf 954870336271843392) (lf 107758314094652) (lf 1269903)) (node (lf 12175256455500754599946) (lf 8855301938875533361192) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121032805) (lf 1099000914557960212) (lf 8121032805) (lf 8121032805)) (node (lf 3473689) (lf 972868788104658982) (lf 3473689) (lf 3473689))) (node (node (lf 15637749927) (lf 92361661284368) (lf 15637749927) (lf 15637749927)) (node (lf 8929206032956583854226) (lf 9150449853951027707962) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 111225898279995991999184944) (lf 972882534281707562) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3277139) (lf 7231862344203410636812) (lf 3277139) (lf 3277139)))))))
set_option maxRecDepth 524288 in
private def p29953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1166273845888af139c22b445b89ce116a1d9c4e907650dfe198837e87030cc41c0437d86620df21f3c33307cd13ee27184fa89ef138c27b44f989c613e2203c41f080d4ace0d192b883f707ec95952a786364a9a1a2c33506894836276920c83f307e494e5291836a4a4294fc1b7253d4a1e18d9286a5330cec94c526183424982922c73f2489078605781e0a4bb18cc92e5227865a489a96ac1a72415492e276924aa4230c7c90852d38a9647ea903c31b240d097e18f825e84cb0c7c13243c389e20f0a10cc1b7043108760db821c843706dc10d44bd89da12f21c8c33907210ef627883bc877713c41dd43c189e20f02166c31d05990fe619d83f885f70c6c17d42f586360bd2179c31b05e507a60da81e883cb06d40f241eb836a07aa10fc1b7043d100619d840087f70cec1fd41e3836a078a1acc33706b111b6277846c88d713bc235446989de11a28f5c31b23d50a960dc82a4844306dc1104357866e0d5a1a9c33706a50d5619b835487ff0cec1ff446589de1192233c4ef08cd4b462f191ec898b13b426244c189da130225fc4ed097d130e27684c28a0713ac281450189d61402282c4eb0a090d6e19b835aa59f154c92b528f86764a3a93ec1b724f949960d292648c2f06d430b52cd8bca1852965c10f259320b43bec8650ef909860f181e90ade0982963c25d015e01aa3ddc8650f754b1632087dd10b14b0e0d2832aa5831dd442c52bf8b8e1734298435b80ce15d41ad52bd83721b0435d82a4a57702bc055802aa573138c39f84faa56f09ec13e8a6ca56b14540e352b3836615ac92d800f03d14ac60ca82ff0236050a957c5470b394ab639b848709aa2ffc0cb92ab906a050c3c7c7d50f1d4a860d192a0a55309fc1408a36a54f1b0417a44ff89c613fa1a2c04106894a962b5859c88eb123c243847515e14a8e2f085df0a6149c6416886390ca218a5ffc4e3032e135427d4b358ab249c2595cbff166a0bf45955165a28e417c20991649fef40cc7fb841320554a86271873f09f649248f4529f867216ec29842f786360bda94ec03f2537016c035529981a60ffa94bc03d01ee4a5600d806aa52713bc27584a4a523016c0f4528f89da13bc1fc528d8ae615bc395429383620a4a945c27717892ffe181830917fd4a2611f82491ff50ff619d80d307f94a1e36082f6a47f1d0c91f528586760ff2941c03d00e14a0619b856906ad211e0da856b03c9094e05083150bb61cec1eb82530c0a1eb642387ac85f30c6c17c527f86361b0417c527d8b76023c10f4263863e098a93cd27924f64044114903aa4f7475c1129016a4f3403c80c82332051478611e91e0a4ef17b42f48530a4eb1cbc36f52738a7a0cfa3eec8270fb91dd641387748eef1f1c3bb5271809a071a937c71b0e1a14127f8cfe71fe210447e451ef8aea47ba936c5470ad649420f0c71d0e320784132526b890e13ea934c75303520caa933c5db062e09dc0508250a4cb1d1c19543278e620c440d1830b064d498e3998324a4c3138c39d83d709f9497e92887410e5546be19b84f109de0d6a283c7530a0d1a8e34986a30e551ece43687b28a0f13ac0d48506a187430c2a1853f235d430e860853b2185497606a840085870c54161525b8a9a071a922c31124894966238847d15d9495e02281c6a48f0c4439d924704a61f2492ac87f0f59494e415878790ea1e1a928c6bd0d7614c20e3c1b3038d079e0da81e6a3df06d48f7524f8d7e1bba926c11d096d094e2ed81cb04a50efe27880b3077d492e36183f1098149263e88831906620c2923c315248b068c194524380864814015524186361b2491fc5df0e550566276831b0d961caa0abc15702e6056291ec429018a039291dc539038148e62f28612a46f1b0439552358e861ba2919c5c50a22190a918c80910fe1de2917c6d3084e190a916c09d029605340c7484190ba2102915c6d50c851d6e3ad88570c851f963f2886d0fad48a600c801100d9489e2a0803708520cfa912c60b0c121caa911c415018e0392910c19702e213ec3c8887f1051487e072921d8f3e1dce4228772a43703ec33292198226485e34692158f0220cc43452138bc6184a908c5e504c5483e18a80f90cce0b1434687b910fe217a906c6bf098101d6042809c80e701d40078072a41713ac28352098d221a8439546178ad607fc164806303d1184630887110c2d481e36482f4a40b033c066818e877f17bc1df5203863e0982849c4f10bde0f0a379c23321251bc6378870d0de5480627883be908f21fc42351ff90da1f923ffc75b0ffd47f63f3885d0ff91fae3f2886d107d1e9e43787a684bb0c7c12e475f8ebe1faa8fdc43b23f11e9643687a4a3f30cd41a251f7818247d6417876b909a1daa081c101020a00aa07fc10301fe00aa195c319065547ce0508273017d47c630985470c2947be03381e8a3db13b41c283bea3d7069419551e986220c9a8f3d1e5201e091c88151e5847608e41119016a3c73fec85482352111478612082272221477e244848708e22bca8eec36106da3f528edc1b50a420a840f551d98e2a1c3409282f6927b24f44c888a704ee24ba49ed1d9127a09cc45b51d984ea0a2c44d507b84ea0a2c5264407880e105c83d4f45a3b23d540188f44a3b300bc01a8f46a3af092411f8233201d4756119823f048a42228e9c1a30649) (ReplayFast.packedGroup 6 0x318a53ecaa1078e29f29e7c1270716130a8f8c70d0d8a1b248f88530a75f05fc1a383b708ae0f6c25f5335a66a4ebc01553cd8e76170c35884c90dc14dfe10e85e726fd2a762f780b307811be637c936f279a2a741e88aa0a79b0f541e98ca0a797426480c822d21e94f2617693c923d14bfe10782fd0d72047c97f82ed27931f043e553c7810a1eae2d8821c8f53068c97f46f9a6de4f1a125c20f05fa092c3d487ab24aa1f3c12886f923d14f1e3a185d124264f1c54e83c918bd4f1e1e983c514f916860cf92670e7a49543e483288b3f167c28a85a0a78b028c0c983cd27874d449e0d1f5017949b639d81a124d91e563ca80bca77f068427180bf0eca1dac3b0882f021613fa9dec03b01394eee1f58468a73f17bc9cf53b984ba4ede0c282cca76b1ac437047bd82261e043de53b3807a01b29d8c3b10fe220ba9d7c12101d605429d3c4d3033a4e9a9d6c10708d54eae42b87aea753134c91053a789124a2627d92890dbd4e962008448a62f1cc498b53a3a576098a9ced39d07d61c5c26053a186760ce425f539f8166098a9cec3eb097e11a41c68102a7370efc93e92daa7330e3409784c28c0317643b2876d0fde213c3005397870a1c34388939589864e4e0bf9200a7234c7c0a252b78efa1e42910c5c305060f5c3989261256e20bc3809220a71f010c03a538da63e1b7a9c5c04301394e260bf84c2a5b702cc96d536186364d829c3c03d24f600aa9c2c03d25cd4e0e94484faa7031df43e68328a6ff16ec900530f8d7e4c3a964c197091203749648bfea6fb10fc8fc537b824e055297bc1a325ed4de693e839aa6ef03740a04815902a20aa9bad1e9028a4dce3c687d0a6e3028c05e526d8bb2028c936536f8e8a4c529b6c121024600aa935c0f9022518061d983670c0903062c2860124d603023cac76b0f294dae092927ea6d313fc964d2c902294d9e3a286c10ddd4d9610790f4a6c719cc39553618d8a0bdc316c62d0e554d7e0d2935d8ea20caa9adc5dd04a14d663e8883109fd4d5e3af8796a6ab01740365353861a1ccc8f4535189ae1cc427e534f82361acc176534d8e9e14129a5c5b104354d262aa91f8a02708e480953478e9e4c529a2c73326814d0e3a88614a68347a4370933f90ae1f2a99ec7e3105d4cee3a192f887e70fcc01552e1a5c2180a99cc1a109264cde27f92c902254cd604d80f102a14ade39d92b724c14cce12e82630bd2087a998c493018247d427f532fa4aa1d92996c32526574ba408952fd89ae4bf2994c6cb09894bf60cb83d70506025493092fd105e05943b580bca64f400c8098223203d4c9613980a1264747a498080bca64304c4261531f8f1e21ea98ed015048e445a98dc05b03cd4c661cb9200a62f4adc27e5315834e1412989c56907754bae975810ca623049c26144b7823a134435884b6a61f0e1426152fd832e4bf2986c385077d4c2e1c2930982621b2c261530781ba050a303c71f08d5180630386f90c014c160ca93038e7a47a2980c76d0fa14bfe39f91e8a5fb498497dd25302894be62e89212a5ef1cfc8f492f5a49213f2979c5490b394bc642586048fab1cfc3ea52ef8bb20d241d952ed8fa62142975c7870ef54b8697084fea5d31e043e852e7a4f601ba972c11d0d620f7425a52e389fa4b86418884ea5bf49ac05f52dd8bca480a96dc5ef24054b662a585690b394b5e3ff87daa57313ec95bc6e12513215c415527b80ae01640c7475d8eba1e5a2ccc5470b3147de1eb91f724c149ce0b8883ca4db02f4301926b8ede2142931c09d249b00640355247908a144a91fc5e30c1948f605180bea4771044829522f81f6221a916c075013a02ac12e52219096180a90dc5e504bd47ce42b86e2a3a7010c916488789c64882130c1b504c12216241921a910708f493d42538512094a440c73724d521fe143924690eb14ec917487384f24ada35ec6bd247d21be122928890db06d493648658622498a42ec32d24e52136272924c906706b491d4827806e48f2194c3110651094618b825087070cc41c14819833e47ca27ec4e309f90b1618a82c483ab06bc0ea4255862e09520e0c1ad03810a560d882948fab0c448e9432586220c92191c31106450cfe196833e87cb0ccc1f243e186660f821f4c33307d10f8e19983e2896f139425b43b189d20ec23c9c7d50f251f4e3ea87d28f8b1f543e247838faa1e0a3b7c7d50edd05c641981708f1b20cc3c647f390661fca3e3c83310311db6419876c8f0320cc3c0400d8f8e00323d1c7c70f451ede3e387b68ebb209c3ae4825904e20923b1c8270ec5200641388009097213442547f1909a1fc23f1c84d0fc51eae42687aa900f2194403480d90ca20323f0c8650fc1215e43a8872902b21d440a480590ea20123e0c8750f8120e643f88388ec321fc3b0481390fe204a404c87f10111fbe43f87ee8f7f21fc3df47b990fe1ee2422c84510ad208e42288229043217441047e790ba1f9a3fbc86f0fed20de43688368eab21b43aa47fb90da1fea385c8870e1521f6440870a907b2214385483b91061c2a41cc87d0e15144e41c8512906f20dc2894799907a144a3cbc83b0a2505c63cb81708f2b1e540b847938f3205c23c8c79302e11d863c88170801b1d84006475d8eba00323acc75900191d5e3ab800c8eab1d5400642ed86260bb225ac4e50969)) (q (ReplayFast.packedGroup 6 0x88c70c4cd780f6335c115824519f650f46974cd780f6335c67a82451d5533d66fe822b1be1335e66b8cf50456379c6a04cf5845610946f38e0299af151401c8dbb045638240e081ef1bce37b2609c7d310d501ee65c8d9500f633d2592cc13182a132c596407b9b1a2c9469d8d0b056e371c6a9861d0a8236446b1800319ae01ea6b1c2e70c3a0a543d988530c86335e36b8db4964b36340bc818101b20aec0a98b248f6f0a543db8798964b2c942018413083e36a46d7869f094e117466b8da497f31ce41944b259b220c6c18c8de71b060b9c6b1865f164a0c245fc4d6386360c646b18b2d06162c826b1c31b06320c241878c008ee703943b987db067d01ee321944510b1014e0d7807b00a600326afc0d301ed354e2118db49a6b149c3314d1b895e0f9a66bc35d1b3532e665c82a719ae0aac6e34cd799720a9c67a8cd71a17379c6c14cd799720a9c6ca8cd719ea346ca368d3b06360c7415280c3287e36a4208861b1a16354c6e08eef1b21346ea1f8da90822186c2938e0f1b06346c6e08d351aa70e5c6da8da100fe16a425783e723fa0e0269ad471055234ea68dc5271c1e360c1198d909a17518442c4cf18c824b040724cd79972335c2a082a71b29335e65c82ab054e371a65cccb90a8a150c6fb4cb99a160aa46a98cb919ae0aac69a4cd79aa60aa46858cb919e250fc68d8039245636ec0f78d00997336ec65c8cd71abe358c0f78e3e9ac700e4a314d5f85563cea66bccd70cfe00e4a1f8dbb1abe10a491387df0fb61e8c42281c10c8207bc30d8e2e9abf00e4a1f8dbb1abe0cfc3ef87a3055607040f78e469abf107c2098efd0d363c3a6a2c0391abd335e66b82ab1c8e088c6f38e1299af0c7418c82e3007250fc0f682092456335a65cc039287e0c6c18e8d63055635ec2088d45054a004c00d8cb928de07b46af546f863a0c641714cb985be01ac65c4d459a8a149c70782231a81518e0e087a128c31f74913522ba4560702a27c31d06323a6635382e29aa70aa4685943f1b763a646a980351bee48ac0e081ef1c3948ae30d8415018e1e6c3d0879f0ff61dd442283e52446038c320864303221cb44424eef882a186c9154e0f86360c7ca314d5f9c120702685c2a91a16383c1b58d5e9c1f383c6854eb18c321902707c0391b7607c4419943f1c1e0dac7774e0f8f421f74209833e9c1351143d04d0b9a16379ca374dfd86360c7c2d894629bef0aac7584dcd80f212bc1c04dbb9b9a512c704944f1bfa37dc6fe8dbb0446383c704836b1c3937f66e6944b1b7637f41118e289bef0d946fb4e0f867a36ec6e6947728c2383aa3bcdcd289636ec11c822d1bd9383e6e6944b1b7633ec1178e0ea8c30e641ca94611c1d3826a3b8dcd1c7e36ec1118e08a5ff09a497f4e09a8963822a3ace1d0732390295ac26b04fe2f0a6ddd2b51b7607dc6e64dbba8ee36ec6e6944f1b360d946d2542780b64eca95acdcd284e32fc95a8dcc9c1f3734a258e0f1c3a39046f68399045a3402707cdcd289608e4111947519f60e64707547b8c4e4a12a3cc549087247e2a3bcdcd063a0c7c0ff8846a8eb088ca258df0a8e71a6c2cb5471818a031c6c6943f1b514ad618e831f03c6003c18e831f256a0792a25c31b063a0c7c10d944b043151be6f8822b1cd151b618d831d01a20a92a35c0fb27c651a690a810ea8cf0a2c13b8bbaa8cb21143205463810a0882a30c71d06361c9c18e831f28c2147c2de81eb00320862a30c31b063e08ec117821b1bd9517e3ef87a31065517618d831f0b76023c110545ba85e21d2a2cc85310e9515e24a8c84a8ab11f464b54538a860702a28c4e9015205c2400c8010f41513e18e831f289b15d403381eaa897147c00c81eaa8931174a23c05d06b151163ee833ea8871a0c2108640a883189c331543f86360c74a1cc0d50c660a92969c04b25a5379e18d831f287137560268dcf8ab247e26e6cdcf1baa379ca1e82251b9950f618d831f2695379e6ea823f1bcd4df6025937ca86350c40e0543b8a9647e2a1cc0850431487601a80e3243a07021fec45d07f950de22e94358ad20d62a19c55508720d129bec55526f950c6320942f908a1e7aa16c04b23f150ae2aa8344a85318743205427863a0c7c02d81e288b3120c22c542586261acc41c54238e7a067c14593228c6306dc0da825e8c5b18c431654218c96196c93b541f8e1e11aaa0ec1772401506e0be84c4a8331c7c30753b18342028c9d884fea82f04c436584c0a5131cc49445369833a0f4c9b454158e964b52a09c7450a094c069808328a82319e4166540f8e62132427e540d8e7e502a9b8c1a1079a4dc2a05c1a107a613fa8f5c26326661c448f55409861e083c9a7540789ae051222cc0fb0cca1162a02c28d0c6e0aeaa01c29b05ed5006217846ca48702140db9242a7ff13442678c7ea7fb0f4464e52fb832e047426592fb09f54fee07c866705894fe6241848f18d54fde9f98b0127eb11fc57853f38902125c64753f1892612442428aeaa7cb124c9f253ef8b861b8a9f6c10708d94cde0ce9336a7d7132455853e98d624c5a9f3c19d02254f96248847915e54f8e3328688a7c303e49ec53df808201c29eec24121a94f6e1f58464a49b004492653d98e6e067424a9336a7af1d4491c53d583fe16729e9c31b024a063a9e8c12505f129f653e83c907aa) (ReplayFast.packedGroup 6 0x31dc4df83df089e1e64028800c887f10fc7528cb580962d162a891f8887f10fc9158f050c3604fc29a8ee100f20cc4208833f0fae1fec41b8b4519ea39741568db9047238f25a2d22b1e0a0cc427784f1168a0dec61f443f835a06c46dc82ad1cb904fe27784f10ac2157c6f1835b1d8d01460288ec6826b04d409f843f09492d161ef875500a23b1c22794711e31014602884ef09e20d5240bc40b080a51c475047c58b621752252c091073910fe2aa942c827f48dc048817b030613b46b88d5d02a2359c257813f087e2d1209fcd71027e354221fc40528e235b209ac1351aa208f46a44437895e33d209ac437087e100c0298135057236646dc8dad1b4614dc019833f095e1f5c3fd8cf50562363a09ac437087e100c02980310a72090c7368e7f1cea39c4257833f0fae1fec67a82b11c99014e0298135094a3c7427584ef0cb212a23c8c68510c620ea252c4a51d063aa2252c13500a61c94389843308723cb47848f1d19ce51b4765844f094a0e541cc8ee50c1a3bdc25793ea894b04d402984331e1210e478e84a5087e35d4673946d1d96113c79684eb09de05ec0c18d2d02a204ec2498b508eb312549fc413580a604d47548555068a339a09ac4eb09de3a0ca2240539e7e1c9438d871309d613b40298ea9026a1d6478e8f2d0f2210b47848ef7072a0e647728f390dd2183425786d327fa32623c8d4770eb304d40298ea91e7e1c6c38984eb09de1d641cc87c48eb31204252413580a63aa42528ce70eb23c742408f3f00a63aa409a8d2d19ce1d6478e871328aa1e44772871b09d613bc1c987c59e5a3bdc79c86e909ea1b4c64847919e5a01e4a368ecb065e010419a84ef09da12bc784925d290239846ba81b1018a00bc09d80e50ee21d5402880551bca07f40354759a8da3b2c69684eb09de05ec0c184ed09e2128c216843b1e5a3c246ba815102761d6477284af16760d245a7475988aa0e4c70682351e710ebe3ff8758826b3cfc27584ef080604d46ba8421288904d62018f3f09d613bca408f0908125112029cf3f00a6100c947405380a600dc01c8d75056636fa052d2710d19014e79f80530c3602942a0833f0fb621143218f2d095e1b4c7728f3908aa0e5c70683af1a59014e0528f3f0a820cfc3ed88450fae1ecc3ef84a5196a13bc27084ed1e120cec92e8e610c3a014c6ba922b28ae3c743208f2d1e7e18742528483092a13ac277864309a203cc5a840538c3a1ddc2a0832d104e03143218641032204746f782950526134425a830701f2205c40d87bb0f8a1e4c9fd8053269d029679f8541067e1f6c42287df0eee1f5c3d9832d094a32d427784ed29163c2419d925d1cc206c430e8f2d28aa515c6ba8827018a19040c881350526029426b8642814b13ac27784e109da13c46428c5501fa1164052880d0f21515e218922aa8ab129438984eb09de1c842768f1d0d52515ca2a8c88a8af13ac27784ed0906515aa47c61d0c85523607d819d08fa1cc496584faa9173cfc2a0833f0fae1fec30d83e7018e35d467a82a91cc152263ed884528df13ac27786410cfe12a2000c5a50ffa1ffc3f387db0702000442e51af80ba46ba947c429082251bc6ba43fb87f64a3c00994878a3247e2a42c433246d520e34f9292a8db13bc2788eee8eb71d6c3ed4e83a8da3a0aa40c435245551fe21683449d070d7c7654b4d89d613b45a68c79099631fa22ac4ed09e2114e04785bb07210ebe1188e82875b115422983af075a49caa3ec019013951de78e947189d613bc251546fa4563c22a36c4ef09e20d5402e8ce6814f13ac278946c814b02940538754a8db2b6c23d8ade894b51b479684eb09da1294581817b03060adc0a9533fa67e1b72a36d46d1aea3cfc79684eb09da129458180f324563a0c78486d7081a2bb2a36cf2d09d613b42528b0302f6060c06c8152a8cb13bc2768f3aa58313bc27684f106a60d5428f801907211296796871b0e2605ec0c186ed056e054c2524dc7a582190a581cdc716062bdc26b8afc9607132c2688b02894b13ac27784ed0cbe1954326928f094a3c2478e840515ca2b9c2658aa8a6b702a49ad54639e761122a22c4a31e3950662e8860ea7db13bc27684c909a631a2638c4ef09da31c42638c8aa7d713ac27784ed09e2321464383cb18954dd639287130c294bc697887ce95e313ac2778cdf08fe124424b8af0a68319fc27584ef092a4fca995c0d30801341627784ed0186031c0628d1f1a0a18cc200522b89de13b491552378c4e4a3a915c0d307f53cee19d925c9e1f0af41494cf99a260d6c67c4eef80ba0d5271fc7310dc538be3a292d49c2703ec39c932b0651383e3be81129c132d34701c4c9168937f6365813105f137de39986b1268137be30f86b30529220627184d30c76220493886889b8f2ab49f58aae9b6b10cc1a24da98e8648da6d2c2e5043d075602a81d49b431a9c2ce4d9b8a220f9a6cac5f30b3536363a494190d51360e35f84bc9af71b5c5a64d638956358c3a4872a9ac712ac33784a28f4f0b1c0f447578f4e1d5a289d4650a2511361f28641089a19fc2534d538cba1baa6a0c67b27d934ee3d087dd0072151419f4d2f864a342e60986888ebb06bc0e681cf0eb9341e0ca937499eb032c31083e699af01ec66b8d0719ea379c6f74cf599ea08bc7424cfba8a220f267acdfd1bde))) (q (q (ReplayFast.packedGroup 6 0x10de1b080c2881313bc27884368187030c662413f801e47e2061d46d018604fc15a8d9e827f51b473782371c49035e11d8dd0818704fc29189bf01ae51b406140d789de13b430d861d1bbe497425840c38f4e367c0d68dd900b626fc29a813f0a4a148c290851f01ae15e42af8409001a04d467c803d0f3235446ef8eb9066620dc2d48df9010a00ac06180d10fca12c2204c7a71b3e26fc01a8dd90a6a38940fa81c10f3e2114a218d490a1e1024748867f085219022afcdd90a6a1e6c429855f006a07042878e91085235c62c38640857b00fc038413f857a04fc2584ce7882a19023f2c4551d720cc404281b18f6606c441b82950b46369215ed1af1bb2399c15e87a71b3d0af62af8dd903fa016c27784ed0a7200d471281f503821e6c3d982bd0c3218846ef8401002601c22afcdd90af2509c09a44b189de13c46e940d78abe15842ae80d7096239fc6ec8cc50a1f010469645098872520a06bc55f0ac2143c06b84030852104c4df92371bbd035e2af856101ae352428489bf0d3e1f9215ec2bd058e394c06282928fcb157c2b080d708123522284c50f006e157c2b0855d09de13c428487e506a633143d3c1f91bb1143e2af856101ae35242bc8b25026a1f94a2b8d710072377c4df84110a131424287857b0afa50c2259d42f0381035e2af85610aba035c7418cc5027f51b46ec81fd00b61e9a06bc5610abe1c8423785790e26035c35489bf0d06003409a8cf906da12c41ca813f0966339a741c55f0ac2035c4df86831d1a1424287864110a61ecc2ae8cc528da37647298e67018a3c3a06bc55f0ac2035c6ef923708663a0a071c03501c5035e74183db0abe15842ae818903060ad415b82ab0fca035c19a8725031a3314a3680411bb239bc0da81fd00b64c6c121802b19f202149014ea9856e110a74ec8410b893a362af85611d3a3a344df4e9d883204fa746c4030abe158491b8ddf080a04fa741c36d0961374e729835b1ba5377e27784f11bbe0d6c75f4cc589de13c4667835b198939fe27784f106a533e627784f119f1399e0fe92909cc307c466247e589de13c43f24e5d810a08726b8c69f1ae1376e62084d318b535c621e92929aa313b427880870721345e1b383611d4133fe67f84551a2d352e0d091f69a873d0c79a86d91d1933ce77484af1e192c9600682b319e6376c15a82a71afe350c6b8871b0306352c17d8d510e361c4c275817b030613b436b82e702a61bb45924ddb808a05ec0c1815300e90dee65183c518c90036029800d08aa0dec1c98ddb197a37d2728ccbd1d2d376e1c98053197a08c4736437b86f6376c0068455046a350a6edc37b1bb6003422a82b31c9b08d46c34e118da618f21bdc05306f60032706c61b0c810dee1bd8d789bdf0f74621437ba5823b3c1b383611e460dec7574ddb801a11546ed8de3848e08b47084ddb80a632f40068393047238826dfcea106de3a5a66dc5b1043d32f61b0836b16973aeca368cd48fcb15842af84379b020d6c6cf400d801a04d21fdc3fb18ed04d609a805287f731f42658b4a826b35841b28d5928da32f2053c4ef09da10b41fd400d826a003405384370fca0deca4080530e261c843548dbf0967520425984af06ce336ca368ebe9b7f13ac27684f11e0212bc64b8c5919a70f1477947e5801a04d405384372902014c3f28cd30d06014c578946d1d8635d61b28ef299a713ac27784ed1e523c4c257849108fe32123f2c67f09d613bc21d84a0886f014c21b837b1db910de1b38cd328da3ae21bdc43b28e1029e006813500a6029ca2b837b065a14dc01984370fca3b64776840b0c360cfc3eb8ce7106e06b40d88da3055a3952673c4ef09e215842af8ddb06b63ae23f2c0530a6e339c019840b1b9a1f9419f4ce780a6515c66d946d06c23afa21bc00d026a029c1bd803300a614dca2b84371e26108c19f87db108a515c789851128dd10de09a84371dda0034053837b00a6144401985370816339a21bc00d026a029c1bd803300a614dc205833f0fae1fec21b8d750552399a6bac511026a0034053837b081600cc029853719cf522419f45138ef2202422d437b86f63a52258c4ef09e215842af8dd706b63a421bdceb528ae3a74206807909623a4466594271bae06bc02a82a91ca20dec01882b31b3112c627784f106aa0174665437b866210dc06583ae814f003409a80530e261c84354837b1d2a3ad475086830962375c0538ea1096713ac27784ed1912325c23e8afa814f15840d78683083214d419884af1d3a1e6405386190a2512c675084ef09e20d6c1b38e9087bf12cc258927286f71c8409a87130d52003402985370066339c19f87df0f460dec1ef86831aea0acc6d981f1106535d66f0942719bd352627784f11bc20d6c761437b86f6014a696c1fd2535339e21184171e5126fe27784f11bd60d6c76943df87be0dee1b68f28814f13ac27784f106f6317c628847d014d1e6627784ed26550f7e019853709d613b4211833f0fb621141ef844118ee31f4264864487bf108c29b84ef09da034c7588400801b04d400683df094910fe02e9282881313ac27784a887bf014c21d8f1906ce0146671946d1d8d0036006802d006600c47528dcf1b71003679a922b1e0a186c029813f0a6a3b8403c83310e2613bc39084ed087e3cc42d294710d523c64204868318de) (ReplayFast.packedGroup 6 0x1a343f18866a10f065c0525079a59613fa836d2b320c349243ea45618e7e4d643ea432d8042027214ac32d052a1582052c491014a13fa14ac2950a92155c11f90b8852b08fc14a50418cce1a32375c2a9029d0a5614a87190e221bac85c90bd2346354c114908b010a1c4482092c3277a3d9a820d04120c22e9c13c8c3aa0c31b4c85b504980ba4a02822c27f04f62dfa820c2830b8609f451d4d5384123d9a14ac54d0ab2145c1598241047e08a481c9197230241b48878dd3054e0b948bd861d018a0a525c1c12505ed158619685610a92155c86b4561865a15840e290d716eb08247b949258cce17f434688631091158638c87110dd60cb45ba8561124a354c88282791705354e11290972346021496193bd1ee52e0e4398b7e924b1c4413e92a9231d1586112823d0a2e15342b09041223609f44928dd28f6b20bc42585fc852b0a54a3087b496eb46542a690ba9243199c3dc91788ac31c442b08921124b0a9c88e49218e3243c48c745618ac22e9c1828b768ac30a048c792c317060c145ba432d8a32145c38c8711065a17ec2b08921038a468c11f82292116021410e85ef06d642ac2aa8341072a1bac85e90b7215e1b4c6418c650832109c20683a7216a411485983fd215924862fd85790a2e145438c8711038a42ec11291a3212e021410e85ef04b2082c1b590c10aaa0e5437590d921aa432436b8c65074e431c2e0c05d06ad15861968d530ac208fc28b85c123460e548be45c186d642aa2b0c23f0e321c442ab86eb0566156428b8241045241e42b081f3201a0a9c8244561845209042ac85fb124a24845d385c10ac20dac81545618566155c2ac85170a660a9c824856106d64614883906122ee374c30e80c505ca1eda824d04921d243b486e90e7244e374c30e80c50fae0b943d98294a0f3156483c904f86d6441a6a9c5fb0e321c4482790bb044a425c83c908703e64aa4588830f1aa62e9a827c5fb0a2e1c6438885590aae0acc375931b044a0a9c827911d1ba64fce93e839ea23b1c6438882f702e60494195910504f230ec1878b32a20b2e9c1858b7ea09f413c88e9113220a489c30e80c50fae1f7c3d98777052a0c0c41353218c3a031414a531b8ab20dac8c151c58bde3c628d1d1a3047e08f480551a39ffa090485d50798a2e145483c518f850628ec1878a12a2fb1c6438886ef216e42ec2fb8229211602146e9821d04b242040f992a9174e2c44268932117392c365c1830f161943c609290eb854e0bda149c0c505250cb619690eb047e43c28bcc85f0d1143c686782031fc543ae85882031f710cb619690eb047e08f481e50eba06209048c6507984b2079c00c821ca0cf022c10e432da7de4c6c9f982e522160cb411f90eb03e6419a196c0850a6643c486785610ab2155c8d191c505660a9c196907922fa0314913861d03621f5a833c53321d642c48c681af0ac2155c2fb918f05660a9c4928ba720ce45e42e080c50c3a1eda9f9c5171ba6442a9f7c7190e22354a98dc5790a2e14549f781e70be24c6c02f8067077a0e5477253ef84b2442e885823f044a4452885d18d0452442a954d2a925862dfc9f6c283145539fe1ea8e7ea7d7120ca35424b84d2092a8f8c71923e118061e38600a663066499840c185120302991c19f2645384629d8e109c2711fc70948818e5a22029f4c4c927d14da62499368a7630f349d8472f8e5e4fba936c3cf24d94e9e0cb9406a6731cc49d3526b833249aa992c19f26494cae1e993389e6b09ac99548d98aca3cd223bc19711b111d623a84769bbb06846ee53e3806a0702284c40f0a1136a618d8da8806700cc19f4c71a7da31c29e0c31728a14dee26593fe8b430a2c2d052fd861e4bf2977c3c725dd4b9626792e49b6b15546da43fd88620ff29a9c19526a54d460d3937aa43f065c9a84de5807e487a3d3c7a71bc94eb611b8223221d4d3e11b822322154cae1338894a52719ec9d6528f8aca159c3954881890e2202938c667058549860428081240549761f591f6a43f081c92d51f7824e13028efc1a70a0546be8d783d3079231528d7ca93078a29da862c04100d93fa6291851b0b2d3f4e7f483651fa53cfe3618f3e9faf3f541ae8fc69ea305f40ba81509e7f049c79cc3f509813cb67968f3907920f5462e4f399e5a29e41e38a9a8b6716cc1c84f358b56151c2984f2d87a60f441e28a7a9e3b08240394f198ada0d5a787c061031d3c261e48c1c9def3f7c7a880b71f393b9677b8ee51f860d947e54f05840601ca77bcee51f813ba61b0836b21893b967728fe106c23f42772c36b06ba3f5a770c2a902a53b2e6dd81ef198d236626584fa91af235c46c85309d6306540cf819b13f93a3633f93f327e9366e23d8d9a9d0720843fe49cd939a11f44f64c8f89c6139c6474477a3be2c048ef8477191d39fe05187d10eda02fa733c5e70a6138261c28ddfa72e14140b9817709861c649004ddd84ee02841eb93c124c1374e042821e9ba31c4438c86e89b9b1c9438986129b4b065c0a14d9b8e6e4f8a6bac8350fa649126a8ceed08aa3852149c61d052510de0618367086d346e2028c68886f10dc6ba80c28a13031c68d44b1806a487c0e04437886e14242584d499c122d1a67cc73725f526fe6228c7b079a2a123f2c4af1b3637323d3c0c306ca37722afc20300e112c606183651d2d)) (q (ReplayFast.packedGroup 6 0x494e24a873709fd42fe2e7861096c74aac27c4a2b8126179485f8a2596c6289413c8267147d28965b18a2504d228aa5b1c27b04fe09ac5b150bf8126179416e90bf24a6099c5008a4d0b0e024c2f282dd149a178c52085cf27de293c95b83c526354ade9af8a15256e4c6e9348a48a56f1cb41878191243e135c9ec80a51056058c37f8787262e09049d35253a17e27fc04985e3145a0b7451c9269146a0f149f082cf144d42fe049935f0bc61794135827b15662d9458581990792028c04a80bb0ed620bc2f2935f1616173c9f790bf243e49a45b451c5820e0b320d4c1a9282542fe5b7826b14753d3e0c8872d09ae12549c18e3e959f2b3c5d04ee9941a09ec16d8aba9c1f09f414189fe986b0f44248834a97df03e47074be984f64f8452b4acf84f62a6a4c7c27d2635262e92984fa82bb1cdc5d24093812649a40ae4925974a09ec550434b8b0224920aec34b149617bc039809302ba15442a985470a2a3cb47728f6d27ea47141ab825b001e00648f5807504723d3a3dec05d07791d5e1e894548bfb03e439a93e127ce17ec3c088692081144e1e885fc86970b6c049c093208909b60b984c08127024c13682d9959e09fc506409385be09b4049849723b9024e049827f04da05742a791dd05b24cb407c82d114ad0b6618594771545032611b823d2009024e136815d0a8e153c388871f012611bc24b86a91871024e136815d0a8e153c388871f17d2432453685ef183e024c8ee82d90d5212745f38bef0a2630aa049d0c90bde307c53690d9049a07b42eb82d100fb29b405184e90332263c4c58be70f7a0c5407c926b0ef21dfc3dc87ef0ec21dac93883b10766032403e80bb06960754049875697d309b4a2b815d0aa2154c2a38515186606748648a6d0bde43642e08c1f014630d411c80bb0ed620bc5f4940a986b3ba48664be98e62174c61d4513a4d60d2433485128fe303eca35923102251ed626b830d20d909b613690448bfb06743da426d850243242f7826d02ba151c2a787110e3e17f416c86a9093a11bc1418a63140a294c3f88a668bfb43240ae85fd10930a0c50245fd8bde16fc2eb8283267a298c39a8581092e0f1c2fe884910c650c2407c10107fd1fc607c83490cd2116c40788110fe21e0c977815f02252f96388850484db09b41408be507a22f041e385ef18392f960ae828117d20b7c56685bf0bae30d42c0849705a22f925f4c15d05be1cec14085bf0bae2fa45688581092217f442488630d1a199c1688ac497d31cec14085bf256e124c5f493369dd33ba485f549381f24cdaa2bd457208951ae24b80fb28d5524614b9286a9173f840fa8f6ca91305f4166548381f249c2a3ec28d24e104ae26184bd02564a12a3bc7190e221bb2a37ca5704fe2f9a97ac73f25ea1f523deca6d17ce2b3c07c93fb03321ef2a35c34928c3199422d5247a48e190aa2ac58128a90b161628778a8af05742a385512192154c10581d90bde3c647724ac3958609b41408abe95872b3c1348ac2a8ab12443da545180720cfaa22c66705a22fd2a21d20502112f9661a892517c92fa607c82d10b022fa295bc19d0bae0f4424987b58e761ed427f5215a56e043a8f9d1f30f95156e25583eb09510a5608992150d11057614a815d0ab51ef624b87bca7ff3d4c05b8fe2a7a700e40e04593803601b20aec15d05b6164a874c3d30e6e4ffa2c9c15d052a08dc11d90c92886164c2f7872503fa46349e98f2c8b27088c11d8237037643242f78fe321b229b45069445041615e42c991dd092e43a2a22c2591f19510e86485ef052a08ec11b82810506298c1e3918ca8631a34333940785a2294a9ffc1a1092213fc9fed1f5017507562b181d4a7a700ec036922900ae01649de9333034e4f4a907c497241d0b163dc82c4a3770d242c091baa0c304749c893b482931a9c2cf4147828e056c0a44261a0c2487a0aec29504c2156a08ac49925a9044608a815d02214fe60b181428ab708dc11d82392075098614a8a4b208a145438c8711059e0984007801103d2156c155832b02e605dc17b93328ab741141678a4b04c2011c16e81bb0b3e156a130c7270e220cac961817700ea027412e801904c14fd628a91c50a2e14542f88357015e09728e2d17d00ce47129f6c2810506299299ec281050629ba996c73925514c6e51c828317494ad6141827d145d43268648281050609b451f50f188fe122c571500ba1e2402a954c19b2659485e16f84aaa3bb2a8413f8c38a32f01642364a4b94960a0c136827d14494116822887305024fb28c7d0cf0482400a8c2c3ef005546067b78f6d06d23da25e1c45d08912dae5b5828104da09f45b14b6b97862dfc1348b6aa2fb019c0f34f619ec207cc7b842c980c60b228bdcf2d1ed945e68698229212143a639c82d114ae43a450651778cce485c935500ba12e089c805511d971e09ec54250f1848208a47fc50eda19e08a484750e98cce066c873c32518261a3286cc27f0792307a5f7c0fb01f22fba243d0d915fe121c57450d9892a123c63d50d19fde47747e34a4ba1a228dc1338a4aa1a309ac13d8b6aa1934ad4536826914952f0e13c8267178541168228873146d3a367468c7ca17b199c07c9272a10b43440f99084a16f1cdc0ce849509fd42ce007947c85930b240f4456183461582857d33d09fd249639a892490cf) (ReplayFast.packedGroup 6 0x42fa161ca4904f62da2150ca1504f62c2a0ebc73703ad09f603e94a283af12540ce84d5255a03745ff931b047a20ac0b187870281045616d8a4a80fb179413e807d05b201f413e8281109101f6161827d0bca22dc95a807d284251da03ec5e5022a09f48ee82c3124a0d2c03e8093256a22dc93b85e50e321c4413f8a8523ba125c1508a9503ae121e253850085431ce413f82a126de2882150c30901ba133c35741d79e7205cca09407d8bca125c38f904501264ad445b927710e617b42f7824d0bae307c53690d9293e01f461581d7020e515c1668357054200640579332869730cc13f8a9a85870b0c04985e5022a09f42f685ef0e3e477482288b7256a49dc1a5827f033629ec55191e50f9a2034431849728d62a3c9f78a852936199c168946e86971c7c2f2827d022a477404992b5116e49dc16185ed0bde307c536834b27de527c615434b85861c4498a85e5022a09f46128c3b208a477459982d114062f9a161c11504fa24942f280931942328c619872d061609e40cd8ba1064a1f34431834b0f7620342f289e913d649dc2f78c5d194251ac64682d117ea199c07c945505850d2e63d8487288a526a08ac283050209f449285e50bda17bc049871f267a22dc95a8a6314d61cd493b811527de125c2c0908514cd045613e828105064cf44928a6b022a0d2c9b78a1886970a041418a65091e024c2f292b5116e49dc39a90450e3e064406e834b1ba218dc31494c327d6294c53381d723890d2e140828314ca123c2f290450bde298c2eb85bf078e0d2ca03442ba8d21a3208ac42b01261794a548283050209f449285ed0bde1c4499e8a6314d629c42e186d1022a529c533835323751b4613e8281050610ac53880930bca4ad445b9277124a29aca5486d08e5f0c145c18a5a8da30a041418a650b864cf438894a725aa160425391cd1e7e1334534442b81261794a548283050209f42f7933d208a22dc95a8a6314e2286439a927709d2170c187842b27da193c1688a5301f246648c98667062a1c642eb871f09a21b44534883b07e21eeca3e863488570644187848f01ba18ec26c872f10ee21e4403878d0856050c1ed811b023a296ca0b8a6884fb49a413e8925141d280e3968a02941f179416d8ace9407064424780dd0c76530a13ec92524d20a0c13e89fd85b628d2492c5e5124a27f45018b0505022b42501c9fd124a179416c89fd124a024c13e8281156a233c466927705a22b142eb8c350b7e170ca668ad293fb24942f289fd160a0a0c50749fd8bca249477487370bde17942798f2d124a175c1418e0f05aa16045018667186a02942e1819713f924962f28be9231624948ee518b97d24cf4492cbe905b617944924be9892a067404985e5294e13cc2f78f2d24a620b43be8be9208a4ee48c582d128de49ac95b8a6ca31713cc2eb8281050616043ab91c10b7e170c25594ad14e12fa616d85e5033a17bc2798f2d24a6462c416877d092a0b3c5f48a3724d62dc28c5c5ef0bca13cc796819d0126529c2eb85810eae08fc8c554cd8c9a3742a65c229211547868f09278a55b4c6c0b192ac97070a745c152ad81ba4ab295bc4950bca4adc551864d28ed27f6508926513f94ee62f28093277249dc16d88b6a7730b6c95ad2b5116a09fc4c652b585020a0c45248b7a56a264413f88b6a56b0a0414188a6931f06dc0da81b9277124964c78924a23b4ad488e54c98aca166aa63c339073553160d083cd09fd4fee0ca830d10ca304ca4d52a981f6125c39c830d25511abe0c886af0649201606e819b061a136443286af8f9a1f443be878d1009046633380f9062e1cb40c887b90ec220e49fd927102321abaa61c0f90cce4aaaa60c17508d152fe32f94b8a97b17441cd506785ea419c17b42f9824a0be2a5dc12d043952e638c871129612fbe26b8bef105a13eaa2ac28d28a952de1f68468a96b1c4417c94b382e60caa17cc5df0e320bdc17c81b9053a087401292a2a963174437454af86ae3502a56c7190e22192c37454ab87e20e1425e54a98b5617529fcc125052e0bda405c5b51cb920169fc810e88b3123c22c842b100a202aa53c5650b2d52962c0868a9ccf17ac73354a38be6528652582db2191527e24181990fe14fbe24c93eea93b0a7417b549b8e5a18ec344549989aa037496584f8a8af041ca2b8d40a92f0fc48fb5495824a4a1a842d08528d5515e31982cca8ab1c6438f83ed0c9e18d29fac58120814fbe1f693d988d211940828356a7070cec19b8464a63712240ce80dd25962ffa842c6651012217c346468f8d1e4212879c10308d51a3e0fa81ef21e51a2e34786f70d15445698d8bc6a1db44548765339a67209ec1338a4ca6732db41358a38a10f199c39b908696c70f14242819709aa2d8a407c46b101e119299bc08904394cb6262917982fa11b288ac23b22293e067c09178a63f1ac408e86df263e050a98dcbc50c762eea8f9c72d0616066c8f991e4a22b445411190cea56f0c2c2b0520f86f20e6a8f2c30b10c93e06111823b222d1ede0fa81ef1f011abe35781d30f6d43be06384b0a17b10b423641f383e642f2866c1cb241d42f686681ef21dd420e08d90bc83e707d40f99082a17f046c07c8886a01747948054881833a220431d86ff267128ae50082691409024e51580930b2242fa955d4690d111b8e0a3931f0dc5)))) (q (q (q (ReplayFast.packedGroup 6 0x457c87d822f213d2ace5d58ab322860d748a74baba27645241b0915c96df11742514b69a3aa440c11590a896cb43d411a913494bb08c48eb91028d0329743404b61a1ea44d4117909896bf1cf4978930496530c0c5fd47bf895642f425446818f7e1a02593d03b222208b485d468b8e721a2c1944b1d86120bf45944b0b8b021812580c1a30336237a579c11d09963692571c3371dc909569f8825515ce122c5804ad186d644fa567c73d06512b3623586b4958b1cf43014abf86120c8a55ad23b20ad2ace1b2836b22712a6e39d92e094f7068c39f84ff24921ea2535c30905fa2c9a2ffc73d0bfd099e1338ae694cf4a9ca5d928694bb1efc0cd8195155d296e52d8301061a2c9a52dcc1505fe2d7252bc4ab07de12a2529c6b1023a134425a4a2b88de28aa528ca91069229fa527c93f14e1293624b90d08d17304c3454a49892e49aa522c49702212906036820a947f0b4444e4a3d87922cf251dc0f302ad285e26c9306927f285c50c830714b5249649f892494571abc35a4a1786020c3450b4a27a8ce289c6124a298336064450c4a2784e62f4a50aca65150a09d45214a13834613fa4fec8570db524fe4fe828b127d283e01d8d2c94074ff427e4a0181aa0ffa4fec9fd17cd27fe01d806c924b294c4928a5693fb09dc5d540a583421cdc1e980a493db0f14843498b82e6141249fc2731761249613a8a3c916f0d3c03446398c1218e244dc89b124a0a2c45b489b91362a6a492cc3304e62f7a44bc897124a30e41398be2924b41ec9454897912e2a8245bc2771781228e1e28a7e913f3c24535489b949209d45354897a0f629ba12ac49704a9224e0698440910f1c6438f932c91030ce419a839e8dd7049437582f686eb42bc1ba487793da124c473487393ee264c13a893e864b1ce4192484996622fec1838c369023197c37645f7902217ec2fb8fe290233f842fc8ff2900f1ce487347f187de11a23f0cfdf1fde0d947ea47bf8346065c0ce8aa68f631ec42408497091a31ba3d8d0f115d611cc579478d9fae3f7a397d2930d691b8e2a494a68da3152ca5346b78ada0d4a35ad3e527ed1abe9c190f28d032b340c88b3088eb11d49f88e8c8c73151ca5341eb8e4e1c64392871103d5187e8d691cf06c246e22f6c0830102063a2f0c0470139116651a83c514590dde030835685f316d410e42d9974611e45cc41eba51a07aa150c23b222109f61e2897a84cf11ec57142558926123463e41d7804203da0e9d34f21620894847411982fe0bea03ec07d0232074c0eb826b04ce0b6c4ff41d780fa0464500827b15660b6c0e9ca2b04d609fc55f411980fa046412a81d303ad095604987190e22432412a85e30bc209f418b826b04d2298c53888a7114a02a439692a3054229ac9a38a19061e064416c8a6501ba136431d931f14d214140b984c107ea0f6c22c8a6685b3064453184e90e221c7c9f7850514ce05cca3580fb249620443c9811d14d10a86049826b04d2229486488a7254629c418b8719033a12541508a190e5e0b6453284d30c764a2435982f914b50b6638c8093114a432445392a30e5e1cb42f18a6309d228942eb949714d21ac4264928909f620b4414886310721a04a1842a1892a0674396826904d60c3c26b84fb105220ac3df878710ae50241508a5b14d20b6453280dd0c76051c1208e3e84fb432412a80930e3209f444d8a3f1132293c951819b061647943e6880d06ee29249a38a150bda290c24788048bdb43242f18a410bc21c7c9f7946b14890dde24a87b5110241b450a8a430992525c523427da19217842f18255012609fc5e3892d125e1cb4951827d17824d1c58c830f012a0ddc2df85ed178e44545dd80dd09b21b8a2f6cbb903321c4438f93ef0a022ef423787f086ef178c5dc80a30332175c30885790792125c05d87690eca1f843f7837707620cf4907427d84aa175c86485e304fe2ee45e3872d092a5314414882b0f0e4ec41bc809309d2289438c827d16320be45d994250cce0b445d5427d861e02549d392fb022e130c5df411980fa024c08c90c90bda187c13f892d125e09f230fc5ed00fa046486480931132226c13e45ed80fa0464049826904d6229486488a704fb4a8c32694b884ab0954526827f17890956135826914dd046603e811903af0b6c99c4119835204620e9d269023309f4135826713fa095408c827d00fa499413582670bda0b3c24a8737033a138c2f186cf04d6099c04985d703ae52d416d8a2d1126225c5138a29041e046c07c81d284ab01f408a41d38cce0c5c05493c10f6221a441e825520821a2435a86b703a614d4923411984fa0464135826713f9046613e826b04ce046438892c30bdb0b6c509411984fa01f408a8093296a178c13582670bae0b3c08c82db1475046624a8737033a138c18b84d709f620b441487bb10c61efca04889f1146294452e8667290602a441c86890c3e18e408c42d98262492a161c4cb023a221a150c4d70e6e33e412093b484fb01f413e926505b60a841618a4b03ae52fc521827b16cd09f613e807d0e220b642f6935f05b60a822f6d2c316390b6616780930bae064408a85e3296a0b645248be117962ebc5db872d0d6613a4051831521050b6616d82d88697135c4c593a685b3125439b819105b2293c5f78a3c85b309ec5b78b6516be2d8426b80a3062a) (ReplayFast.packedGroup 6 0x3f541038e4904723722067c43f1d66318c79e854b019e3bac02591f909ca357c40e84e308063ccc26d86d91d15318e6318d1a9abf13a427291ff06fa0dfc2d280791e820e6469b4d1b887e3acc025836f23f210ec7934c63887e3acc2ac85511b923d04156c23b1c91033e15692f1087e3acc0258d1b070a033c6318f2723f2152c1b78f3c98c713a42718f41087e3acc9698f3d0bea3174255874906ca18346768f8b1da1033e7a08f33087e3acc025916525a63cf42fa916508de036438384e902c205b437d80cf268e4c5456e874b2556318a067cd5f01ee033c260920d0e1a1c643068b3f188a136463251658a02477c281870d1abe09b268dc2ad1e6610fc759804b09ca139c97f91651e4e14048ef85030e1e357c0ba8f1108d2346a8b2d2ff087e3acc1ca82ad25e23d0402584e909ca4b4c79e85f5247e315c9a381d722c948fe9788f41087e3acc9698f3d0bea4bfc27284e7260248fc6435301887e3acc9698f3d009633b4980834f00d94c061b28ed0a5ff0ab49788f411e6610fc75984e509c631cc97f92d31e7a17d43088c94a5ff012c79384051e22521c94c4e658782312a67ac74f0a010ab621f8eb3086a3c4420192f11e8213a427183951a6e0ab43faccf50fea0f6267ac5f91c911fd605b8e48855b13943fa87fb19ea399415692f5848e372291fc74f247d4bc621f83931d6510fe676836b1e7a0d747688209087d0e062d28380a5db068c97a4671863a19c43955177892e45da2bac0670ae94ba6a0e8502a5c7163c2c485309ec31d3c2f1850502ee0f022bac57506ad1a3e3478f60a5c319dc23552b78bca4844055c0ab04bd4ad628f85170b394ab61a48c5aa5170d245a1462b8c5e18ac39552538ce61cac317846c815702ac10f5247a50215a41bb8067242148ee2b581e8a4731894311872aa41f07fc952414583260c3c04a8144a3cf1b0ca5551e381d603c495d51dd81d203bc95d51d78e9248e28eac19f04fe0bf48f44af3861a2bca336c5470b2d19ae336866b0a61473e19481690f9a1df48cc51cd833e4e0493551bb833e4c0405f51b985162b3a241c0fb090651828ccc1990225465e9748ace8e0b1cec8c946858e6a0f5c8c9882d105e218c42586850c0b1c14302519383420f5c27f518f8cde11aa8c5c04728753e4e077809b02ad289e7c98f9c942b289c50a4f939f420db47c9517d8b5e0e422b8c5710e55459e9478596a2cb453c1c885170b5e47e41d2514f87422d141ce514b8c6200ac95d805b04c5445e5c08a3905162e9288ac1b504c9440e00a801d00dd43ce0cf873d1cfe47a2585c735161534d62a78d350ba943c619c83350a52146c2ea839aa1cf14842cb50d9a1ce09fc86c50e794ca0a0454250d9a7da3092709ce13228245bc2149058a1a7145428f85d4a19b01bc02b805d078141861e79422952b0d4c52ac35900c24802523c193061e02548304a338b5a1752128c6bf14662a5c12882dd14d128ce3e486bf04a229a45238a9514161cd416d82cf146629542c190cc94bf1ce40d1924509224d623e4c7190e1a184a3d7c58f0b124942128c6bf148e1b0452f87190e1a1aac0af86131529057e13482fd041e1cf42ed87af04a2057c0b293c88f5f1ebc92a87c10f920bb40ad9302a1a3162c2c89250a18710dc02950bf8e96482a073c7490c290386073800301c142f62b4859aa15f07fc0a44fe38aca51ca52dc3371fc5212652d8848a017068c97f4da5a01636925d8c5bf176128a60cc8a28a10f19cca5b50838d7e130a5c1c6c5170541ee35f9310a0af15d48be503f8d8e4f3a1efc4e507bd0eb627483aca07b4e849ce501780ba465a7f1c56d0a61273639b84fa91cf004c94a4759803e01c223dc47b139a239a23dc47b11be120c4e3447b892a11ec46b42678eb2099a593cb29164d3f5e1ae914a9b4b478c6d291e7045a40a27eac05d00e134b62b2854b0b352ca65948249046609147fc4b2996523ff411790109653091c69641f383e62ca27d5c05d27bd3e2e02e8f188be315942f84f87a14643fc115912e9ec3428c8b381f121c9122624488e29e7300fc71f4f0982264ba41914ee98ada0ed42e04e8d8e321c7c2368c1582fa130204bc13b01ca001c04b4ab5982a2ad48b24e3f8aa6071a709ce1320be108c8294e13884e10948a34b29a13e45740f890e29403280459441e58ade07922ffc5ff159d2ffe39d92e30c051ede3db8bfe97c32f845bf4e0f8486405a6d2d1e3045e479a696c2350492422a500ca01212208d48024b29a22e40fc11690d294d729ac59445ffa5da17fa562cac5260533e60cd8e129943197c32a84aa958b4bb45624c7d84563d22637c2311ec51ede3db8f60986b0b8c16382ba986715bc0f34c2b8c3618747d54bff9f422ffc7b24c15a2ca1054214913c97ff07c47bb4bfb8c36190a5facf931f320d747ca4bef9f463d941178f8297d31e345f3cf9906d23e4a5f1c5470b352f865bb82ff16212f7e7cc8fa106d63e4a5e2c2cd05c52f067d08f9506c23e4a5cac65d0c9a4a8a16cc2d908fe12445ca4ab9957212442498abc95732ae424b8ba2977f3e1c7c5836b1f112ef67de8fb506d63ee2568cad122cd2806117931c8c6718cc5004bb7806a3d625d9c53f03812ec629e90c296532ca45984bafa31e08ec81e8239231d2da684f8247203d2d865b48b609757)) (q (ReplayFast.packedGroup 6 0x1a9c3fb481f89c6139440ecc9510070f545494801868a4b4c65d47f79e56108c21387f59d4e50b46b947af8e92174437487af0c191fb67958ce10b2a01ca1fcc46f0012033c27484e509c205840b684e709c6312c64287ed190e4d1c7b085e30e9e2d3c1a3850502f22bbc3fa8c89093e31a406e810d0efe1f8c1b9841108463c0c31583f88feb11bc3af47ed89ca139c1ea8a8a8fd3529c2cb856907811d7e383816102da1bec90c45a98e3e0ed4236455f8bc6529a2acc4e909ca138c62a849918810f86947853083af00440eb43d98ace19cc298437d86ba3b348248ce88667316431d8c5a80130df41998009019e14d41ec83e1085a3c0c4008ce11e0a36da1f0c33307b2000c1a28ce087b3000c06783d90806109c1a2850887b3033c29a80090bea1b4c1f08823104a210c42c923286670f641be80cf00120dac2fa85351d4610fc3698e9b0fd63a4c1998cc887b30df4067800906d6000c1b28e8f1d8a333421f8d1106890df61b7837d1a463c5c067800906d63a7c2fa85350da61fac1ca8eda86fb033c004836b1d3e17d400184e909c633741a284031e2e0f8440f87f706fa0f62016c04b086a47e2004c009005a0dac1b28e8f19920ff601d9354805b00241b58d0d19920d94747802d07f913761b28e8e87fb0ff46cb433380ba1174a248eef0a420e14199840086fb02dc71a40098006033c27284e306de00241cc839306fa348c78b8edb00f21fa43ff882319ba0d1420184dd067e04ec77f84351ad50df6001837d08060d140678ce1084e14221bec003019e0df41a28cb7068a156403c8cd08ab30d143f4882319c20d1427284e309ba04ec284d42d19750df627284e3087610b41be87fd067e34747818ed71aca01e409d87e9104613721bec4e909ca139c27187e706fa34541bf807f00ee33f43d58cdb077e4c2462a849918950df641087e709ca138c03c8edf18c6356a004c36f019e13942718f210abe00246988f2f06fa10ec2168d771e1604ec6af833e86fb000c2ac40098abe0dbc7908003019e011c00487e90ffe0cfc785842d23f1002679783951dce011c2af836f1e42033c29a800309d213941be851106ca47e47668ce9087610b402e8d771e16142440187fb0f46214c3fa80091b8515f602391f88abf000c2018559868a33a2299c74b0a010e0e66e8421197501fe27484e500fe16a41c14333802601b2016c05d001300fc2af4003819e1454016854b0aa2000c79b836506de3b346748f2128923c2c2a88f2f09ca138c206833f0ffa208426d86d71d0d000e2ac854b000636f41228e8080071564299836506de207441f843f1dbe186c19984e509ce169415687ed0fd21d7c3d187ff07d2002400187970afa2ecc6db483f8bea156428b85330a2a330441f8d710fd61b4c6764d7199a23b6ca248eb68fd7169415687eb0b8933b66708ec51a36511a41fc5f51dae3af42d282ad1a6e47fc1df883f048e171468e822f0da63974702481d86de0d941ca8ced103934462168ebc903b14542ac8cc10a320d0440e4cc1998236746d894491b5520766888d37070a207269bc3530b82337422e8cd8903b207466e8cd908ba0fe240ed447103a091c691481d88ba207268dcf0308ba3c5a676c3950ab210fc69382471b6d2006201836f0c360cfc40187fb0f46214c21f87f51e2e10ec6b747f5806a1fd2286c50d0b890ff611c8e1e805b00b4067407989d2139403c43e189ca138c68d433f89ca139c30d83e0805b14cc28a84e509ce0ff4016836b06d20d746728f1b1d920174a23845d067e3c1a016c3fd0a2a13942738ea706ca0dbc7478cc91d3e0174a23845d1d36186c039806d03da00b401e803f1aaa365c20a83e1100220ca3facd71106510fe27284e70c36103421f8e8307c110fe27284e30da6103426d43fd87fa15346cb85471d5a08ec70f43fd8a9a0da41ae87f507fa10fc6d847f988463c5a21fc2451cf10ff62a6851909ca138c3fc8cc1199a00e421f8cd907fa32ec21492270fb6208c68d8ce0887f1394273843e8ff315343fc8ced1b3910fe208861b087e2172676c03919d934461238d1099db13942718ced10ba1f6c4118ec51a371b4c26d4ced88463b123fcc54d0a2a511c22e87f91b561454a23845d00ba27fc40ec2471a391fe602e853309ca139c19fc4110c360f843ff87db067e00b403647f58a9a151c299851509ca139c7668dc319d23c84a23803908ba3c2c208861b067e10fe96b83e0857b02040439200855b13a427285a506f901e603c837e819f033c6be82ad1d6600dc1b5836906ba33b479e8f271da215a402e944708ba3c44209881d0ffe1f6c19f85451b92081c15e42ad99da033c6be8041087e3d043fa8d370ff23c9c68d8559055a372268dc43f1e8213a427291f9072a100c2168eeb1e2216941be91fd10391fe63fa8d37019e35f4020843f1e8213a4272836f06c63cf476883951dd616941be87ed0f463f540f682071b9214fc9f147f5819e35f4020843f1e821fd46e792f48feb033c6be8d1b0ff21fd26afce8309b91fd60678d7d008210fc7a084e909c61fd268dc40309ca138c4118f3318c704ec26e481d89ca139c06383e2887f13a427284e30aa20e648fc8d370726100c7998eeb027601e426e837f23fe2072067c43f1d66012c6318f3d25a63c9c0678f4106c60e646768ed11a6e) (ReplayFast.packedGroup 6 0x1fd490084e7190a0fe4231834d13aa0cec01980090006033c27083870a620fb43178c730fee207c4038c970e921654395867117360c7c6dd8bf103962f6a403c4e509c6139c64283ed18e6138431d848b193232c43a1862a8feb1394271898a8fd7178c40f43f989c613942748c5506760fe440e83c087f3138c27289d509d231542738c850066000c0c292e108d61c7c33983bb06670e1c298403389d2139427384e300660ccc3f58c8518aa0fe422e881d07750fe6019833309d2139427187eb18aa27542738c8513ae0fe40048003019e13844218461069a282c900817f02ee062c54983d5192a1fd440388d924a230ba403c403151a201c8fc804702a1201e4038e9b08523592403c411100d2a3620192d3095616540398cd9082233223fac4031e0e104420a87f49417138c3f5833309ca262e2748c55103b178c40e48d989ca138c5aa84031932136466087f690870eec1de871f104706142364807882a35523f5c03306660fe440387ea90430eec2f18a8d07aa3232403c4030fda2dbc400c3bb077a1c649c447ed897a12fc38c93928fd70fe420183330066002400180cf09d2139c2718c4d134e26a43f58c610c76317c3378bb30fda12f425f86c302fa15a423647ed819e000c00484e709c613a41998c4d07f21fac630863b18be100c5d98adb006611bc1fa84e909c64c2460189a9134e1fb459e93110d8e4b8c79647ed89b203743f647ff82624ca23f6c16702c205b418392eb02851fae19983f90066002400180cf0d7e12f426181810806139c27184e9189a0fd422f86bf1352269c2708bb30ab61a8437488d90e550fe6199846f0012139427183f90fd631cc24d88428fd70ccc1fc846f001213a427187eb1886126c56d875f18bd1fae01983f90fd648041dd817f08ba12fa3f5c03307f21c643f583eb09791fae38c800300660ccc1fc84e3136e26e473383f50979157e37085bf073d0fe619984e709c631ac27384e3066600cc2748c4d077e2f642728c850012000c1f89201077602b405883590a3e15a49848c0d0442083c70543f189ce138c4e384e9189a139464289c90e32399c1f884bc866713a427383330abe127c1fc87eb1c1230fa3f5c55f093e00240018821019d0fe619983f88fc71d143ff455f86660fe40198ddf066611bc00484e909ce201c6284333806611bc0048003019e126424e87ed0abe1fac3fb8823066620047f485970a3e1f8c53e4801819e12743f68003001211bc01984990abe1fac3fb8823066613a49a3874f0a0a05cc9d084c3097e1b1c22e87e315be2d0463380dd09b22004751835d1d89208e90083bb02ee0d34282874f0b2d1fae0678003001200cc24c849d0fda1fac3fb433389d2139419947eba94e18e42f9807d1c4e390c29d87eb0da638ea2afc4e128261fdc0bb88231316157c900498b89d2139462c875f15b11ffe4c590828d871b0c36385308fdb127424c800909d21ffc3f68e09188d1fb6004846f093212743ff84e91c12282a3d7c5e324010dce2a1840d0dae2fea019c0090006033c27484e709c60dcc1c28033189a1ebc3f68c51093e1fdc61f47ed80120dcc1c284e7006613a45ab47af89d2139c0198373070a00243d787ed18a22d5e23788078ebe2b5a3f6c4e709d229d41ea87ed189d1ebe27384e309d20dcc1c28033189a267c19c80090006033c403849f0e9630fc98a8a7516720f5426c8c4f18a652e43d7480789ce13a42718c4d24d23064237870709c20584628882318a61b5c403403386e60e1400180cf09d213845ab803318c6126424e8823188e319c65b8423084e1364369880116823ab49a390d30cd932de5ab84e906e60e14631849d135a126462380330716000c06784e1196632dc78183e10e9e29f2631c03316ae0dcc1c2838b0006033c27484e109c6269c62f849b0d42310c6318cb307c233067818cb78822105475192d31add0f8619c83e098c713a42718373070a2d5c62f849b188600cc35089a707160ce400180cf09c2108c2068427100232b474d83e189720fd41f0403396ae0dcc1c280090006033c7958033176613a424e87f7188d2d5e1b9838508de002400180cf09d22d5c79580330fee282a019c00908060fac0198f06976713a427187f718852d5e1b98b5700122eca617c7430e552ece271838509d211bc3af8ada96af0dcc1c2838b067211bc00484e909321f8c505c75f15a91f8e001867f0012033c31d875f0fc5208ea0987450d7e05e4a5891668fc713a42708ae111a2504c3a286bf07b205e439594b922cd0dce2378009019e13941fc88231766318c3ff837315f618ec57e8a0b07aa2be43bfc5d10de10dce00184e909ca330462c8cfd0efe0dcc676477f9ec21dee64d83d5152d0dce93484e5185e13a462c80090006033c0b3816102da1bec1a3834d196e165c08793470ef61dfc54b8b570f0e1f8c8e68373016e108c9bb4cfd8b3e16742b48f6099db0b445f94cc180121d7a215c70702c205b437d842a996f109c20a8d1b1d891ffe24c846f09ca1ffa631c3f917661264411846f0012000c06784e50fee1ffe63b875f15c910fe764835d1d4d00ce00480cf087e0cfc79b87ff07260e5c3ed8ea71a5615040194bb389ca138c411846f0012210e57b84e309ca1d7c64b483f880612aa411c3f90012000c06784e509c6126c24e8c731043))) (q (q (ReplayFast.packedGroup 6 0x1cac06f81d19e0e102c79540df8b6e0ce42a48597253e198c29881a925ba1b94128893311b625344c182732399032e0bc850480ff100c0048033095601e619c800309ca138c24e89d500f20f041a683870cae14c203cc9d50672195c73340338012000c019864909ca000c31386290c321384273807913c2278c57d82ad24720c7c18e831b1b7651746578cab195201fc5ee8bf31822074406583e901be08541d742ad89ca138c64b80030c4e0ab203cc0030c4e100c2708079095601fc91c82ad8b5205d4282407f856e329a03cc46f080612ac03c80030e0e139498a8aad0c9a2bf49fd9269159501e606e80030c6e1c1c272816d0df61a24434878123324c5450f403380120efc90085e3000614647f180330c321394271807f192a27644ee849d19360dac2bf857b00f20ccc1568e9286671864a198cd1055b16949ab82ac80f3000c28c8fe300660dac03c837e8067000c31386290c3200ca03cc0030c4e18a430c836b0666393c03e807880ff000c31386290c3200cc2fa836b0bf60dfc1998e4f00f301fc03c43338c4e1464201943323f233640258ce1081e32ea03cc4e509ce3a4c74d8d0d01960fa48fe807880ff1394273833307323a4c74d8df301960fa48fe807e86ff3ab4a198ce886674f1c721403389ca139c7718e5f1e0e032c1f487fd0fce0ab403f80791e6e382c9e38d2a8013000c27284e709c60024019871f0bce17bc19986190c52189c1bf8469076a05d49058af7091a3b6c77f8e5901960fa43fe87e700fe01e47008e5d1a450cce38f93830bce100c001880f069e0ccc2aa91f9002a296a199c0030fea0d4473340338806000c2709201078200cc1a6834f07f21fd41a8833906651fd600a806d0fd50fe619c855523f200541994009801247b2019d2390c4e188c0c3846880130e0c00180330c4e1c7c9c185e70bd600242984383800615541a8c549067f033c74f836f1d4d033e1b583691e3501861b58f3680671c7c1fc837e8013178c2718e0913d20f54458400380660184280800300660cfc03087f50e1e1fdc1c1874f019e13a41a88c4507aa29ca001c033067e01843fa870f0fee0e0c00191f9001e0054281817508d600241ab47f7903a4eea3fac03300c213a427383830a021d3c62783d514e90e0e0308e09067d0d461a8841d08323a8a1a8c7f91d3d018619f8033000613a427384e300c231344d389a906a20fcc1c18533068a0fac231c677088f1b0c23184470a6114ce66e836319990e0e01984e309d201841a883f309ce313419f8003019e4f6c62191f9068a012c1c1446387ea14ca1a8c4e309d201844d384e7189a00cc004835108c614ce33993d880130cfc0198009000619dc2b487f719ca0d1402093bb02fa40f2231c4e309d201844d489a709ce313419f80030d8614c41a88447871612f21a8c357001e170419f800307b60fac8fc85331a6d0186223833f00c20fd41f5833b0066000c1a883f323f20e1400a8e6707750fce1f98e9f06ba3b021f9c36306d23a3a1a8c33f070a01841a68447067e0fd41f5833b00060d448fc801507e3399c361939486a30efc030834d088e118c19f83eb0676000c27187f707e60da429983510fea165c2cd83f11c3d1fd665684e10fea09521f9c7f7077e01841a6844708c60cfc19d8033000613846588cdd06a20fcc3fa82090b391fd63a485950e56440c36143f389c6165c2cd8e3507e30b8444d43518bc60824a644061867e00cc1c2835100c21fdc2b494470fd50d4627384e31041018619f838510020cfc1c284e709c6271c223800900060d441ac800f00c247e41f8920086a30cec2f5856906a2480467280ad068a01041f94447867e0e1422347eb99ba14ce1b48cc8888f1fb419f43f98e320ed4a0d8468876f05fc1db84c486ff119c23281850e3e0f0219fc0cf000600cc1fc853309ca138c3fa8009067e325c22284e509c603642158af6867f00cc1fc84e509c6139c2998c850cde11a44ea84e918aa275c19f837f088e111402583890205111e27284e309ce14cc64284e918aa0fe4019866f08d206143f5920086ff138c29984e506d20fe401984e7190a19bc23481050fee111c664803d041201c219fc53309ca138c1fc803309ce321433784690cfe100c4ea84e918aa275c0678eff0c360cfc3fe87fb0fce214c1bf8e9f0a8219021bfc4e909ca0d0c081807707120dfc76d47f589ca138c6398af7091a3bfc20884151d3e50b46b545338066139427388070fea14cc64447f589ce13943fa8807191600cc1fc8009019e18ec634844515de036421548d9a17e19bca604807900e00cc1fc881f88d220760ba8502900f00cc38785008857125c21547f5806619c63a2850087f30fe4019800309d2139427387f50ce2140428187110e961d3c0ba88070b2e15a49708e64900f00cc0048f1b0fee0d8c1a18ce526aa3b223fbc03300123c6c1b48ea68ce30fe401980cf09ca14043a5874f0e8a19c23fac03302ee140a338c67107aa31d464d863b193919c65408a970c762a621fcc33b0066000c06784e909ca139c2718c8518aa27541fc834f069a1fd4338818b015a0edc54983d5192a1fdc40385310b920e6a403c4e509c2138c403862b0e92325a3fbc4e309ca27542738c8506761fdc8c291f88fef13942718343009601041c18c728ce313a427284e318aa) (ReplayFast.packedGroup 6 0xdbc34343518e1a217c43087b910ae1b741a6c30d06022d5460791d927f20a349388bf0855b13942718802819f0744004870909ca0584273874f0ea6033c6138c8704a2160414085fe819f0ab400487450e9e074433f80cf0e1e000c1a8866309320e0c1f9833f069a165a1c1c4990866207a1a8c0030c6e1c1c272816102da1bec1c1846f052a2be2156c0090ea61d140e8867f019e000c31b870709ca05840b686fb055a11bc24c86890cc621ac2a785490fa60d4414a8aca86a3058437d8251065217ec79b4251800618dc38381610df617d42fc8250855b00243879383019e1c44272838307aa4ba4281838702ee01fc456853083a30744004800309ca138c34c8c9683a300243a584e50e9e1dea067c00909ca033c0e8874b0e9e1dec00481d10e8a1d2c00182ad0c6e18a4067875308de0d4424c83b50e9e148428c85970e0e13940b686fb0d1221a43c083b71596466453443b78c4e13941dc8c9d076e2bf21dcc7070df618dc344886b0fa605841858324876f16042158f07081e3caa1a8c70709ca058437d84e71916309c64483b71a5d0ab600481d10e9e1d2c06782ad06a10ede27284e7061a0c045a791d918150d4627384e50a32148457784e709ca321c6448597092e160478d42ad8012074400186270e1e207a0e8c0cf0006189c297852d0a32002438a87110e1e139427384e3190a0744234817d02ea06140808af724020e2432784e509c2138c639848d1dfe33741a293871d3e104c6b541d18012000c34b80030c9e12aa067c0030c4e0024388870d070a0eec1db920080f3208c1e0400980060fc4156834d03a2033c27184e500f227540048c730c9e275c1c386610a610ab6272800909c6033c03c8c730006193c06783f100f2139400484e318e60ab40e889d513ae000c73383c1030a0e1c298867728024b82156c0270005074606784e309ca01e44ea89d707e2000c15681d110860eec3138e6683a3033c03c84e50012138c63980030c9e033c03c82ad09c613944ea89d71cce0742156c2ad000507462718079019e13941f8834d13aa275c0018a9307aa32541dc85310b92484a03cc3f1019e002400184e3070a1fb4400833b0c4e0fac1a6845d136e0d449ca86c70d86074403c43518006179c52d81d106a10fc600480cf09c6139c63589c713921394642800307f2479c1c287ed08660e6c2a783f087f3139427184e7190a0e1427284e309ce321400187ed100210bc2198569067d0ed6272849d18ee2b9423780030c6e1c1c0b0816d0df60a52095c5870ebd033e0678501093a12642378009000618dc38384e502c205b437d8e0915ca0a5463b40cf8a0211bc00480030c6e1c1c272816102da1bec2738e0915de31a424f8295191100260678009025619fc20184868257033c33f80090806000c27284e709c6321409583b516a20fa433185550a9e0e141cd43e98c4a189c8fb43b589ce138c648840309c2136465983b50bc648e41dc8662876b139c27184e5190a1c0c0b38161191a324431b838526161fb46068627060e198c1da855509490ed69c892748257002400184e509c6139c64286bf08060e1409586270fd9033e00480cf191e000c27384e309ca321431b870302c21bec32b865505ba324461483b507d221ec3e9886487d3100c36e85bf070a0e6c2be83a0876b139c271830b1921033e70480ce875f1afc065872a80670c3401940cf8012100c27284e719122bbc246833325aa2d3c54580dd07aa033c6b58c8719ba165494b40cf8012000c31b870309ca059c0b086fb09ce0f5464393150bc618345a785d119160c3c0194009880600240bb81850316033c1d785050006139427084e313ae27545498c970cde0f5464a85e324721cac1da869b0c1a153c2d68531069a08541c983ba876b19bc001846907fe004c9a485e3067e1fac2ca90cc875f139427180cf00120ebc549840300060f5464a85e3076a0ee62a785490c190ed60c584e1000613942718a9307aa32542f192390cfe4be433143af80120dfe0bb850481bf037c67242518652304c34340cf84a200240bf930f1c12062c27080032472100c1bf82550cc612ac2aa8549019e3a7a1bfc251070a0eec1a683370012062c2708003247202c4201866f0e561b1c0e8837f073a27fc3f5437f870a11743f642518012061420180030e3e17ac2f383b908d611b419d862704a21a6c0e8821484a31c7c0048185077211b4001862702fe100c9878663004f155412840098012009c41f800906671a7c00140df86d63322013ce09004d00ce26c938d142d009e03f80090806000c019802724020ef42f385e3066e11741a7833301be07462aa91f9002a14c206fc003093a1b8c06f81d08667179c00184e509c6275452d82ad8aaa01e62a7839a804f0ce4019807f0012100c00183f900f20ffc22e80270782399c128c549042901e60018403006601fc1fc807880ff17ac1a683c080f30024019807904a20f041a6807e84a3000c2f183b50dc6085621f836b09b901fe004803300f2000c03f821504a207460e88ea684a31524168859c842b0f041a780de80ff0f041a7807f01bf0dac74d8cc91d4601b4207803d1aa901fe00483c108c201fc201803300f211bc00184e509c21bec10a8cad1d4e037c395421580120f04230807f080600cc03c846f0006139427086fb0196)) (q (ReplayFast.packedGroup 6 0x211c30a43b7876e0ee616e8aea8183068406043b7a4ca2bb41db8ac7060a19fc9af82db15d2447455b85c3226a160c869859922650ede09281a525863b848ec43b58b861acc10786dd2756499a1d7c49309fd0446088819b27010e0ea21818e86fb0e748be83a486a3149428e8596869b14f429b854123a10cfe06984688667147c28b859685db06dc88a424b863e1d3c2f2872a842b08541258de706364fca125c2151d5638741148df0842b3874734943d044a37c20f0c7490c25059e34d92f280a3059c6dc805100a6379467140519dea0d9402841d189de13c40af416782ce381c1118e3c82cf1c940c684ef09e2059c71e82391a524f1c131839906b63a9477a835d1d8d05b62a184b317f5059e798823b1c79058606384150257186c1f340df89ae065c94440cf8e0a49248dc4061824e00ce0d38152804f19bc2324009a5461852001c4e70df605b40b084e509d21c1c00186370012018406780271896156424e8ad918b200cc0f08b3a806713a4013800909ca033c03084e7189611bc24e8c5915b204ac5c2803305b6306a019c061019e139c272800909d2009c625849d26de316c62c816105d9009e030926903a2033c00480030c6e1c1c274816102da1bec125849d00662b246108c17004e0784597402780c2033c125849d03a2009c001403380c2033c125849d03a2000c0198027a6de4c5409383e90e1a1304331845d004d00ce03080cf049612740e88009000618dc383870309d2059c0b0816d0df6085406f8c47168200cc56f40df801213a40b080df16860bb61c1886b04a31f4c8f240df80c2033c24e81d108de002400186370e0e13a40b0816d0df6037c14a8ad481bf18dc383870309d2059c0b0816d0df600cc9fd8ae0806700cc06f421589c201843a280cf0496504c0b9920d08be0ebc3f1833903a2002400184e904a20bb410a890114362e541ea8b3e85db002400184e9133629cc5ca82ad87aa3112128c009000613a44688a07172a0f5456e421580c2033c125849d09c21d14a098173241a117c1d7807d000619741fb81d101ba09440678061282605cc906845d02f21f8c1c58745093a002427484e1042a15e41f0842b135909460b78d468497018493481d1019e002400186370e0613a40b381610df6139c4d0899f187e3064253874b0d364c5456b8a7516720f540198c4f18a62e54a0c41d1819e11bc0308009000618dc38384e902c205b437d84e70932127c628829515ad057e2b4835281bf31240f08c66819f0184001815f01be19c42aa85030a0205cc3a580cf0c4e10cc33140df89d2002427280610a0e306c00186370e06058437d91df0a022cec3a5874f0e8a29dc62c8c5718b60a2c186832904a24cfa067c4c10e1a1402030c4e709c613a40048c4d000618dc383816102da1bec030815f08de033c24d82ad15b5033e030815f0006033c34d84aa819f01840af8003019e1a5c25540cf8012092c03084e309d2037c2e085211f16139c626815f08c211740e884e518aa000c27080cf0cc61afc39581812419033e030833302bd0186004824b03a20bb48fc800f06ae14849408f19008e000c27484e31886018459e8a791e5a033c30685d118c2136404a8d2685db138c00484e903a226a44d384e7189a139462a800308720fac1a18447207a19dc0be93ba8497074427484e3001226a44d384e7189a139462a80030496057c29983451b6a118c9ed424b88de138c00484e9000618dc383816102da1bec56d824b055b0a5462f424b89c600242748061167a07442738c4d0006126c34d8c43042a0374a19850883c3037424792aa82df012c07b415f80121fac19f904907e5018600484e909ca138c62a8127134e139c626800300c2057c21c83432079057e00484e909ca138c62a84e7189a0744030815f23f2012c0ab415f824e0e5402384bf07d647e2030c0610006002427484e509c631541d2815f1806055c365812705620bda0afc4e709c613a40048c4d134e000c2728c5507d207444d4903f0a6219dc2df81270e0613840aa8179034a29e460e816f18c21b9c35f85d10e56317493b815f179505be00186370e06058437d83010dba342443d80b70fa647a2030c003001213a4271870302ce05840b7809114f201842df839b03c208ec11782450496300c17687c30eda02e2125c4e709c613a462689a9134e026404d810309ca315481f84e10d96505c92e83f71886092c73e8e6b084a353a0f0c4e709c613a462689a709ca31544d4903f0132026c081812709c20784365941724ba0fdc621824b055a0abc17b42ad9b6e365c2128d3c84970c6c04d809923a64aec99b93d083c349f415a8d850466364a030c0910006002427484e509c631541f4812703a226a44d384e7189a05840b7903f0132026c2988061072e41ec98884bf26120fac1fb8c03043e198c01582dd03c230741258bca80c30024756837d00c1074600185490aaa145400482150b82037a067c7490e86198a004c0cf272e0022067c0cf03a2002427284e3055a0d3464c87470e8630b41288c94869b0ab40e8838310d61f4c42f87b9019e002438684e502c205b42718351185a0d3419243518012139427187510b863252156c1d10706033c00480030c6e1c0c272816d0df6138c1a882ad19290d463a1875119320d446164383800618dc38386fb0d12) (q (ReplayFast.packedGroup 6 0x46f4208897f0fcf03cc22444c589ae131235cd21f281e1ae2346c3ab130913160d0873109fa20ac3c3833906760c3c0a28a470d1a045c4c286ab09891f8e24988ce8f874d1c3bdc025066a005c19c809d073918064c888a705061802382ca17119d18064c888a70c021cec3bd89888c03229c4c8830112f60f3c051877b1312068405f876b105e1804382477b860225ec2ec83cf01461dec05f87650eda1fbc42792ef161626044ca87b98cde12749c1477b8332233a384c3390676360a180c5ef06011c0e4af86b10ffe261235cc985075623fa180c337067202cc1e141718e0605c435c87090ea60c043bd852d003e146c19a8017066e0cec25191c7236a469c7f6841106c201c48e591c90b2a198a180c7530e120cdc19d87c30cde4e0c236817d02ea054c180869b0c3f0cdc19a861f1dc91d8619b83390bc60f0a30fc01f002e01b2180c01f066a0cdc19d83010f72187c2ca92831fe10c063b083008f730cdc19d84110f711f0e3bd87090a5a146c19a833b0cc612ac8e391a70822472a3dcd1b306ba46f23bdc485091a23823a9c5d10ea51d8619d8335234a007c8d6841520e60b7c9414753866a531a379c7530de643523a9c22b048a4462384c3ab066a0ce438489d7099a52f44fa47098756121426984c713ce1d0c2e886ef0d8222bc4b6870924ca2612384c73f281a49248ea46b98d7205c2383c5e307751ae6014801701ee007c19a801700da1ae2381c1710052007c19a8017268e01b407b86b98d721c0c7e484131ebd1c0e207840b1eb11ae619a833b1eba3f9c2128fc48757049c9d04301866a3f22146c8a704d624ba0b8c9050e1205c409389b5024a25940bf830113720eac4bf88ab0e7e024414686b9133a0f3413f82fd26451ae619b8339078617bc805893087574d7c1d5447da6e24cbc9ad43ab82e205fc455828d060226e409289650626049c4da8117137a0f5c0d0809109ca0a0c3ca870701750c060b88091024a25940bf88ab24d225fc146833706724dbc9a383bd138626f44ce830120c10a3619b83390142028c381417182e226e41468297a68e43c2146c17126de26e20b8c8d5033a0a5c23e817112ca5244943894b075625fc35c873f05191ae636086ed0e8626f406788aa851b18dc32a89c112420a321d5c1a51dc105c646a847d052e067438393a1136a139419b83390626047c35c817112fe1d1c16e86e31382036416782b70e6e043c83c894b0dda1de43be86670e321d8441d83bb075626720b8d3a1136a047c172831311aa11f40ce870709ca0094294873f043e22ac80591d512621f4441881712326027c96e89bc88fb125423e8753138219bc4d94707866e0cec07c80fb0e0d1d4e237847d270626ca14bc8d5274226d429683371386132414b89650ea6270416e897f060241b4237847d136619bc4074753852e25949d089b51386132446a819d092a273441a87d30ea625fc18087d48ea720ac42b87528ebf02cc8494753852e25949d089b513860c149e6935f13790a5e9d089b51386132446a819d0ea625fc16e89c1092a273441687bb051a4764961428d851a0a5ca41894a8ea7270c9d089b509921ac445581a3066a0ce4185827f268a16fc1cd4709866a0ce41ce4707929635044d94703933a424c49846fb824203a40a946e3834a054a363d1ef273d12e639584b90d3318ac1ff4697852e0b321bac4910b0e0dd2346c4d7032e4c5a343c08d07211a162d585ad0e5519ee24a80f927cd15ee2bd832a8caf0c245114287850e2992328d2770a6216c49014649a16a08e481a46298c4e0ffa312c66f0fe10e3e056838e8c1b191c32885308c0b05dc90145ffa22e17fc144828714dd17fe5508285187117ee5428b8f050a30922d4c28905162df222bc0fb08fa044c91884568b0741d420c907284df160c138826f14c9160e5dd8285148515fe1319211012652a2299c5b10a6515ee0bb82628ab31c3c38f86148a67336c10d808904c50e3e1c792008a13065c26584fc89ff16c46e944e7a4f2220c52e44dd89ba08dc8d144dd90de42a41219028896719ec8e244a58b1e19aa243c5210a32165a231c1e9108e017c901444780b60804038443f8bc60d3c1e0442b84124702157c42b1cae0abc1548d68855f39dc78a842b1cae50fc77e871d0e2a05e40c080d9027a103c0a9843f1b5e0abc79286ed088a35ea21fc42b1cae50fc77e8f15081e39dc09e80c7006a03943ba885906e60aac792442b887e36bc1598e7702f206046b48f1502a604f42238dff287a379c2158f1e888f36ec18d831f1c660b9c1278b16887f39dc122822b1e3e50f46ff442b849234821fcc4ef26c50fde16781e884c30c3413043f387d6505a152c62d05490fc658285c316110ee639a87cd0f9e218c42583b78c0a1a32060c733023a134468340bb877228241db8aa9012a02ec574828324d22b9c6a580bb15d20b6c55b858314120edc554926915ce4bf4576874705060fc404a867f09962b9406086bf0b7e1ba431b82550d0902ee1f88a09076e2aa404a819307ee2b5405180bb07e20edc5548a0903261dac417926907e62b9a1fbd2690ea20fc450483b7155202540c98ae70e6e0fcc417876b07ee2b04986921315ca16fc2e8937b148e2bb21fbc26b014202f21f9c7370cfe095427f43f1941249a41e98ae687d31b14a4e43e183ca) (ReplayFast.packedGroup 6 0x1b8c0ab817f024a02444b680bd060a083c1da826b08fa277c3b089a489ef0364398802909ee13ec0d0819d111913de1d58731105620d442b87d309ee06748f280a90dc6049434685c30cde1b7c182935f12e513de1d588dd0d621b7c182830b119602a409286e2875b0eb407984f707561cc431b906b0992279446e819d00520cdc19d93eb298627146a0894e89ef0eac398863700520094294830506160fdc054821d0dc604944b688cb0d6213240ce904d09f608cc203c9fd10550eb6203843d0759037e01480df2512067445f43ad8e6213cc19b8339067613dc83290631a9a41a483584d70d7222fc9d084bd033a045c0be817f0e2e1aac38c846d0786241c1d6890289ef1cc431b84f3005213dc3f6830f117e24240ce86b109f620ac42b86db047e416227bc73100520cdc19c833b0ffe4e8425e817d0e2e11b428d8307117e244427b89068a371cc40148977119625a427bc66501f606749554473861e0c1447d4407851a00a619b833b08de00a49c184670e1e05d49058600805311bc296851b0a52148c27b847311ae272401494150fee273c24789b2805311bc19a833b00523aa4220402988e6241c29485230a3614b446b8029066a005c19d89b301ee03742039073080a41ba239c46f0e061fd42394703890211fc47444f78a5a146c294852308f213da359c73323751a3636d866f8d661ac44b6431786220c5c1fb89388ca717642ed830193520c0449c4473890211cc46a460188de18043298493092e27ba329c46f0c02238424888e889fb1d3496144f78926235a262c27f012a341a25acf8116c111462289015047243fa228c223045a408a215c1830e5510462a293d2852f0494179428d851a0a5c208827d066e0d741b58209236d104613e833723620d84215429784fa005c3ac428d866a0cdc8cd827d003e005c038820923520d948cf427d866a0cdc3c641719ede07bc7bf415b92b635044e940bd89ae132420840a9804a005c13e809d017a2624054936f133102f605489990e12261413e809107ee056c49e8991125e229c05080250a5206840b88ddd017a132c3b288ff24aa499c10e820f051909f614b827d1312229c0548999012a4dbc47f429781522664384898507ee056c49e833906760a5c161d01d095e408214bc3f702b624f4812428da6d6257a13ec8a702e206841fb892f02b626442ed893d110216fc3f18a9a82b702a43a98998815309f40ad8297131202a447f84c90d1909f614b8989114e05c61eb83cd1322201c4bd415b852e262439883f7125e229c05081a109fa20bc3b5815b012205c20adc15b0b7e22020b8c28d0179056e14b89890e6202a447f866f07ee24bc18b82c304fa0eac4c284c902e225fc32984c5132a1fe44c087030db621e441887c709fa13dc0ad845109691c0e0b8897f015223fc19a833b0c6e1f9a329c73109c60cd419d883d107220c443884f70db611bc31b844082e3100c054865302e2264213ec65313220a5c4c4880704f9194e14b8989015223fc1d5898509920fdc49785db0be6229c49e81a107ae2ffa14bc0a911fe1b3c14b40a98cde0fdc497831701522654262872d0586194c4c487030e0a21f43e094088e0b139427489851c1225ea381c8030cde0cec19c895f0ffe261408e80a9132a1cb426283f7125e0c5c16184e50e161c143c987030f722602381c337067635044a380f9119d19be19c833b0d661c0a329c2c30152265439684c507ee24bc18b83390676138c0cb84d70fc613ec4148831107a509438142c387ee24bc19b83390bae17741dd897a81531c1432989890e6219bc05489850fc61fe44c083f7125e0c5c16187b981f6233a382c3f7125e028445340a98cde1fe44c086531312135c39883f7125e0c5c19a833706720cec3ff895f097a4e8408d871902fe0f0c4bd80a90cb21104467846f245d19be329898909ae065c3988339067625fc3dc87ff12be046c183866f130211c427d882b0f0e1c12337c33b06721ffc4af811b066e19bc443846d119e061406e83c316c625ea3dcc97f0ca6262426b8197026600a419a8017066e0cec4c287b91302350433789472706233c07b80f908de037483b907306ba52623dcc4d7032e1cc423892e5102a13ea329c7b91302203c4bf84d91036261432988a6903704cc407897f0f7226040148017066e38244bd88cf01ee03741a49076901f127c3fa4653823a064c972830f0ca5201e19b83390e0d200e0c888ce8fdb1ae43f6891485970b2c0f447fd866e0cec07c80fb12a635044e4441191220eac45743f788220fdc3bd47f9893618023fbc335067603cc22143f785b6007c29183f7004a47ac0bf81a50a524b0c770871123b2087c12f47ed8fda27d23fac3350676196422047f191ee350448347ef8e1a0caa3f6c4cb13cd1fae7a68c7d1e8d1e3e3a394b3250d1ae635c84d109ae275a35cc90d09922422329c81b0f1e1c12300c66f2705131619b833b0cce19944a38d411301104630087c313120ce419a88a7060225ec1e684110fc60e8c0488025002e02741d58985098a2664329897f098e1ae2329c091060225ec05190e9132a194c37846b9879a068405193fd09f113161d5898501220c044bd83cd0342028c39884c9140510460d08335067616fc2e889990e621ae44158857098a23fc1d5898509921ac436d86372342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7e0988213003e06e40da81b70c62486c12e8719023225c2174c0b3036a06dc90d89aa803f068405981b905160ba497b87a905d6258400f89a3099613244809495135d0bae1458e7e85d302cc1768961036606dc174926d0466091484742e9836606dc1188243211d084e10981310166269c0f9891f075627a42ec84e9037206d40db863104ba22c41d4871f0e32027c0bf898f05f625444b782c105b6261a160c315037206d40db828b0e7a067c89090fb21c60ba417582bf058249ca1d5c1b5036e486a0f9c131036a06dc90d813101660eac0f983a9116a0f344d541f38a3a14940f681b3036a166c0f943ab826207b410981b5036e00544f488b105120ea49638f988753084c09880b307560ea445843ab842604c405983d7079e269a1d4c3cb11510d2e17e830911f10cee25984a6866f265c182895c866b263417e897085db06e40db82f305ea05fc38c82ec862f127c28042a1812a030618780c0816702cc2f782ec842704c40da81b70c6209740bb8be48263084c0d981b7042204c45b0831704460a8218bc1b3036e0c1ea6590ba842306cc0db8211051e0a467fe822721150a3e1118239202108460d981b7279504c61098131125a1474011852b002a084449d85d5050244ac04e936f11320f5c49b4213826224b417e830b12560c1c4a04211842223c4098892d268e24dc44c827f07a644aa108c023002a04cc04e41bf8f0e1f2c19141bd8d7e1bb2098c31703da0cd400e81b3002a0cdc19a81b5036e04c486e81ef21e904c60de81bf111204c44958335059e24a4109821104460cec1a58291051e1d721a5c1b9223d0cee19a8339836a438219ac13112560cd418188f0866b0cd4098830512550cde0358f66866b49944a0431785b6245a189c497021d04c60dc81b705e605cc3f782f4803f04c400f4307837206dc9534301892a043a146c73f050a46ea143c015003a01b2087c66701f21df43dd8863021e520c34480d928090a0e2b58201252109f624b93f484a3151429b90a682b71c7c38886a880e31e34038836906be3f420a1c0010d8a1b2497140df98563ecc3108fea80e33f041b18fc28053133c26c84d51931007e0dc81b70d960bea00bc5fb0b520a1c517400180020b7c00f801700e200a406f4139814209ac05f40df84fa000435380de823717643ab41178e2e1bb206dc7350b0245da012c3d70506180a000c029051a009400084aa804b1f0c19a8339073a43c4012801726de027205ec73f017902962c380a48003036c3a9800081b73fa430f40bd9aea284a054c19d20f1000600080bd0236243405483ab13ad02a6000811b11c227bc05e890d027227ac07989f5066a0cec4038449135218dc05488b3003e005c19c833b00da0f247ed84af1fb902a635884e50e5a1ff418b833506720e6c2df88b30db6036c0cc91f310f61e4c05481170dc504e62f98001023602f448680f313d6194c4fa89ef0e5a0c5c0148335066e0cec2c087f70756112425489d70c6e350427286b10f22199c4a9411b803e005c03687c31fd2037e19a8ae281b7028c0508300817b04cc3bd400181be02f406d800102360944054813913ca00a426b8731032e13ec416877d059e19ec4a741398052135c398819709f620ac3c38335066e0ce419d87ff08924e8425e80d9022e05f438b814308da0c1ca468968823700a408d87b50151046e19083f7023a1ac401484d70e62065c27d882b10ae0094294830f043a0d2c3708241046a43d206fc029017a036c26b8731032e13ec4158787000223a408d80df11b9046e19a833906761ffc4658449060e046c06c814281bf00a426b8731032e13ec41587870d62037c09c8af3015220b44318029059e0b6c46390410b0e230209cc0910052135c398819709f620ac42b8335067204e42af40df89ae00a4398819709f620ac3c3811d02664bec0a0830d07ee037c05440db80020cd419d80db0fce22fa06dc001066a0cec06d87e71221036e0ce80bd0e62000427984e300520cd419b83390676056c3bc877d101220b485b84fb089203cc06d86b90ffe4e8425e880111f605f438b8903284a11b41d48483120d056e0008335066e0cec0ad8d410fce00a448380fb27cd056e0ce83350676112401480d901e6043c07c88f6817b23b40ad89fb033a000401483350676112406c80f3122a4b2c05e415b866e0cec07d80f902b502f639b8029066e0ce423b89e7100226c4a6288bc800300a431b800113f61cdc05e90f1117a201ca6289b0817b20b4431873700520cdc19d86891b36199c0ad400188060eb405e800084a300a43da40df917e230c09c82db1182223413893c51bba234c40388e481b70cdc19d86650cce1fc2000c63701b60ad400040db8e6213cc2718029066e0ce419d84d70d7222fc48887ff274212f40ce88fb022e05f40bf87170d561c6418983c308da240c48380fb0cca036c47983f71a16479206dc5dd19f500063988029004a14a419c833b04a20fdc10e8001061e1bcc23988bf0b7e1ffc0ce890909f61ac42034001866a0ce419d80df0d561ac435684bd13ca242446e8f4f01b645fc8c4919100020f9a128c02903464acc1288834817b0eb431b80d90e6200a419a8339075613dc26489e511ba067405e830b23ca1f343e5886310ae0e6c34485bf0dfe1b7205ec3ab09921cc41fb80a9126a) (ReplayFast.packedGroup 6 0x961e99330804717441d2401d8a7a171200ac02300de499400e8015003e06dc09c9364803b00540dc81b700de4a9c00f88a1004a25c400e895d04221cf404883d52649009600f81b9036e01bc95388a104d6033a00ac02505fa007403780150e86043c4c185d1249d043e00e8015021e261c03781b3036e174437886f30cbe0462087d347004503f60e58f76804b06e40db806f254e2284012895d003e09cc00a80cf836617445b040b3a01e08ac7fd4025802a4d7c0114015804601bc9328014803b01bc9328022802b009405980cf003a06cc0da80151481033e07e891c816706e40db806f254e02cc06782df05fa25d2067c025037206dc03792a7021d02ce059846f004a06e40db806f254e033c087c0fd05fa246a07ec01d036606d400a819c819f1ce400f81b301fa09d4067888b03362b3c3e6810f147d033e07e81b9036e01bc953801f033e04c406785a1041e25ba098c02326de01ba07ec02300de007c45a827326de03f2059c02300de007c1268e2f0166226c5b582df05a22b0c4398925092a17f44c68273116902ce109802300de38bc012801d036606d400a8131130e22941eb80b3123a067603587b681670b4405989448263008c0378e2f037206dc953801f02620b7c168819d159e1f343e8877d0f761db4127825304ba09a44b788b111be1684173948284d3007c24a888b07ae206212ec02300de007c37c88191171094e0dc81b5036e43fc89190e505ce0afc4b793e71191093e462895712a2227424a80ce8263008c0378e2f037206dc95381b3036a094c12781310d1e43fc89182e71235094e0dc81b700de4a9c00f82fd12de228448d80a110fd093e00f8951113a246405083d70519084e011806f1c5e00940dc81b7254e007c0d981b512e2263407e892304ba072c347813112a903f64f488e303461cfc0d982df05a249144fb895506021f32012c023037206dc03792a7003e09340d9857906a2195415d80f305be0b4c3538b6b1c5e009407e821305fa261c452891d04a62512109c9e9091226ea07ec01f12de228448d897104a6250a012c1b3036e428c11590fe80470a5c0dc81b700de4a9c0118025069623f2012c023037206dc03792a711f2007c0da82cf05b6440c47a80fd11dd008e01180250421008e0118015013907ce3a2924e804b0c0c0dc81b700de4a9c012834b12b90096934802481fb072c07e82e71ef103f600f81b5036e072c7ba402581fa00940dc81b700de4a9c00f820f12de007c10781b3004600540f9822b046202747fd41f3836e06cc5b081b900de4a9c2e8897107a244aa07ec025044a088c1274025804a06e40db806f254e007c0118015013a2284143826b201d00960db806f003e06cc0118015013a2ca407e890b111e009448781f30ba206cc0db8e0f212d07ce03781b3036e174459340258bb61cec93387ad004903f6181821080df008c00a82710426007c07e820f036e09c403790f50273007c134826b114903f600f806f0582257413481390e660b94138851d0a560ba42ea934712de0c9c26981f30f9a1f444b18127101a1db44508211003e06e40da8091072e4c949b884bf098613d44b083eb0e2e1c6496883bb12ce06149d782cd01fa250a174c01f00de0b044ae8269036606dc5b042e5803e01bc16082e512ba09a4138913085cb09c400f81b7041e4432160c1b9036e0bcc0928271052f008c00a821284e304e403781b9036e0c2c1878337052e23f209cc06f037206dc4cb813905fa0c244bc8297122504e600f806f132e09a40db8271124e0b040e5895902724d944bc42c1803e01bc4cb8269067109c6037899703660b4416f8270849f007c0d981b5036e4264845824f210109c64ac88eb13f2066c39c832506261f3212ec1b9036a06dc86d82e721bd06765808987033a23320f9c979099225aa09cc1b9036a06dc17a82f30e2e5222037c2db003e06cc28e852b036e3cd403785d516c101be93481f304ba005400e806f037206cc01181b704e204e404e87eb050e0bcc0b9935c850f23e404a88a0827306e40db8297002a007403782711142007c0d083d3027247d439883af119109c600f81b7060a083c7c2425d802a0074037801f24d207cc0dc81b711760f4c12e829712f2083c7c4425d917606cc01181b7002a027448980950fd507ce4f881f3037206dc187830512de0a5c48541f3923e007c458827113e207cc4f48023002a4d7c109c09d042107ce28e852b0be6170c2ea9134826314bc0dc851d0a5606d429284b305a611ea00fc1310426007c1d482e9079a0eac45a401f842607cc098801f037206d40db86312436097444a85d70e3222d40bf82fb05b622840d981b7114a068c14082fd21f6427c1178ac48233131c4be401f803e07cc09881b5036e18c412e871102ee0464195891c823304c400f86310e3e263c0db81b50e321c94388921b063e06cc28e8119128a0b84143916704150466109801f05b602ce16f88cd27c2264a00fc2130342138c09880b3036a06dc00f811905160b943d482eb0c62097438f85d7013e263c160894885cb04c4109801f02320a2c0dc81b722420b9c87d411985ca0c8417483ab066a028c0d081b5036e18c412e871f0bae1c640bf8185131e255439f83110faa4bb42b087d108de1fcc1d983b1068e0de423584c31396276c33480fd07bd)) (q (ReplayFast.packedGroup 6 0x4dd427584f11e5a3352054c2b5015204d4153816f0e36060c23787130dda05ec15981530e4206241668b2500a613ac2768b03166a1c6c0c182f704ce39cc1b58e6c84cf1c6c38986ed09d613c4424813d197a099c75a83c50dae2d0a133c71b0e261bb42758e6d1d6a212409e86d7163e2cdc39f949282df1c4c09a82b30152029c0c48721088a1aa4a328bc4826b029c15982b5026a1a9c241844a826b1c840c482a7059a0b8c054c71302f60caa053c0a701520f7427584ef0caa1282054c47501522bc423a80a902de014c202813504ce345c208d46d1d850fee69d8410815304d405484eb09da0fea0b7c4e10a5a05ba270c4e103da029c1ee86550b3d13861ee87130ba21c943094475814e19541ee4405814e51c42708525080a11d466f440580a6430c15a84048a4b029c0b7852d00a61494861452da8e2029c23a852b840a38dc6d982371cf511d627584ef0d3a11d2292c52528e2029c29582b51b6514ae05383dd09d613bc32a84748a4b15e40e4816f09c206ec10544e1a856029a0b7c135015213ac276816e892b1254621440583923984661416f961e2e342658b8a826b1c6c1ee87130dde029c91b83dd09d613c42e881351e5a3bc209ac3dd0b96174405380a90a4a1c6c0c1840f080a102c270816f0026008409a82b901a20bdc10f852b1cda36641158df48a570e64294800d03a251e476e8ef3074e3b0a0b7c40f081613841ee85d10152149440b83990a5200340e8816f1ac235741d38d588a5313ac2788f2d1a31138622a8397072637d473682311a1d029e389871b07ba029c37443dd815213841ee8b4c89c313ac276802909c2131c2668b5c89c313b4275802916b2134c5aa40a7815213ac27684e1014e14a4292852b0a5a00a426a85d1192914b627584ed078a2d52295c4c7099a133c5ae85d116b5149629284cf09d613b42788b3b09aa3152294c4e1014e13ac27684f10a52133c26a83c718a914a627080a701520f1c292c4eb09da13c459e84c71675029e2928ef124563bec21380a68a4b103477d44e181521c6c38983dd0dda2d321eec0a909d613b41ee8e03168d0f7627584ed09ae134463940a7814e0f7209ac135081a10142058d7f1ada51e46ab44718a824b14a2840a79afe10342118d67014e355a1eec4191ad9099e27584ef04cd047e7948db31cb6109c2a18035018a187467840a9830605ec0a985250a520f7463880d909da047c26984c708e22bf405487370e7e327c16e8c30823f060c0bd81530a4a14a41ee8c711ce614ac2648a8909e2312405181a103062bb407d925902f6054c06c871b09c23b8405482f70dfa302408f92148a571c6c0c184ed18f20c142af8c0487bb14a473985250a560f740bd818302a61c6c27583050ac212bc266852d180e11549e845618e3613ac0c184ed181e157e15482f68a5714a40bd818302a648ac77845298a4a05ec0c18153245613ac294852b1cea15b42af856118fd15b627584ed1932158636b82b71e25157e27584f1099a14de63083c9153d14ae292852909d613bc27684f10a5631546f78c4c8a57149429484eb0a560f2454145318da614be36b8e888a5b060c0bd81531ce21b5c15b8eec8a5714a41ee84eb09da13c426691ae87bb13ac27784ed192232641ee8c7e8a5313c429484c7099231241e68a888a5313b42788529079a376a294ca8109a62a62292c17b0306054c915815501221c6c38984eb09e21bbc37685bf072e17441cc82b90a4a3cb427684f11ce63b5474b8ef11b4e12bc2058c4118ea2a0411b926c8a4b060c0bd81550e361c4c3778399072e054c91584eb09da149476a8e971de212bc2058c728a4b1c6c38986ef0ba2148e27584f11e59147638d87131021146e79d8e308a27144c28d84551bc639346e2451b99e6091c27d45139a6633dc68f822f095e33fa27dcda3095e36b227bcedd095e3c02274c0f30dc50dc64338370815303ec054428183460a02272c44b0f321102271c5350a72372a259c731265512962e485cf050d12561e683cf18f5122601d92e6827f15942a586b706ae421c09f4483840a2cd223ec54108461b4c3ad885c88f702549e141458f0e051223bc5470ba911ce0328f0e85030a04562443f811e16ec10e442b8caa129a203c1c9251a15ac86143f7816200aa1f3d05707bf0efc2ba40698a4a15ac2b4806900550f666118beb166e27b461e43b58932482c0ba93ba8767066496f8b0a8763189c2199284875f15b42b84001800219421d6c0010c190eae00093a287530004252438f80021b0a1a8c00107b100260008008869700048a543398002478a19bc00126d90cd600090d0864f000433543178002477218ac00125c50c4e0008b9486230004733430180024cd2176c00124850bae000927685d300048f842e780024e1a172c001257d0b0600092a2857f000443642978002497a146c00124a103fe00080fe82070004081402b800200aa143c0010a6109d613a8223202509d68478227200509c60cd8f0884d31c6430a425d830210aa129c28b21e5029633380a4849f1afc374424b8a923f8a067c3ed019d084e3a583168423126c312420f9d9632fa0dcc0b1087d06ce275824a833b127446c41398bce0e3a001c0031c5504c6000824d003e4aea04bc02f012d04662409084821f064450b40cf8a4252ba037c4930a25) (ReplayFast.packedGroup 6 0x47c05380f50a3a01540039427026e014c0ff80e300ee3bca09bc36719bd04d6053851d00aa038c73d411f81c635b2054c4ef09e24a2c5a9407786c64a6c66f400d80ee0034003811f015207dc59a412b8a62350a006c055000e0724204800d1b4d047e03b8055000e0724053833d08960acc204835f1b6501de00381c90e521c6c3898076815301540538d990566112a03bc4072186152434e93d480ab001c05384eb09de13b403b805503fa143c02d94270952239c22484010a420b4c0f4405580aa014c00381c901860d9466a407783921ca438d8713080e430c0ff8166800f13ac2778007026e02a403b8db300ee02a408f946d1b3e0d8c6d3411f8152330c03bc12b00a60744003869d09d613bc09a816f023e0d7c6678dd9041201dc16c411f9bae13ac2778ccb0412047c16c416f826a04ac02980551bc23a842a280a7080605bc6a24097812e335209ac0070256014c05480a70872521409a8de11e02062476e845507260e54500418983a23b0c257816f0a5613bc27684f1170a0d245c9416f83de38da09ac12b00a6001c34e84eb09de1ad2095c007014e04d421c812b06de0d9c5a5412b9de60d940954135800e10dc0f884eb09de04d409bc69f095104d629c80a7080635146df412b8822337a08fc1ef1c410466099807481c3029c272861908063ca475084711b65025e1ae8cca801b0d8c6d94007812e001c006805519be035e1b18cd4812f3c74006400b814e1114a328d6d1a4a04ec08f4007801a001c054800b03a20e647698d9f1bb23aec02a8ec309ea01dc0e88ebb1a2600c42a181c10f421e7c3ba8763108a025ca408ebf06e639ba04bcd13014e100c275817b030613c46ac8151027628f404b400b8152002c6cf8dd91da6150c74880a7080651443ef87a30072514c03bc1ef1c49002e0e8800c800f003427784f101ae001c0af8ed2800f035c03b800b0e261c6c374800d014e100c2a18119026a07446ac8ecf290210ec3698ebf1d86186c070863d10a647fc3fd81371d7212bc1c08007025504de22a83951bf208d4689413589de13c40af8e908233035c00684ef09e20464369815f1d9d046603b8543014e100ca2887db108a0cf406b800d023204d402a8440826b13bc278946502be394a08cc543291d035e03b800b001a02a406b8119026a015419780a709ca186409b85631bd2375c01c847c826f150c0d680a7080604dca288eaf0c86214c41b85a50b4e3a5422a8df4826f150c3ad413581520034005807701ae0cbc0d680a7080637ac7a18eb50ac62ec4a2887d700aa139430c813480ab13ac27780548233003427584ef00aa02a4005807701ae0cbc0d680a70806139430c811917621b4c6f58eb50ac651443eb8135906e16942d38d50823314bc7a140d7814e035c6bc843b1e460d8c77c40d7814e1c4c38d86e909de13b427880d7087610b46bf86d302324ab464541199ace12bc09a8d5c81af1c4c38d86e901ae13b427886d301c635b4a408119255a13dc09ac3950a25046627584ef09e232446698c5281c713ac27780e31922124c57a40e389d613c423c834918c1038624884eb09de11fc648407780161c4c38d86e9001a02a4053840309de13b46e58d811b8a34fc29d816f035e1b4c03b80e11b46038c198883710a6384433f81d11b3e04646cc9481087636b427d8db3089e322a08cc4eb09de0d7c2548db281c3371422a8d870452362a005c0a90016372c6c08dc50a7606bc03b811901c2368c22a8d872582367c19785630f2e1f7411a922719ee0e546cc40e19b9604640d78dc501c6038208cc61b0c3a04d46d640e389de13c42ae856306a6367a070c33100ee372c29d883728b101de2d285a71b4611546c3400b801614fc2a18f428017002c03b8f4281af3ca41b18efa80ef08ec725400b81b2003405384eb09de002c1ed80550889002e00580d71bd1002e06c800d014e13ac277800b0896015635384a880171c4c38d86e9001a029c20180e103da07bc72286d30016191433f8dcd0b3d002e36981ef03da0364053885310b221543ba8841048e046400585110b8a17cc2cf86a7088a519470b400b83a2029c1a081ad00aa002c682839500ee169441b85c50aba365203bc4ef09da01da02ac035035a029c20184ef09da13c407280e3026e062402a8e250ac620dc2d185a5072201de72a8f3b1db1015603b924d0eaa01546674119806a08bc42c877510a61ecc36981ad014e100c062861d0526039407181cf039a04dc0c4875500ee04620c4c4eb09de0cbc4e8845713e5046627684f1106e06c42d185a5072237ea070c0a7006a15e420181c10f421e7c3ba884501c204643698f0d031210b4062861d1e4648749a086408233029c20186430c3a062411d8e1a81c30364053840309d613bc0bd818309e204f436b815316ba2d0c5a98b1501c2191416882df05b60f6439f8118831313bc2768e631e763c320b7c6190c361e646d64135a8ca363a006d3750f4e014c054818d0e4a098c09a800d09d613c47968e50801b014c38d871326ea00341cc86e902de148c6d3823b1df105be27584f11c5a39142fa86d306f5003602984e3014e100c27784ed02de362c68181f1001a04ec25880c5018e146c70b416fa6ea14a411c84eb09e23cb46d341359c96372c11c82231a72385411d93c71e8502a605482050406))) (q (q (ReplayFast.packedGroup 6 0x179418f80151e9a151c2d882010506493410f4291844608dc11c903903a616c4818836b06ca40ac816839305d215d212cc0150521088e0e985b1046e0454111839904b24e7c1d68bbd0a8e175423a826302ee504c287cf2d1f7111d603e869d28ed0eb600a828f052315fc13185d300fa0bac3239476851f02bc4ff425983a616c408a831f002a096414785470ad617542cb80e3864e038a147c223141e0e6411b8bbc8447074c2d88239046e0454111939f051e151c2ea90311e5a504c33881770d4e01f4131428f822a088c9cf81d30b6208e411b9039051e40ac2a885d520623cb49349413208a05dc1b2820b04c63e2c816428f846e08e481c836b2061088e0e98239046e045418f8259044640e42a382bf0ad6143a111c239046e0454111902b072640c41df857506ca40b2111c1150446076c19e853903ea08e411b836106da40b47a680c9284e51247fb8d44844708e411b80731e99088637381ce81a303440a941d3846e088c1478399220e045496d81d306d64eb41ae8f852092442210cd4a90ade0eb4a3b4115822a0864a50829106321d4423a91a30a36202c72e80850a2e16e408f82db044111d623a81150a364f1c296451b88ea045428e8f668523146c11f8291022a08648d18225212e397428f8517101637042dc811f16ea167228dc11504320a448d190bb0452422c72e851f0a2e202c6c885b9023e354c2ce42918432045414893c70a36089478e8f628a37045423a8f668523528410c81150522146c2948a248a3b08947b1450f823e165a23ac21904120454512851d23460a4492687aa843304542878475047e08647b94475822a3d9c10cc1150a1e468c2988225047e425c6e08085043211d42974531822a143c8d18d91217608a48458085043214c423ac03b277a069409284748a63143c297c611219114ae112823f212d0a461488225047a3fe2287c1150a1e4f1c1cc81d30a560dac85c8225212914ae85582252119143e08a852b0a1e14b67b3823d1e8d14ae85c823d2011143e08a852b044a08f42878ff88a570454858852586d60d9485590ad0a4701049aa41158a4a08e411d8223046e04548888e852076202c72e851f0a2e16e408f859d04123efa08ac525044608dc2958115278e148c1048f84822b49a411c8237051e10fc3d5851b011240340f781150c1214a48189201081114ae2928223046e2894864820903fe3e14294c6090f5616c4299808b09ed149611d8223046e149429493c71f7e149429582db0a3914a629491108a5714941118237219218449e385298732074c827910e8a4b08dc147823b047240ec3d592291e99148e11182371f0a147601d8a4b26be498a28dc56b002a1eac2d885470032022c10d828723b61b1417b4513884a3512287d2290f550e9e817902d074e40c2281d229277913ee9008f2c89ef00542c585470c1605ec14340c981921922278c6d30db244da277c0570f7913b62ec8b5e89d7427485290a100163fea272cbaf16d2457a271d00727ba4292270d09f203e090c89544c38b16129225ec363229912ee1c784bc89731c3c38f861289131c74261422fa14a4404117916c880f1264203447d8a864f8a23ac16f00d911ce1098f2c83c308740f092b480a7177c02941e18f56087417c851f03c2166a228c45121464014113909088e343b45d54275a64e024413a909f045a43ea22cc5b70721115e25d825c88ab14dc1e988a2889f0e3c26142218b3a4ad40e6831b044110de18d81430151002e063813b005e002c3b880e4871b0e3425f412d825a04a401544118bc65322204c45907920f4c5c344078a0614040ba941e880b2acc7c58bde817b124c1e980bc86eb1cdc0d0837487bb154400043d98a8e42f2098c13104c90ebe031805f014d0e0e21c8dd48703052c05343738d821bb2174c5e324020efc99b42838ad60a0c30582e9050e19d405442bf8a8e0afc519435ba1ce198a003c00708e50d0600384888663001c1d7432f800e1a12176c00709710b9e0038698854b001c1c14297800e4822149c0070549099e0039252846b001c8b341f1800e17b20e8c0070c55073e0039238839b001c94741af800e36a20d6c0071ac5063e003862c831b001c1764189800e0b9a0c1c007270905ee003936082df001c93d4137800e474a09ac0070d7904ae003928c823f001c35140e3800e0a5a070c0072449035e00392408187001c90240a9800e1caa053c007031d025e1df937e80ef001c239835680ab001c0da86e50dce172c946828680a7172430940518d4e483a003c00700a10036010821e801747fc3fd87e4800f029c00381c900aa002c0618053198a509c006844b0a921a74907400d83fa0d0c94d400b80aa001c05380770d9e002c0068341241e014c1b283671de500360538007012e00340dd805509de13c41ad84eb09da112c27280f3284e146435a8b03241e2934070409783921ca438d8713080e430c33093d48017001c02a8713014e196439086a905a60a0c04b800700aa1c4c05386590e421aa42b582df00ee06d438d83410b36002c1549481025618d4252400b80ee029c32c800700aa1c4c39086a905a60a0c0058cef0da633aa005c00700aa1c4c05386590e421aa416982830cfe00340dd839901ae002a03bc0a702f6060c28e813500ee036409e8153015101de053851d00aa) (ReplayFast.packedGroup 6 0x8661c49200842f1c34134406b803201aa025c04b23f5007e2f2824d003e0c7c3a48327015107ee237872e83f3151428941e18b5a074e362828680d7003c03541c787f219dc143411583a21122068ca7307962a0a049c429084e469a02dc41f0842106c8d640498cf219d414340458a66097a01fc5b1050d000600080450092016c01f854d24b6495c00881e123c100fe02d80490002011459a8093007e071c28b924d043a0892049c05b0092000402280d1046e024c10c40d180b6012400080450482089c049ce5d0a2e495a02dc0490002011402d854d1bca495c10c8001008a016c2a6925700923794113405b802a000402280d10126016a068c001008a4a7402dc05b0002011459a8bbc80b70004022801501a2016c049c03f038e024c94a83aa80b703449cf823f009200040228b35044e016c92b851501260ddc13140d181a2012430840d1800207e4068823f009200040228b3500b60b3c8f740d1808a4112024c001008a4b3c71f8f39002204540688001008a38fc0078f39166a074c02481fb273e4a04100cfb91f6e0d747da41fb8aa6053a0e9c201059e07ea0a7d2a505a607ea068c001008a38fc0088f39259e034408ac7ab0496085a068c1d30bca4d0c00080451e722cd45de8049800201140e982a70bca4b3c024825f242214cc0bf814f250e0342024c001008a38fc00781150092074c2f28001008a38fc0088f39259e06bc66d824a809300040228e3f00924b3c0ab80d083a701145258001008a41140e98200844f08fc11e8f52844b08941148259044d0896112823f2236444c12cc36b22150906112823f1f1901160008205008907a61878ad2838b17a41758b83043d022604480b4819310fc1cf40af96660c0c5fe40458002080c02281e9015e011406482170f56022c00080450b62086c1f481c5002a0b6c15390c905ee1c3400440c9815e0114112823d1e921eac045804505b6432400085b104360fa42e880c9038a005400482a723b102be057804503d30b6c29741c3978612a2057c00104060e645de804505b643240578610826f371c07240af808a4f1c1cc82250002080c5df405b9fe63f341b08fd8808b000412081e9008a016c13180af038604dc036821883d308f411f82410002016c13180af038604dc022806d1ea5011600a805b04c605dc0e183ab0df6011209bc241002a000402d826304be05fc29981c307560a6c17b813703d1092e112823d1e9107a600a800100b6070c0f4824183ee0002100c2a705ba01f4131825f0af605fc10085328453443c1149194846f3efc1148f84844f441c114918284333efc1208f4c808b01149164083810602720f4c263075605fc12f81e90a660a6c94342179f0a089c7a642018e1a0bda0a7c01502fe05dc18b814e83d3154c3e241d39c7e003c00882a705ba0b3c03e81e921a61d1c3c7832b19b6181208ac57305950326064827f04d62f1c1878b18819308040e9405b85be01f2000c0c90002085c04281150496086402d939f277a08dc796828f242108de01d93150e2227fc035c01b0695016e06482190076111c00081150192092c02d806b047e42e41b58365046d01ae86b836b06ca430403590c68497000402d90b1047e433a11bd0ab00d642b210cc00100b63dcc11f8f668003032408a8001075a0454000939f0192016c10c82370bca182c90d92110af616c427f817f02ee13dc7b68505081209e413d823b913e0f1453142378432151c00080c90732016c08a9181046e097ca548239849651da11bc547273e1f1412c8177282645ea10cc0c90732016c111415982fe05dc0a940018002283c06440018432056430581150bca0c7c2b58015094a073c0c780c924c2151c11b8001013605dc02f86fb005508de06481150bca49849c582ba82b308642b5854701920e6402d8115063e056415f8597052e4602111cf6d1ed20dac7b8421981920e6408a8397077e15d477240d181a209e413d81d2842f016c29583068003179400a92dd000213fc092817a84030c2c32b4063810a018c9c541d394320c3c5384159802a024c03e85ab043104de3868614825302142dd927d282e0e42068cb0d06120c2c58a40c981a2032411e805b1e3a3d1a068c05b019208f4804900306d60d947ff90010a463d1a064c05b01923c747b340c980b642e485885251ecd016e064823b046e016c78e8fbe819308dc02d823b047240ec8ca918d06ca461c1fe8fbe80d70e541ef4063810a04dc0a680630319016e11b8115063e074c2d882230bca032427f805b0c1601ac908939f02fe05dc27b83410a0a3dec0f784091f7101ae3058547010a13fc2f285b1063e005412b856b050e073c0c7817b02fa04dc15d405b822a088c2f286150e1a074c06484ff00b648440bf82f702ee02141cc8237177a005401d93bd01a20eaa02dc223022a179430a870d03a6032411b85cf07322ef404284ff0b62005401d805b005604a417b82a3050e076c03540c9822a088c2f281d30b6208e411b801504024adc908939f201a085c0bf817703de4d7406485470c1613dc0bd82870ace15a40ac917d074e28b413f8b7a819308dc11c9039044604542f2861520621d3c11b8239040204549cf81d30b62088c95b85cf06d640ac1c99037261240bc1b791af1e9a03242578345085a40ca100c1150446074c14882370472)) (q (ReplayFast.packedGroup 6 0x222193c58f064d07160db81c488f7000423d435d86ba3db2135c46f04d518c63af86688ae71d14376456d802a15ca12dc5b504b513361688072807f06dc01f424b8e3e092a193c749064d07160e282f887670f541d9434186821842263cd49098e1332265cb9f09962e8a1ebc6310ad903464df83d701a119dea3b94a8892b098c022817f250d0f5e1eb849481e331bc7b340eb81e203ac01545eb8b62299c9a5400d801a02a21e2c3c5225506f63a281bc84b7096c99b43ff8e1e0ffa17fca4f127e298417f8a2286b348041de85eb06b1002e80c9051225244c4005912c8b4f169c8ad4647877e415c32346758016455a337ca85078e29ca335d1610dae456a334c3bb077a017c0f54661a09643e480790fd001644022c9c0130b2519461fb83c08b7b104c85042958cce03e414a456d8ada432a10cc02b07ee0862183c30722b216f489d45418952156c2a0444188460fea200c4410ca2100232dc74b262919667f28fcf06d63fd232bc4992749194e102859e83df07bc7b642358dca1b9c11a46519126112a325cba91746135c589433781de0cda324c0371ea90a0e07f828305c518f631e90568c8f0ef41dd80b1186518f6168944c8bfb522c7cc455d8bfa18f42ae836d1f85157631e8fe088f315742498479155519161e983d1146d0fde05683f68c83518c15d463f8e2215da08bc70f022d18f61b4836f1f9518ce16b84aa86770cec1714599839a1662318d1bf2386108c8cf462d851a1bb22a0d179097d142e3878540899b2d742668b5485e7005410882f305d6142a2a0c7170e3e071a13fc2bb089209fc11343ff8e2e1c7c39181c6852718cc2a083fe801b16e4178800d052518ae00c8cda8c4b189461b830f16611896185830916b911ee0d0847a8c4340fc79f82868c333a743ce432d80260cb21aecf6906ba3daa0f4c1e90c322a9a0f4c30903d1187e50e8a8109a22a2219ac33524690bb622f82ec8c330c2c558460da26e44d436991308583041416046079eca3e0c1168f4a858302c445b428f802a0a3c16041c983a207222b0c64b0cb60a1a0e9c1d3050e0d442b046058bca0e320afca5502bd180e94f817b24f902ee05d848d09162af205dc0bb092e2e4215ec5e3057a4e2a300c1cd050d17f67ef8fef06d63f1a2fdc00108a1118e2b584628bdb3e8c2f4cf65048e3d2a2abc55724ad142e0bf826484831914285863e81eb03d412045e78a9642f22eec3110775175e5d183d71471131e01484d3098d09ae135805a8b07149c2c143cfa57a1bb2024c5e5002a17240e4804903be15da1bdc37b0bae2a7c1e78c608baf0f2c1eb8a7e815f2c7405745b787360f04343456f8ade16da2e6c54f065e1b942ea45c5823e167a183cad10b8a0c1c89d45c586d216f61b6915c8a27181c289456f8b0e15bc61c45b78ade2dfa2d5c7410dd916a63638a9c89d716e4275821e8b4f415421391608b4b0d948a845a38e2e1c3435445a1966a0dda064c0c91b49166e21f8da48b0b117455945838a3217522bfc311078115ce17582628ae3409c8538243226515be2c285811701129629980b287bb1f140594063a896018a1d5c01507b908be000822e80ab174c02a40938842024a1bac3d306e90e3631883aa85eb00045b042118d8a0bd2097c12f0719072600a84a482030404108412b839204aa248c491145509f639e827c898b0c24262445197ce3e7220ec42f2881105e10e845087d300041f4912e84d7105c135405b883a016c2c1441da34e46ac213907084ff37f479d4273802a09fa135c41d04d509be1378b7d145e09cc5b3456d87f6467a067c4a9019e12aa2b1c4a914ae35022b0c1d108d1124643b84970922237a2afc46f15990bd614e82f48abb2abc2408b50844f089c15d44eb85e20aea1fcc10308d109fe160827e85cb17343a182e5051a0fe20e3c1c701510d7e2f281e486970d7c275834a8a8b0ebc0f345418c4e0aea0b8c1711f3907d60fa8f6e8a6f12a425584311a8114c607480ef0055092e38b824a825736ec095448980921a5a0c0c181091114be1168f848017103c0054337866e0a92296cbbd0a57088c1158bbe8a53153c33145258e624ae228ec7490002101430a40c3818603da28dc00117bd144e13392e1050d10162f18404886f4d0c1714327864e10da1afd14922760d7c8ac44f78002406c84d822d21ed13ae1b483632271131e2638b5881ff03fc17144e78a2a148433144e186ca3dc226ec00108e3427c895824522bd106e20d847116420c1459b44c389ce00045b2927888eb00045f7447185fa0c2c5964447800208145ef441fa5022fd220dc309061e0c0c60043e9a2d2091485143df800237b41158d88878b000484f822b21f50e7e00084e0816700041cf80b3048608c484440b3800202ca1d6c4eb20850e9e1b583fb214d0e7e00093ca86ef000426e90992032091c89a434b9fae44fa1a0c7430b9a0022183c36f22850bee9ec818524010b2e00a84c2857f1a9c95742a3830a185c1314297a76e4842148c42d1ba90a3e1fa85b2850701241664115839e045213fc5bd050d09ee007928084f3151c114406f8e0201ba135c05b20fd09a672e847083a715a497040d7863602a406b81d284b31c8c0c3846a849716f41a8424181da00aa11ec6c505f508de19386a884530cbc2ea4227a8721122112c1d12509) (ReplayFast.packedGroup 6 0x974925408181e64e2c04082bd008642cc03a82b3087648a4000841f0a590206079843b2716021c1cd8043216601d4041843d0566085493f8247010248a408d849924d20d5418180af06ba0f1c1158f88823703cc9c5843d0876021c1cd8081245208541238043010601d493f81ab0b7e0acc08d82db0b3e14aa08dc68116560c0c535811b015d020621e80f3271610ec043839b042a091c04090b3040248a42874247810206d2100c49906b248a41aa8200842b03cc21d938b010e0e6c03d8279008603cc9c5807508760acc914852b01e64e2c914843b177906ae07990b32716126c040807b093e010c04181aa841f040c34441ab85ba0b4c0d5418b8c4a0bfc1e68302830f075c9c541098c1a13c434740cb813200aa03dc0910196085415b8109056601ec0008e47088238e2084c2b303da01cc10740cb8196091c18f8319030e2dac15b83951c8e0cf438e872703161c5408494751c52480471c86d306f5061e06582df030e10ec25541878e2a05e490582af05be0954157818705f5032e38a80ca85f71c8c21a83b4848f1c9c38a86150e4e1c54123944f0392184a123c7270e2a184c2ca82b70e3a1c540bc872301220bec1cc8cb90a0a12ac21886350595060600084e3204a091c8b6416f887601cc90b843b068a14640398593007a03dc036805926aa069c0b7929905be129c195846c82df049c9a8816f072a0602195c70f26290c5606282f3827a109401b8772846b153c110823484f3151c86982790b2d0a063a792cc84b70eec12d83bc84f31a84348827881870cdc061412d802a04b40bd42578bb20f2c14041ef8c36339a0e4c027039208242ca8cf50d6a05c20e9c0011f310726013820905f6182c3048547002a0b2c2e481d10ce6074c0a1417180023e720a1c50b08c9009e039802705e601c2013cb3519ea009a070c60b0a8e005407081cd07521672013cf1d05e60e640f78ef7067a151c2bc802702864a940b88393146228d451c870708121cdc12b8a2c82873c74179839903de0bec3048015023e050c1c98707062a0b4c0e4431582e214cc2048274839348ec3158462804f3c7417982fb0c1618242a383150b1207240134315a526005495a851305c605d419541ef9e3a0bec30586090a8e00542e48b3505e60da4289850b0c2e11940e88315157200041b181ee86d33c7459a82f30b920e6417d86090a8e005435a811f02860da48fc8011043e00041b1827486d30bec304860b002a172478e85d105e61ad418a81d10d3a0e4c2228609002a16242a3811f071e1c1c78e80011f3211548d784bd09a203cc23c436386c63e5217dc2fb000238a415784b3198e0da47d582148967000471483631c450beea1e8001040a0f7a179c2f306320c7c5128cc685e715a42a3859d0d261a743058609002a047c19782f30c5e074e0e983930bf5074e2b4815f05f6074a137c2dd04dd12562aa84390af911fe0fe8072885715a41f9c54928e50f3e15187aa83eb153410285691b41033e06781f4876b11a435a43b3833e02e2090c17f024201a21d3c65f08550dc69a390c885e70c542d142218e86152437285c70c12088430041f7a73e491a0f7c1ef1f3105ae14583d5064d053e0b5855303ee0a8c79c8b3525b615d477281f7029d05ae2a9801505e60114388871905d605ac32686ec85e7154c15382a305e505ae2f294a882c71cc4259936902d2058c0b593be826f1874062813686b703ec240919884ef02842ed827707650d2607d848102250c9e0cc84970e72473c8dd415d864e1cec0ae432797421cd45d1426984d21392152c54906b506ae0d582a481c7151c071866c84db0fac1da920b0e2e09b212bc47f0cca0d241b8406384ae018a151c5b1074e38fc0088cdb079e154c59a8f39054e146c2f28015064e182c2ce920f0af60a8ca0882e2879f0e9c71f801119b60a9c79c8b350aa60c7c3e286c1079e53242e243cf99b61f143c7904517bd0e9e2a983cf074e1f121e7c1f7040a16c490892b702fe085c87543a783ee154c15a82a70cee1252121c51b048607f49148f05079e4e7c3d5800105be07b418384ab08060e9a1e7c40524523c14777800105be07b418384ab08060e9c66d83f306f9090e2c98f0505a20f3c29784f70e8a00041ce8ab300ba3ba49d980a90dca090a27bc1fd24523c1416d82df03da434c33e939f0f564324559830700ba511ca2493b3093234d455a83a784ea0e9c27b467da1a61704202452f85be005429786710ba6172c1ff84a70cbe045a297c70f05a20b7c1e7858321a619f420284610a0110160008ab2879f085c2ac874f015200042024243879e0aea078c7eb01e2090c29746a980022fd2351c3990de104261cc86e880cb019408441c385be070c90b46999f420d9c7ca430386062c8c17e8b2e86070c0c1848bf68d2f420c869844e89e31b5c27891748d1f45b436a916e83df07bc7be44cb89962c4a346d051225a104c89345bd8b7a426a0dac39728ee4802033c1b500ce00aa344c3ff08d9084690382108d0f17ac3e245cd8e2e1c342e641f59f3a07d47f743b98b020ee2108c211050d1a160b480b884a3094484d853922850fbe01083ef07f119fe2f580b287bf0f7c70c46798336067c504467596862d741e68a22816b020405a46699d622a9a31fd01f22aa415433a915a8b1f1c3c31f408984ae)))) (q (q (q (ReplayFast.packedGroup 6 0xb2e1bf857e858714ec5fd42bf8de21dfc1cc82d100e62cd407180b2857b064433742bb8ba6155437842af8c7a082a0d5c4590741035e06b81aa845b035c11640eb81ae03aa061c0d7018509e606b8278846b035c11a422181ae0882070c0d701c1050e06b81428487035c12142ad81ae1512006c0d700190a9e06b8598842b035c10a422581ae0892114c0d704510a9606b85cc8547035c1d7407781ae01da147c0d706610a3606b832e8517035c17341f181ae07c20e6c0d70399062606b81888307035c0c140a981ae02a2053c0d7014d09fe34d842f054909ee9dd83eb182904d606b8015246a04d42b0423b84760f4c44f400781ae052c298814d000d099e63a8c83184a03045a441f983ea44c489381f9213100a6263937b005231e426b8c72841b1094106425b88724d2205fc199017d09663228a3507aa2e82055c0ab0ad9015606b8054823f035c08f42498c9a1974143423f83da01cc00287b68467001415d4231953a10fc12d420d884603d20fac00120a106c63c0876d0d0a46620c8c3c90559051e1459352821b064c0a387890f161df43b58685021904f630d8415018e113209bc07317bd046e0cc91972331037e0c88a290cd1035e00080d706360c7c70c8ded2696379c72082491a01035e106800501ad031622e947a81270fdc1de40278a7a0bca002cf05056a001400ec0011f490016782801d027a14d411880df1f6a3f0c2fa82a704b2009c049811b1f4e187406286d5074a0e6c7e48087084e21d409b823310a621540028bbf108214340d840df84623c1406f86d30daa3eea06fcf0503ea0ad40138dd50de2100c118813d02363c1415380df0522099c341824110b209ec4128fa91f5a13d426f40df8a6a3c1415382b501be190c13d823f1f1d09ee42987b301263c140138259264209ec2fb85f51f3109ee049802705fa2cd416d86111875099e782823f1f3908c67828027029f00047d1413d81263c140138ff301263c147de823f1f41007608d80931e0a0964153813d244e1f7c3bb88271f5e0a9c12c813d0236489c3ef8777104e009c7828fb1029e096409e811b244e1f7c3bb88270fb221043ed88450852024c01382b5069a0a9c36a86430002144400e85f52241053e049833d029d04f615a8093067a3c1432c411b9e0a09640fa813d023507d60008f90829f3c145de4093840a153492b8483004e0e92045c05b012609ac21291ca804f009c1018f38804f009c59a808b00023e0c7c8839904623d2a013c447029e099c28d802703ea1aa2136c6a70391099e525825d97be0f645fa408b840a154c15383cf0546022c343934b042e0bda12ccf05056600047ab42478d4e194a0bdc17b1ed908e6a3f8515289108b6143828d065e1bba0c6c01307dd01ee03d818c84571d3c909421d893209b2044c05f01110276021809d029a01ec1c0421982fe16da10ac2ed044901262e780488403096428941e18bc60a3a0afc56902bd07460008570839f18540dbc00b0c2506b634c8f9c81c7073c071943d0b62174c0db83ff0e8a1b9405481ad0932193417581d0839f038c1d381ac832306440c981951409038e0718745035a073c37641df9eda13847b541d18b624f1c10e81c7887e071a0e7d2690ba616c40db87170e321b04146821b24fa336c0e783bf0032084c24c83550aee076c0ef82e281c7038c0d641cf89fe49f466d81c78022453a071d41302ee1d142e9943d0b6206dc11c80e30a4215a42b581cd0afe1b0402281c6835b19c40d641c7a87a16c40db934b0be21b040e680e2835b16c423b87c50aa2157208ac569001604520d5c5d3051a071a0c7ce5d0191062e2cd83a082f700d47ad412f83da01ca096c56b022b0afc0e440f58002417a075c5e3035902be00582430e2a1c9c30a408387f6427a005c1c90c12182c00a80af0106004400c80210ba20b2c10c80eb25a60e645a28393085a04b4000863f02ae002c16d818a81d707240418019002a0084008860904320b2c05785950c16081407581d1025e03d425581ab016503d62298085073903aea1e80d780020f7a041c0af0b2a072425582cb015e16542c580d7040a17242a386090c16072400a80f5010203ac1ce84a922fa0d4404140f58c9e1824305811508920c74a1e83ed04fd03ae00a817b01e9035e2a3858b072600540e4842d09764b4c20185c9015e1654304860b09520d4406b80eb043e06e41028399015e063c13a91af00020eb4330822d0585063e00083ad0cc208b4812417b837212a20bcc17f02ee0542075c0150b16151c14380af0b2a182430581c902f202441cc820501d64e2c66b8115095503ae1cc8091002a0a1c25581ab01d6335a0bcc0150b16151c14381790c9e05e42c580af0b2a08142a3860b002a0a1c30481c902f60d0c096821f016505ee00a828709520fb407a844882f302bc2ca84ab039102be2c585470c12182c2828173015e180c1cb8205016502be9a3860b0a0a05d40bb81790b2a072405784a70b161824900817b21660b2c1ab826682f71824305850502ee480400a854702e6162c227817502f216540e480af094e0b940bd85470b5a0784366826704f6453a0bdc5c9038d046e0008f9e815f1654305850502f207240b985470c120b2c0c7817b0236081405741ab8732020408a411b839e081415d40afa41e02042524083871e) (ReplayFast.packedGroup 6 0x16542c5801500fa4a7c2dd814307da095203ec00b1b4900760058205041211d400e800b073610fc00e800104122fd40f381f680f301e42544029a27a0fec850401d805200749698591001601f42be8403085a081402381ed0002416485291630a7e031c2588119045d01f6005801d040a0602014c01d001600048b6401da5a608242c880eb005215f4201842d040a007405b81ed00023d5c7b2802f806a0582014c0290412002c01793ff1f4500be0758029041204ac017807d052202de0008f9a80fb082400581f4805f4b4c03e92d301ea031c017813b01ca1dd442c80b70da60b0a05bcfa5016e3f92095c0011e9503ae104800b092a08140fa407d9eae02dc7ad4029805210e40954029801608240a7802904121b4c00e40298002082401492d30016005419a859500fa3e647cd845524264e5c54c84af01d63e5a03ec74f04561414055934700fa073c3e481731f463d5c7cd84c1081e187c21c84991f4a1adc3698a511f2903ae1c4839501d504ae2ca812b0052462c2c891f9001e00440db85950016178c78c83a10b663a3425340298b221654005858b002a10b4106918b23f20cd4008801303de00a410a83a103c2129a014c5910b2a002c2c580150e9e0e84250802907160fd41434215842a0894145844f08be115a106c591085a47e400985950b1600541d894410c4e117c3a1822c81eb103420780f483df4d1c255416188fa1e843ba879b0ff605b40b084d1244506e623e879f108a1e843ba879b0ff6150c063861b02da0f9491192a903dd03ae005822b0f9206e421680ea8373002c2c885950b16083411587c9097200541d08387050e18d414f8015242e0d0c25481b900550836005822b0f9210e407541878102061a0fac0010bd9079e2ca8591241d074e25c86ae83871d3c0e741b5a02e27fa095c74f095503be04293bc819704ec82a405b8256079a025c5550af900fe025803f00b60054932936f0c9a195432f80ef036a032c0e182ab292a0d0412a84ff208a3e1a0e1c05b26de3282065c6e50dce088415340a9a086417412281f4809700fc02d82b90aae055a01fc00500b6032c0ab80b3056206d402d854f0dca1b9c00a94950bd600fc054864d05d500fe2d8854f0e3e188c025803e8197016c15b81d300b606d40ac81c300024dbc1cb83c509f600540658f2c83a717440da41c380b606d40e184fe8007000c3ca41b580b6197c0da41c3855652520dac1b500b60aac002949526f20bd20dac0ef00b619742be40ef80b60adc0ab40cb8c9a1974188405b80b603bc0ab405b841a1a8c02d80cb05a200140da80ef24ca4dbc378815928ee09ac113844b0d824f440e193c70462098c79681fd03a509ae86c84ab08a20824183405b81de06d49b784030d4612ac02d420d8ba2032c00a83350e86374430741b585be032a077c0ef0de1055602c93b281df03cc2e88155000a03bc06581ed26de08340da8f2d05be485c12a83d6841b174c2e88155000a03bc06581ed26de0b7c121921704aa1fa4106415581e632d2077c0ef02ee05fc1cc815481df032c0f6801526de001416f80e901e603bc255825507ee1744106cf2d07ad032e378800501960e7c2e88005041a1bc406582a9292a4dbc33f939b1e5908360ab80cb81964994378807307320b8c10e904504b9032e10680150196026429840cb841a08cc14c8f93002a032a106d36f0de251dc2668001046a17447968f9881174dbc255405b84d6016c045820d20f909b609384e8843b0e6410e423581624c6210ec26d0a39031621780c483430874387870d04f5038605584aa81b7002c07040038002000a052c0a501b609bc16f80a4833b0664416882f0efa1dac0898169017d036e06d8bbb05ba029206dca4315820664052832103420c8c3e687d10efa1db43e380db06b62f3424e8235247a2f24052849d282a19c47048b1b033a2f5c5e783db14a508d652183d507922f2433882a081b7290c06d8ac08343029418582fd17ae2ed432a86c10b55036e05e8bd080fb01f40e740a597aa2b0452180a51792028c1e480db000202fc3b4877d14920b3c5d640db97aa290c0528bc907922b045dd8001064d02965ea823517aa0a245e8828f17a6068406d80a516cd06865218737281620d43e98a15248a2eea052cbd517a2290c1ba8347014a2eb42c381a10e6e2b04255888525262f32147c5e305122f445218bd5051e1d440e78b67014a2eb49a192130c660722147cbd51776290c1e9800114bd0a261449269051e2eea144c28924d22eea144c28906420a94150c2a117ad0a965ea8a43033e0c943e8936f1636290c000809503622b02147c30b06120a3a150cbbb17a6290c9a38e0900022c6c1508bce851f2f5c9b78b1a8513290c1478bbb01b62d9c14485f30b3e2f542c0812f1f41036e5ea8a4305aa2eb406d8ac0851f290c5ea816b158108d624b8ac08357066c07d834909021de43be88090f9a116c37b8328822f005411a40ab8e8a02ac00685d1002a0c4c30940ab8ce2003421c869f092a096c2538011002619340068439057600543a2850502e605d40bb80ab0596045c2e583930d121a5c31441178e8a07cc0d586ee8157118422e822d241a0a3c03f8459054a0e82025c1db01550036002804b0de20e6415f8745022e51dc119800d0165012e3a285010576012a172c1752825)) (q (ReplayFast.packedGroup 6 0xf540e5814704a61f445c4876d0f8e382440c8b9f16da12dc1bc83be823717fc1ea86b302d2046a0e5c1cb0b022ae40ae8ba3281620b43be81cd0b022e8c0e5856f0bfe02f20e6d26b059e2dca0e5cabb0b022af2087d353061a4dcc08741c58c8e08fa098c0850bc100860108085026106de2d89067043506367968030823f16d42dc811e83030964018408d87ee00ac900808d014d04be1cb83be8257415c0f283c081ef001405940ed8082148c914849081c3000401840cb8da612b426d40538a92013201ec05d00a500c60958f99006203b48b0942b016900c67cc80310406427a018c1ed0302457429c803120aa00d40769161016a10cc8ab80c722b6100c01e9159243a20cc877879b01961fec1ca9155095e12041f140b581c23c7405a40ed9f32001484f803d22b200c482a812b03da11f43cf8845084218dc78e915d0d060904335912a80630acc01840b5807a0c1a018c03d22b206048ae818d00621a0c0764031831a11c41cc818d01ee4484158916122b6060484f915d0a7206dc21a9157016a427c80f8031030204bc419915c836f063465a847081ef06342388181025e03dc84f915d01da14e4a14885b0f46514c0188399203d06360c0812f01ee0632097c1ed00e617f207bc03d22b20adc8b0841922b503b69be916081c300f422840518a8e0142041c69b01d60384273403d9f3204bc041818d010644ec01e9055080610a48b0869f094e00f482a8f1d010644ec209858522ad020e01e94330b4e04bc01e905500e6080c84f943322c211f43cd87a508fe438c041947f0472145c2a8914903aa09341344083825e00f40398203286603b48ad403d807a01b40b7807300ba020c0db909f007a006c07b803f22b607b489d83fb1566102c211800b22ae09fc8b041b7840e3754559408380ba01cc201843b2276020c1038ab2810701cc0f68082831b44ec002808283173c745fa41819e3a3e620b3c5690099058634f84390a51057e0a78f1d0ad21aa20aac4ef13fd053e5f182df0cd9050e0e4855c827f151c026413b89de431205ad42f016904d601c8648806f00dc01a8f688197032c80f412b80e63e6208cc51f0a2e0132082c7390e663292080d45b08f903b68ab9161213e00bc82a40d580364a12026c59d0016165a006c0f90a9603b431c81010b3e165c1c980d50ad2434c1dd804d001a3cb41cf41018c7203e42a5800b0392182c9578b35254a4b4c0e680b304660bc429940ed81f203b400585a081db167c07c80d5009a0dda06ac00b0da2152c2cb856b01f20ccc2b480d5071a03b41d0843f098503b600586d10a96165c07c83330ad2035400a86510baa00347968005073d03568fc8015004203b411980d50536083c10f84c30baa111400684a881f30e5407c810100160b7c08c4101a3160e54023854b082203d4900815f25b2005408040f9800a03e42a581050256002c16f94a6825715948c5854b073234b42ce85df0bca084c2048268820b04141cc800501f2462c26e812b0c261d3c204412b88e6167a082cf1d025604d47cc858d0ad2462c1cc800b0de20b6c7968109020904d6005854b05be165a095c00b231607fc00a82db2192498413185e106720562080c10107ed04662a586d12626165a082c407020a0f1c5838c3b194a33e4649410595c2308c6338cf918a503e68c580f901e60e640238075856601d417a40f983da2cd407c854b008e04141cc81ed166a3c7423a4105810a13ac03a81c5023d03e60f680470a96483c2ce92b50aca03e404284eb00ea39746e9812528060e3207ccf1d073211d207ac4110775039e35380e70392475a073c5e501cd03ae1f9800b02cd0396039855c81a7199c33d80f903960b12064c739092e044205ac40d1c1902765108aa314da28349548a8e80fb002c105407b853a08f203bc05f0169019e0ce84f880af0d7c21b405380ae0f0a00ec6110017081400e8cf50016000403d404fa45205549d980570139002e000859500fa019c02782550f6200743a7920b02ea16442c5800b002a08ac02981cf050e080409f83a4809f08142ca807d003a019c00581ff041233d435a80150972063403b804f0c0a032203bccf50d6a005425c818d068618140c54067840a1654005801d0b16164403e80670972034c12a87b104561d3c905817500ee11aa069c00b0b2a00742c5859100fa019c00a844b08860e6c3138287070e0d2c03bc5c117cd019e00a857d072a33d43e486b500ce09cc29383ed210e01dc0a140678f9215f467a86b5097200540c68135008e02141fc849100ce00ac21985230582042422a8470816f14fc23e86d30c3101f600e820500f901ee03d85950d6a007403ec00b07d101ee00e800b07d201f42c8800b00f600b41cd407b8b2a095403d858b0016007403e807708d2164400a824b01e64e3c1bb407782fa05d40c287af00ed01ee00e80d3020a4ecc0c28175016e01f42c8800b0b16005407293d9049601ec1bb40e5805a2fa2069c07d003a1644005801508d6119c125802d01a602141d140d3803a11ac2c8846701a6005438f870f0b16039431080f305150396005801d08ce1644016938b074902de383807d803a002c00a807d0086021c0e9807d010e00540218103003a002c05b834f09720cfc01540b780fa0e548248be680fb079c005807d03ee166a03ec01d0b22) (ReplayFast.packedGroup 6 0x2dfc55d8045171e2e9c01f8b1101ba28dc0cc8b7717c206fc958406380a62e9c55d8045171e2dfc01f8b110006123c39c80dd00020442029c2dd00062e9c01f8b11008a2e3c9348ba115761cdc964404581c20964022874500a62e5c24c850080a701140398abb035212040298003093e05c2029c05316fd0116934821316fe000c55d8045172e014e0008cf8808b2e9c02280d709322e748ef84d11621011600080731f3d007622e80d5286d0036002804500c61a9c00e8053087e4f1c0008579014e00341ce40538d4e019478e800101ee0e645fa405180a23c74353935f000a002c9a3805300ca04fc17184a90a6e055c0ac8563020e026c04c806880a30014022401d800a0074022c1c900a5007607385e50016001408c8045003a014412f812d00a501162f2800b0ea24f5c096857a803b039c08c85e5001600141bb80b301b604b400e804505e20a5c74c4051800200542bc8dd300c6029c0e480db00a20bc490881050465018e002805280a301440e4405380160ddc17a80c31cba039c9eb8053055603a40318c3481d30bd41bb80c31ba6014c17787c91cba12e40d985e5035e4f5c000803100164e7c9088177047601cc7c8830b061219d4003815280a70bd41bb80c31ba639742f280e70f92184c17b91d902fe4e3c908856b00a608ca061c2f5023e0462053c0a701861a74032818a81870aac00280a7056e030a066c119022e11da061d16b228644cc892905b04a20c52053c399014e00140e840a78d3a014c08b852102c2072486940938a461efa01ec43f05f200f2033c0150c5901962b4813e803b159c09f400781e6024c27e809300ee00540218103000e0adc07f8073012601dc00e80cd05a603e40328070803b03fc00e8077029a052c05391df002a010c074831707ee042a003c2b70126010c03b80150296053408685150a3e08dc08780c303e2001c0a6814b002a019c2c740c3830a033416980c300ca0a8c2c7410f802a010c081c10f002a0534081918e821b05340a580ff003a01dc8ef810d16d60ab411f8180821b01dc15b809302b605340a580ff002a0c5c05382c904c503fe16f8093800a007403b91df04aa026407491df002a052c0a68043000e06247ef8f2d012608c41cb84b4803b03fc00e410383e2001a07fc0770732013c0a1401d803a0adc0a5814d0306010c1548077002a0264298800705464d7400a80ff043a17242e7828281ff005408180ff05c612e416641039b1a03e40384077810201dc25380770d4a02040a68505094501de0408043002a043c07481030236013c934810d056600540a5814d0086029c0f883f7000e01dc1b8820b23162fd208dd269093a0aa400a814b029a0b8c19d8107054607c429841038086052c0868015029a12ac35286a72586026408180a7023643240c680b10a61046e10e8610821f0264081410d808600540a5814d0132040c18b80a682172dac0c6402b805607641c64105862e061a017c40d005d01be0be806e8043004401040fb8e7a0412041c439010500e601c8bb681af12640d040c18cae112a05ac5cb01ad01be0918120804b0054108402381463112001c003174649a4000802500062e8c01180ab0169008e5c08023174a000c5d1806f157a2ea48ef846f023628e2012c023174a0f5451c402380062e8c01193471625008e0998b8100020c2407d8003804613cc001864b17522c4c51c80c108f6487c0b281451055000e0118b131472025400084f3000605740128abc81771cfc96440039472008c58980950002065c279933b1712028c1e693710ece1dac3c3882f01762e7c2658509023a13e437e80030282042c55e40bb8ba21d0c9274023804602ec5c081a3000213cc51c85d7007e2ea418585c3021e29ec12b93a927d22e245c88b9f070a12fc1f582d8817702ec011c023174902ee05d810c821f04945bc8127060a4fa45cf40bb94721cec0008abd0176024401240bb947202ec26984c9172209b45cf40bb834a488418292c316f21c343754067854614c2011cabd0002008c0a381951702019c9348ba280cf124c0c94023957a28e4000810f14722af40cc8001162606545c08163172202ec0118ba307a613540334163957a06545c08a39000249a45d183d302c6197c5d44195962628e400080bd061203ee5d180fb0045064e51c81990002051c589809503621f440c98abf1701064e0a38a3903321d449348ba307a606740b184f91752132c2e8824e828f28e4087d34717460f4c0b1810d807e2ea207dccf508de126455e8001173203ec13840c187a628e2011cb131722008c26c84cf175203045cf402397222c4c55e874f004604745cf850124d211bc5c080c1100a2ea2011cb9116262af40118b9f24d22e040878ba9018317440f9402397222c4c55e80dd1472064c0608ba90ba206a40558b8100460e6c048837902821e14409884d0dea1312060cb9116262af406e8a3901822e04283846f012a0c3c086406f97522e045898ba500de051c000830d032a2e2470480c1173d06561e384ec81834d4c3e887c7061a06542688df7096e03042df837901220e820e5c3d5006101be5898b8117522e8c325830d00de2ae4950406f974a2c4c5c08ba9174601bc2fc826080df2e945898b8117522e8c55e864b061a065455c814700de14920a3cb1317522e0451c8ba5061a))) (q (q (ReplayFast.packedGroup 6 0x5c31481f30ab5005e01f832c8027005c21785490d3610740088045003e18a400994790749007e008804500160e841d28385070602ac7968274802f1a6c2a4841d0022002c21580450462005c2dd808f072249f49b3855a802f10bc2a4869b083a004402280170c5241ec35f9399073617841d040178022011400994790735004634d800d0b3d003e21e808b09cd000e00f801700062ba40088c25059e2fb40078017000600446128c8127c249a463d401f803e0b74612401f802e000c0088ae8802f0b7c0008016801f007c1708003150a003c283819102920b5c04c823e801f000c007807301a20b5c5f685a9014a017c07e401f95d2320493482db18f6034400182cf0b522fb406980a4802f0b6c6128a85033e32045fc87cd0efa2ba4008800314920b445f64011950a0a14008801f1692008c00b401f950a0a140cf936f19061ccc19487cd0fa21df43b691df08de044c0b480b9001202440f6807303ea2cd41d24017950a0a140cf80170ed61f3c55f4017950a00941428133033e0c8400a80170766029404f80a3188a2a741df85ef068e06ac636801f070e01fc3a28249016a1bc2012c2850021008e04a8a84803f309413383b31c12008a00bc0a10171004605e8c7a801f0b7400b4009801e009400f800b001200442024009803e009400585e5001e02bc9308009002a026c000802b0b262f7a007c399001d004600f80250016001400783fd055d003e004801f004a02bc2a88011001e28ec8fc4011804a007c05790c500123e4c012801f000a01f405785510016156416f800923f24d1c1c980f302f23d443d785750abe1efc3f04009804a174400f8025001202bc2818001004a002400f800b17bd0026012801f0016156410b80150aa20e64002802d0e9e070c1408009051a140405982f90436004400c922923f2096c03e842d23b618d2016c0050732009400f800b0ab20b7c2e4802d03fa0104036859300b218140498062805b00942e4801f0aa20b7c1c980050732002c2ac821700fa03c417480890aea012415b82a9005a06dc31a81db0755012616d80051e8a038411d80011eae3e7c0f681df035a485c21c842d0a82100c7d28fd303722c0a012c005000200c402480251e5a007c168805500a501260128f2d07260efc00f82d1009204ec10582af0c61015600f820904860e5c0aa40538092090c1058397077e51343184049800a007c16f801503fe151c029939f072e10fc0594025804a02ac024936f0c9a007c0228055056a015c1054025803e0124022854f0baa52a4869858305be16bc331805b004a477c24c8a95080900962a7801f21a61f14155802505b6011420d80571779016e024854f00b5012602485510156016e002839907b90126024806926de174c03b8671282605dc071801f00ce01ec3a286cf00ca005416f8005094e020402d807f25b602d4121820b216607aa040c005003e07b415e815f080a05ec111865908ba05b41fd919c80cf504c0bb867126de1d140eb818705be019c0de84a700fe0df203dc0011c2501de034936f003e082402b40698092007c86982df000a053c121839700f6477c98a8077094e1c3c386931100d2164c14981b480d3007c869814f00d200141058575080901ee00f90d3029e090c03490b306ae1012034d0d3029e01a498a8711000a007c1218397046a27fc1df82af077501a6869814f000a007c02b8405048604bc157405780ae007a032c2d1003d016e2a3827900ca121c3a282ca80930124002805a8093012403d85d50b5e0e742c190d301e602049c580692166100409c8357080d01ee109804921a604fc2a9805b00f60204027855c80f7084c02490d3027e090c00f406984260124869813f1c12035c034405b84260124869813f0896126402d8e0900d30d4c202405b889612643204057a4524ef41214049837a15cc35d80ab0092007c0af8242809302ac9b7832d0ce20204060401f803e012400080ab018604da024c0570092000400f874b00e6016c34a82290aa2097202dc501003d015e024859f0002015c1cc813680af01240398005000209742a887c50c0d0126002801f268e1d3c024812d042e4b3402d801921661eac0594049803e4d340bb8073000a172490880490436003406a4049803e4d340bb921102ea05cc3a78cf524d2173c2e4801500921a9c24f821d001201ec0e387aa80931224171401f81c2033406d8069000a02b4204823f07ce029c2e785c9042e007c11f807300ae07ec02481dd019d029e0568069081208fc06d8217000a01cc05382c7036e0352056c06901b617243d782e9015a02c406e817702fe173c00a80e506020544a16839c81cb001c0ac40dd800a000405993bd0bc22f7a06dc0691e5a09640e280cd80d20e4c000813680d3151c0068f2d029201a41c980cc81ab14b41cc80f0819b039400080c381860f640a4834a818701cc08a8bf48177152c0b340a787c21d2402b40998b52017e0f1805f025501a61ec80f480c748a4076841680a7121c03285dc808b002c34e80cc8007000c00080530d9e0b3c0314003808a000c00080530d9e0b74031d10500e63e42022cb7100a628dc55d8199008a2e3c396863b091e0a52029c05316fe2e9c01f8b11157601145c7806301762e82031c001174e018c32a803f162201145c781bd173a133c3a0837300a6) (ReplayFast.packedGroup 5 0x2a7a00fc035003e2f7a01ac031001200d40fa8021009b01347d04021892a008201ac01f007a002423a823100b20b7c05d401f8012114423a80350d4e007c08c818e801b0034123401f801a007a001c00d0005017600683f080b7003407d4059801a179a02bc00d090d01560068f2c80a7003457f4051801a2a8a024c00d160d01160068c3a804b00346514023801a3292010c0231f4201141ca8031000a002400985f51f4a3d947cf80251eae00840f6823f0c8e0142022c0090092004a011c39500620024009852302760144022836500450146006818d015600b6006802c809b0dbc7ce40499f4a1b4c7cf4045a2a61b4c8a64043801a052201ec00d0319009e06380268073001400080251ec900d600690ae804b002400381bb06ed004e7d180131e3a45c2009cfa3002600d4012915102de0d848a240359f4645a401a91450072148c8a840399f4645a478e836722e100d67d18f1d0071001e003804300e9004e7d1801322d23c748b880350a460d9c8a84035802645a478e917106da4512009cf1d00e607b482e9171000a42a401a945f22e200c400985230b4900e61b691708027451482e922722ea002c8b8836b00610036006801280570f5401c40158056017400a40398b021cd424b803910a221ac1db40398ede1e0c05f81692331006600c803c806f06640d84033800202a2016c02d15460f24632402d87aa0f1c53f4017826a00e400b4015802a0232015c0150ca1009602e93b2804745c48b986d322d500860808511016d007e9cf818c802700243084011800a0dda007c00f1e3a1a742a4804d0ad2002c038400f801e0014004837702620bd2007c0510d3a152402685650ad2148478e920f056e167c16d81591f260f042b6806f219200cc0c6400b8026020c008800b0856011434d854901d60464a53856b003e003c54e83a5073600841c8802302520992011c17f02ee49bc260400f8d36004400585490046003c44b80830856011401287e900560e92012c69b0022002c011800f112e29f4018400f801e008c008800b2191003e00f8011001600542a4869b023203ac009842b001e126434482e509cd003e00f80110016152434d94a7023203ac009808308560114012800f034e4c5438691f70432054a012c011008a020c1d2839b010e007c34d8119005a0e440f98011001600c4016802308de18dc2bc80df0d1600941e383c9013900b600880450016020c1d2869b085615243f4802b816227fc5fa402594c62ee460f82771591008e16d8010803f000401880eb0ace004c008800b08561a6c2a494a700f23cb200bc037208d004e217869b0a92107400880450026)) (q (ReplayFast.packedGroup 4 0x4c34682450b79008e84c909b214a009c85040178022001417a801701de003200bc0010212000400b4007800e0042010c00506ee4e3c17a400d8002003200ec0090022001401f90b313fe007200fc0c51781007600480010026006e7c882451ec9005e00a803f006200d41e983d50049005601f80010cb6005455281cb0045005600b9269000200fc00a8045005629c200ac01d003600fc32d805b0002005c0cd83290f9a218c0d3801f092e33e413e800d262a477ca528a9114b2164c38886370932041c0648015151203640208e12803f00740b58016803b00fc32d805b0002005c0cd83290f9a1df43e88051092e291401b80d90122055a00dc03f0cb6016c00b8001005a006c1938050803700b40cd8329092e0ee200bc001007e01240e58a10801b00345ef8009002e008400281f4802f00c4026800d8062016400b800d003d005e0048013001e15e4018805f08de00e400686a70086015c0f6802f17ea2ec47b2801703821e6c3d0879f0ff62094422801b003a2ad400183d505b62a1c53283fb005219e4345813d20a5006e02b8403093250d400d83fb228e100c27980132282032c060402f9f4a011ca1d842d1eae3d947cf802f1f35011e02385e880bf00c402cc45100be02ec228803100be0b7c02c405f86c63e7201ac05107a2) (q (ReplayFast.packedGroup 3 0xbd404280170006001c0058395087204c40ac803123be025c02a400b802e0004005800d001e289a006c00b000a0bd4008803b01de477c00c400b800a000c0038033002e0004217801b002a01cc0f681f88007005c008804b0002004c00685c30006005c00282f500220074005809b0036013c2c98019004a0184314401b8002004c002801a8017005c005800505ea00440008021065a03bc00f8024803b0004009800d0b86001417a8011003a0fa424684850916014c02e9269282a07a40778f90802b00040098005048a008a006c011000a0bd4006803b01de005400cc00100da00f400c85ef00d5009600280330002) (ReplayFast.packedGroup 0 0x2400280010022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29953 : (runProg 6 (evenMask 217) (s29953,get4 s29953 0) p29953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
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
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 19] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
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
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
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
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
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
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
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
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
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
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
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
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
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
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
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
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h4 h22 h36 h72 h76 h88 h90 h92 h94 h100 h102 h104 h110
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29953 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3704,Z6908,(R u1 Z4 1)⟩,⟨Z1006,(R (R Z4736 u72 72) u76 76),Z1006,Z1006⟩,⟨Z2135,Z5662,Z2135,Z2135⟩,⟨Z2882,Z6331,Z2882,Z2882⟩⟩,⟨⟨(R u65 Z221 65),Z3882,(R Z7177 u94 94),(R u65 Z221 65)⟩,⟨(R u22 Z1197 22),(R Z4884 u72 72),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u36 Z2251 36),Z5850,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3073,(R Z6523 u94 94),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z551 79),Z4158,(R (R Z7407 u88 88) u110 110),(R u79 Z551 79)⟩,⟨Z1504,(R Z5052 u76 76),Z1504,Z1504⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6046 u88 88),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u63 Z3238 63),Z6656,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4532,(R Z7694 u94 94),(R u79 Z749 79)⟩,⟨(R Z1896 u38 38),Z5266,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u36 Z2664 36),Z6172,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3437,(R Z6776 u4 4),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3745,(R Z6953 u88 88),(R u65 Z28 65)⟩,⟨Z1075,(R Z4765 u72 72),Z1075,Z1075⟩,⟨Z2152,Z5730,Z2152,Z2152⟩,⟨(R u49 Z2932 49),(R Z6364 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4002 u72 72),(R Z7209 u88 88),(R u15 Z308 15)⟩,⟨Z1274,(R Z4901 u72 72),Z1274,Z1274⟩,⟨(R Z2289 u100 100),Z5869,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3114,Z6552,Z3114,Z3114⟩⟩,⟨⟨(R u79 Z645 79),Z4241,(R (R Z7494 u88 88) u104 104),(R u79 Z645 79)⟩,⟨Z1606,Z5127,Z1606,Z1606⟩,⟨(R u113 Z2531 113),Z6082,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3258 127),Z6683,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4628,(R (R Z7750 u104 104) u110 110),(R u15 Z767 15)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5307,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R Z2699 u100 100),Z6202,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3495,(R (R Z6803 u4 4) u88 88),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3813,Z7034,(R u65 Z65 65)⟩,⟨(R u22 Z1092 22),(R Z4805 u72 72),(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R Z2183 u110 110),Z5818,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z2989 u26 26),(R Z6394 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R Z379 u4 4),(R Z4056 u76 76),Z7255,(R Z379 u4 4)⟩,⟨Z1356,(R Z4959 u76 76),Z1356,Z1356⟩,⟨(R Z2344 u110 110),(R Z5963 u4 4),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u127 Z3154 127),Z6583,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,Z4366,(R (R Z7527 u88 88) u110 110),Z693⟩,⟨(R u102 Z1755 102),Z5170,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2549 49),Z6110,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3291 127),Z6711,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z888 u26 26),Z4668,(R Z7824 u104 104),(R Z888 u26 26)⟩,⟨(R Z2028 u104 104),Z5460,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u22 Z2762 22),Z6226,(R u22 Z2762 22),(R u22 Z2762 22)⟩,⟨Z3591,(R Z6839 u4 4),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3859,(R Z7118 u94 94),(R u65 Z127 65)⟩,⟨(R Z1179 u88 88),(R Z4848 u72 72),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2223,Z5834,Z2223,Z2223⟩,⟨(R u90 Z3011 90),Z6440,(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R Z482 u26 26),(R Z4108 u76 76),(R (R Z7309 u88 88) u94 94),(R Z482 u26 26)⟩,⟨(R u92 Z1438 92),(R Z5035 u76 76),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨Z2401,(R (R Z6015 u4 4) u110 110),Z2401,Z2401⟩,⟨Z3201,(R Z6616 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z730 15),Z4482,(R (R Z7551 u88 88) u104 104),(R u15 Z730 15)⟩,⟨(R u36 Z1821 36),Z5210,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2598 49),(R Z6144 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3327,(R Z6748 u4 4),Z3327,Z3327⟩⟩,⟨⟨Z962,Z4701,Z962,Z962⟩,⟨Z2104,Z5505,Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z6276,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3654,(R (R Z6866 u4 4) u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,Z6914,(R u1 Z15 1)⟩,⟨(R u92 Z1016 92),(R (R Z4744 u72 72) u76 76),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2139,Z5692,Z2139,Z2139⟩,⟨Z2886,Z6338,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z232 65),Z3915,(R Z7188 u88 88),(R u65 Z232 65)⟩,⟨Z1201,(R Z4888 u72 72),Z1201,Z1201⟩,⟨Z2255,Z5855,Z2255,Z2255⟩,⟨(R Z3094 u28 28),(R Z6528 u94 94),(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨(R Z562 u76 76),Z4172,(R Z7435 u94 94),(R Z562 u76 76)⟩,⟨(R u22 Z1514 22),(R Z5056 u76 76),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2509 49),(R Z6059 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3244 63),Z6664,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4540,(R (R Z7708 u94 94) u110 110),(R u79 Z753 79)⟩,⟨(R u102 Z1901 102),Z5290,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2678,(R Z6178 u88 88),Z2678,Z2678⟩,⟨Z3454,(R (R Z6786 u4 4) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z6957 u88 88),(R u65 Z32 65)⟩,⟨(R u22 Z1080 22),(R Z4772 u72 72),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨Z2156,Z5739,Z2156,Z2156⟩,⟨(R u113 Z2947 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4018 u72 72),(R Z7213 u88 88),(R u15 Z320 15)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z4914 u76 76),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R (R Z2293 u76 76) u100 100),Z5895,(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3118,Z6560,Z3118,Z3118⟩⟩,⟨⟨(R u79 Z656 79),Z4318,(R (R Z7514 u88 88) u94 94),(R u79 Z656 79)⟩,⟨(R Z1631 u28 28),Z5135,(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2535 113),(R Z6088 u110 110),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3262 127),Z6688,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z794 79),Z4636,Z7760,(R u79 Z794 79)⟩,⟨Z1983,Z5312,Z1983,Z1983⟩,⟨(R u49 Z2719 49),Z6210,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3527,(R (R Z6811 u4 4) u104 104),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3828,(R Z7057 u94 94),(R u65 Z69 65)⟩,⟨(R u22 Z1096 22),(R Z4809 u72 72),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2187 u110 110),Z5822,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u90 Z2995 90),(R Z6399 u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4074 u76 76),Z7270,(R u1 Z423 1)⟩,⟨(R u92 Z1375 92),(R Z5004 u76 76),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2351,(R Z5991 u4 4),Z2351,Z2351⟩,⟨(R u127 Z3165 127),Z6591,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,Z4438,(R (R Z7532 u88 88) u104 104),Z697⟩,⟨(R u36 Z1770 36),Z5175,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2569 113),(R Z6116 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3295 127),(R Z6716 u4 4),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z917,Z4680,(R Z7843 u110 110),Z917⟩,⟨(R u36 Z2037 36),Z5481,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨(R u102 Z2782 102),Z6231,(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3614,(R (R Z6844 u4 4) u110 110),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z139,Z3863,(R Z7122 u94 94),Z139⟩,⟨(R u22 Z1184 22),(R Z4854 u72 72),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2238,Z5838,Z2238,Z2238⟩,⟨(R u63 Z3037 63),(R Z6494 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4116 u76 76),(R Z7343 u94 94),(R u90 Z491 90)⟩,⟨Z1464,(R Z5039 u76 76),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6023 u4 4),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3224 u110 110),Z6624,(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z735 15),Z4492,(R Z7559 u88 88),(R u15 Z735 15)⟩,⟨(R u36 Z1829 36),Z5218,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u113 Z2623 113),Z6150,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3394,(R Z6754 u4 4),Z3394,Z3394⟩⟩,⟨⟨Z967,Z4710,Z967,Z967⟩,⟨Z2109,Z5606,Z2109,Z2109⟩,⟨(R u127 Z2847 127),Z6288,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3666,(R Z6871 u4 4),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R Z6935 u94 94),(R u65 Z20 65)⟩,⟨(R u22 Z1031 22),(R (R Z4750 u72 72) u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨Z2144,Z5700,Z2144,Z2144⟩,⟨(R (R Z2908 u88 88) u104 104),Z6344,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨Z247,(R Z3980 u72 72),Z7197,Z247⟩,⟨Z1248,(R Z4893 u72 72),Z1248,Z1248⟩,⟨(R u36 Z2259 36),Z5859,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3105,Z6536,Z3105,Z3105⟩⟩,⟨⟨(R (R Z589 u4 4) u28 28),Z4184,(R Z7442 u94 94),(R (R Z589 u4 4) u28 28)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5070,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z6067,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3250 127),Z6671,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4544,(R (R Z7719 u94 94) u110 110),(R u15 Z759 15)⟩,⟨Z1923,Z5296,Z1923,Z1923⟩,⟨Z2686,(R Z6190 u94 94),Z2686,Z2686⟩,⟨Z3460,(R (R (R Z6795 u4 4) u88 88) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R (R Z6985 u94 94) u104 104),(R u1 Z41 1)⟩,⟨(R u22 Z1084 22),(R Z4778 u72 72),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2166,Z5746,Z2166,Z2166⟩,⟨(R u113 Z2956 113),(R Z6380 u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4034 u72 72),(R (R Z7241 u94 94) u104 104),(R u79 Z344 79)⟩,⟨(R u90 Z1324 90),(R Z4920 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2303,Z5935,Z2303,Z2303⟩,⟨(R u63 Z3127 63),Z6566,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4344,(R (R (R Z7518 u88 88) u94 94) u110 110),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5144,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z6095,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),(R Z6696 u110 110),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4648,(R Z7777 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2001,Z5440,Z2001,Z2001⟩,⟨(R u113 Z2733 113),Z6215,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,(R Z6816 u4 4),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z88,Z3832,(R (R Z7084 u88 88) u94 94),Z88⟩,⟨Z1153,(R Z4826 u72 72),Z1153,Z1153⟩,⟨Z2192,Z5826,Z2192,Z2192⟩,⟨Z3002,Z6412,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),(R Z4090 u76 76),Z7284,(R u65 Z440 65)⟩,⟨(R u92 (R u90 Z1422 90) 92),(R Z5010 u76 76),(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨Z2358,(R Z5999 u4 4),Z2358,Z2358⟩,⟨Z3183,Z6599,Z3183,Z3183⟩⟩,⟨⟨(R Z719 u110 110),Z4454,(R Z7537 u88 88),(R Z719 u110 110)⟩,⟨Z1810,Z5179,Z1810,Z1810⟩,⟨(R u113 Z2573 113),(R Z6128 u94 94),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3299 127),(R Z6726 u4 4),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z934,Z4691,Z7852,Z934⟩,⟨(R u36 Z2047 36),Z5490,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u102 Z2793 102),(R Z6240 u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R (R Z6849 u4 4) u104 104),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3873,Z7132,(R (R Z191 u76 76) u100 100)⟩,⟨Z1188,(R Z4858 u72 72),Z1188,Z1188⟩,⟨Z2243,Z5842,Z2243,Z2243⟩,⟨(R u127 Z3051 127),(R Z6504 u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z503,Z4130,(R Z7381 u104 104),Z503⟩,⟨Z1491,(R Z5043 u76 76),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6030,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3228 u94 94) u110 110),(R Z6632 u104 104),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z741 15),Z4502,(R Z7564 u88 88),(R u15 Z741 15)⟩,⟨(R u36 Z1839 36),Z5244,(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u113 Z2634 113),(R Z6156 u110 110),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3412,(R Z6761 u4 4),Z3412,Z3412⟩⟩,⟨⟨Z974,Z4718,Z974,Z974⟩,⟨Z2115,Z5643,Z2115,Z2115⟩,⟨Z2855,Z6310,Z2855,Z2855⟩,⟨Z3684,(R (R Z6880 u4 4) u110 110),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R (R Z6948 u88 88) u94 94),(R u65 Z24 65)⟩,⟨(R Z1070 u86 86),(R Z4757 u72 72),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2148,Z5726,Z2148,Z2148⟩,⟨Z2912,(R (R Z6358 u88 88) u94 94),Z2912,Z2912⟩⟩,⟨⟨(R u102 Z282 102),(R Z3990 u72 72),(R (R Z7204 u88 88) u94 94),(R u102 Z282 102)⟩,⟨(R u90 Z1264 90),(R Z4897 u72 72),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2269,Z5865,Z2269,Z2269⟩,⟨(R u92 Z3110 92),Z6546,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u15 Z619 15),Z4202,(R Z7484 u110 110),(R u15 Z619 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5091,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2527 113),(R Z6076 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3254 127),(R Z6676 u110 110),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4552,(R Z7732 u94 94),(R u15 Z763 15)⟩,⟨(R u102 Z1969 102),Z5301,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2695,Z6196,Z2695,Z2695⟩,⟨Z3467,(R (R (R Z6799 u4 4) u88 88) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3771,(R Z6989 u94 94),(R u1 Z45 1)⟩,⟨(R u22 Z1088 22),(R Z4782 u72 72),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨Z2176,Z5750,Z2176,Z2176⟩,⟨Z2976,(R (R Z6386 u88 88) u110 110),Z2976,Z2976⟩⟩,⟨⟨(R Z374 u4 4),(R Z4042 u72 72),(R Z7245 u94 94),(R Z374 u4 4)⟩,⟨(R u90 Z1334 90),(R Z4933 u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2338,(R Z5958 u4 4),Z2338,Z2338⟩,⟨(R u63 Z3140 63),Z6572,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z688,Z4356,(R Z7522 u88 88),Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5166,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),Z6100,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u63 Z3271 63),Z6704,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4660,(R Z7793 u110 110),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2022,Z5456,Z2022,Z2022⟩,⟨(R u113 Z2744 113),(R Z6220 u110 110),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,(R (R (R Z6832 u4 4) u94 94) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3848,(R (R Z7091 u88 88) u110 110),(R u65 Z116 65)⟩,⟨Z1168,(R Z4837 u72 72),Z1168,Z1168⟩,⟨Z2212,Z5830,Z2212,Z2212⟩,⟨(R u90 Z3007 90),Z6431,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z459,(R Z4100 u76 76),Z7292,Z459⟩,⟨(R u92 Z1429 92),(R Z5031 u76 76),(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨Z2367,(R Z6007 u4 4),Z2367,Z2367⟩,⟨Z3197,Z6608,Z3197,Z3197⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4466,(R (R Z7547 u88 88) u104 104),(R (R Z723 u94 94) u110 110)⟩,⟨(R Z1815 u100 100),Z5186,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2577 113),Z6136,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3323,(R Z6738 u4 4),Z3323,Z3323⟩⟩,⟨⟨Z949,Z4697,Z949,Z949⟩,⟨(R Z2054 u38 38),Z5495,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 Z2814 63),Z6260,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3635,(R Z6854 u4 4),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3878,(R Z7156 u104 104),(R u1 Z201 1)⟩,⟨(R u22 Z1193 22),(R Z4879 u72 72),(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨(R u36 Z2247 36),Z5846,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u127 Z3062 127),(R Z6515 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4142,(R Z7403 u88 88),(R u15 Z518 15)⟩,⟨(R Z1497 u94 94),(R Z5048 u76 76),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2476,Z6040,Z2476,Z2476⟩,⟨(R u63 Z3234 63),(R Z6648 u104 104),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4510,(R (R Z7581 u94 94) u104 104),(R u79 Z745 79)⟩,⟨Z1871,Z5256,Z1871,Z1871⟩,⟨Z2647,Z6164,Z2647,Z2647⟩,⟨Z3432,(R Z6766 u4 4),Z3432,Z3432⟩⟩,⟨⟨Z999,Z4730,Z999,Z999⟩,⟨Z2130,Z5656,Z2130,Z2130⟩,⟨Z2875,Z6316,Z2875,Z2875⟩,⟨Z3692,Z6902,Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3706,(R Z6910 u104 104),(R u1 Z5 1)⟩,⟨(R u92 Z1010 92),(R (R Z4738 u72 72) u76 76),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2136,Z5683,Z2136,Z2136⟩,⟨Z2883,(R Z6334 u110 110),Z2883,Z2883⟩⟩,⟨⟨(R u65 Z225 65),Z3883,(R Z7181 u104 104),(R u65 Z225 65)⟩,⟨(R u22 Z1198 22),(R Z4885 u72 72),(R u22 Z1198 22),(R u22 Z1198 22)⟩,⟨Z2252,Z5851,Z2252,Z2252⟩,⟨Z3085,(R Z6524 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u79 Z555 79),Z4160,(R Z7409 u88 88),(R u79 Z555 79)⟩,⟨(R u22 Z1508 22),(R Z5053 u76 76),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6048 u88 88),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u63 Z3239 63),(R Z6659 u110 110),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4534,(R Z7695 u94 94),(R u79 Z750 79)⟩,⟨Z1897,Z5267,Z1897,Z1897⟩,⟨Z2665,Z6174,Z2665,Z2665⟩,⟨Z3439,(R (R Z6779 u4 4) u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3746,(R Z6954 u88 88),(R u65 Z29 65)⟩,⟨(R u22 Z1077 22),(R Z4767 u72 72),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨Z2153,Z5731,Z2153,Z2153⟩,⟨(R u113 Z2940 113),(R Z6366 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4003 u72 72),(R Z7210 u88 88),(R u15 Z309 15)⟩,⟨Z1280,(R Z4902 u72 72),Z1280,Z1280⟩,⟨(R (R Z2290 u76 76) u100 100),Z5870,(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨(R u92 Z3115 92),(R Z6555 u110 110),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u79 Z646 79),Z4242,(R Z7496 u88 88),(R u79 Z646 79)⟩,⟨(R Z1627 u28 28),Z5130,(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2532 113),Z6083,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3259 127),Z6684,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4630,(R Z7752 u104 104),(R u15 Z768 15)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5308,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2700,Z6204,Z2700,Z2700⟩,⟨Z3496,(R (R Z6804 u4 4) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3814,(R Z7039 u88 88),(R u65 Z66 65)⟩,⟨(R u22 Z1093 22),(R Z4806 u72 72),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2184 u110 110),Z5819,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z2990 u26 26),(R Z6395 u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z406,(R Z4064 u76 76),Z7256,Z406⟩,⟨(R Z1364 u28 28),(R Z4963 u76 76),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2345 u110 110),(R Z5964 u4 4),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3162 127),Z6584,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,Z4422,(R Z7528 u88 88),Z694⟩,⟨(R u102 Z1756 102),Z5171,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2550 49),Z6112,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3292 127),Z6712,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u90 Z904 90),Z4672,(R Z7826 u104 104),(R u90 Z904 90)⟩,⟨Z2029,Z5461,Z2029,Z2029⟩,⟨(R u22 Z2768 22),Z6227,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3595,(R (R Z6841 u4 4) u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3860,(R Z7119 u94 94),(R u65 Z128 65)⟩,⟨(R Z1180 u88 88),(R Z4851 u72 72),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2229,Z5835,Z2229,Z2229⟩,⟨Z3012,Z6444,Z3012,Z3012⟩⟩,⟨⟨(R Z483 u26 26),(R Z4110 u76 76),(R (R Z7313 u88 88) u104 104),(R Z483 u26 26)⟩,⟨(R u92 (R Z1445 u76 76) 92),(R Z5036 u76 76),(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6016 u4 4) u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3203,Z6619,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z731 15),Z4486,(R (R Z7553 u88 88) u110 110),(R u15 Z731 15)⟩,⟨(R u36 Z1823 36),Z5211,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u49 Z2610 49),Z6146,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3378,(R Z6749 u4 4),Z3378,Z3378⟩⟩,⟨⟨Z964,Z4703,Z964,Z964⟩,⟨Z2105,Z5506,Z2105,Z2105⟩,⟨(R u127 Z2840 127),(R Z6280 u110 110),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3656,(R (R Z6867 u4 4) u104 104),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,Z6915,(R u1 Z16 1)⟩,⟨(R Z1019 u88 88),(R (R Z4746 u72 72) u76 76),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2141,Z5693,Z2141,Z2141⟩,⟨Z2896,Z6339,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z3974 u72 72) u76 76),(R Z7191 u94 94),(R u65 Z237 65)⟩,⟨Z1202,(R Z4889 u72 72),Z1202,Z1202⟩,⟨(R u36 Z2256 36),Z5856,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R Z3095 u28 28),(R Z6531 u94 94),(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z569,Z4174,(R (R Z7437 u94 94) u104 104),Z569⟩,⟨(R u22 Z1515 22),Z5058,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2511 49),Z6062,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6667,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4541,(R (R Z7715 u94 94) u104 104),(R u79 Z754 79)⟩,⟨(R u102 Z1905 102),Z5293,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2680,(R Z6180 u88 88),Z2680,Z2680⟩,⟨Z3455,(R Z6790 u4 4),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,(R Z6982 u94 94),(R u65 Z34 65)⟩,⟨(R u22 Z1081 22),(R Z4773 u72 72),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2159,Z5740,Z2159,Z2159⟩,⟨(R u113 Z2952 113),(R (R Z6375 u88 88) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4024 u72 72),(R Z7238 u94 94),(R u79 Z340 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z4915 u76 76),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R (R Z2294 u76 76) u100 100),Z5903,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3124,Z6562,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z657 79),Z4322,(R (R (R Z7515 u88 88) u94 94) u104 104),(R u79 Z657 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5136,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u113 Z2536 113),Z6091,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3263 127),(R Z6691 u110 110),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z4638,Z7762,(R (R Z810 u72 72) u76 76)⟩,⟨Z1987,Z5432,Z1987,Z1987⟩,⟨(R u113 Z2727 113),Z6211,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3531,(R Z6812 u4 4),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3829,(R Z7068 u88 88),(R u65 Z70 65)⟩,⟨(R u22 Z1100 22),(R Z4810 u72 72),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R Z2188 u110 110),Z5823,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z2997,(R Z6400 u88 88),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z426 1),(R Z4076 u76 76),(R Z7273 u104 104),(R u1 Z426 1)⟩,⟨(R u92 Z1376 92),(R Z5007 u76 76),(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2352,(R Z5992 u4 4),Z2352,Z2352⟩,⟨(R u127 Z3166 127),Z6592,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z702,Z4444,(R Z7534 u88 88),Z702⟩,⟨(R u36 Z1772 36),Z5176,(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u113 Z2570 113),Z6120,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3296 127),(R (R Z6717 u4 4) u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z922,Z4682,(R Z7845 u110 110),Z922⟩,⟨Z2038,Z5484,Z2038,Z2038⟩,⟨(R u102 Z2787 102),Z6232,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3615,(R Z6845 u4 4),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u76 76),Z3864,(R (R Z7124 u94 94) u110 110),(R (R Z188 u72 72) u76 76)⟩,⟨(R u22 Z1185 22),(R Z4855 u72 72),(R u22 Z1185 22),(R u22 Z1185 22)⟩,⟨Z2240,Z5839,Z2240,Z2240⟩,⟨(R u127 Z3045 127),(R Z6495 u94 94),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z492,(R Z4118 u76 76),(R (R Z7346 u94 94) u104 104),Z492⟩,⟨Z1465,(R Z5040 u76 76),Z1465,Z1465⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6024 u4 4),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R Z3225 u94 94),Z6627,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u15 Z736 15),Z4494,(R (R Z7561 u88 88) u110 110),(R u15 Z736 15)⟩,⟨(R u36 Z1830 36),Z5219,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u113 Z2624 113),Z6151,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3395,(R Z6755 u4 4),Z3395,Z3395⟩⟩,⟨⟨Z969,Z4712,Z969,Z969⟩,⟨Z2110,Z5607,Z2110,Z2110⟩,⟨(R u127 Z2849 127),Z6292,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3668,(R Z6873 u4 4),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R Z6939 u104 104),(R u65 Z21 65)⟩,⟨(R u22 Z1032 22),(R Z4751 u72 72),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z2145,Z5701,Z2145,Z2145⟩,⟨(R (R Z2909 u88 88) u104 104),Z6346,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u22 Z259 22),(R Z3981 u72 72),(R Z7198 u110 110),(R u22 Z259 22)⟩,⟨(R Z1259 u26 26),(R Z4894 u72 72),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u36 Z2260 36),Z5861,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u92 Z3106 92),Z6539,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R (R Z590 u4 4) u28 28),Z4186,Z7451,(R (R Z590 u4 4) u28 28)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5071,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2524 49),Z6068,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3251 127),Z6672,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4546,(R (R Z7728 u94 94) u110 110),(R u15 Z760 15)⟩,⟨(R u102 Z1956 102),Z5298,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2688,(R Z6191 u94 94),Z2688,Z2688⟩,⟨Z3463,(R (R Z6796 u4 4) u88 88),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z6986 u94 94),(R u1 Z42 1)⟩,⟨(R u22 Z1085 22),(R Z4779 u72 72),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2170,Z5747,Z2170,Z2170⟩,⟨(R u113 Z2958 113),(R Z6382 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4036 u72 72),(R Z7242 u94 94),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z4922 u76 76),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨Z2304,(R Z5939 u110 110),Z2304,Z2304⟩,⟨(R u63 Z3128 63),Z6567,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4350,(R (R Z7519 u88 88) u94 94),Z671⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5145,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,Z6096,Z2541,Z2541⟩,⟨(R u63 Z3268 63),(R Z6699 u110 110),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4652,(R Z7783 u110 110),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2002,Z5443,Z2002,Z2002⟩,⟨(R u113 Z2738 113),Z6216,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3553,(R Z6817 u4 4),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3842,(R Z7085 u88 88),(R u1 Z100 1)⟩,⟨Z1154,(R Z4827 u72 72),Z1154,Z1154⟩,⟨Z2203,Z5827,Z2203,Z2203⟩,⟨Z3003,Z6416,Z3003,Z3003⟩⟩,⟨⟨(R u65 Z441 65),(R Z4092 u76 76),Z7285,(R u65 Z441 65)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5011 u76 76),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2360,(R Z6000 u4 4),Z2360,Z2360⟩,⟨Z3194,Z6600,Z3194,Z3194⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4456,(R Z7538 u88 88),(R (R Z720 u94 94) u110 110)⟩,⟨(R Z1812 u100 100),Z5182,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2574 113),Z6130,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3300 127),(R Z6729 u4 4),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z935,Z4692,Z935,Z935⟩,⟨(R u36 Z2048 36),Z5491,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u102 Z2796 102),Z6244,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3619,(R Z6850 u4 4),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u100 100),Z3874,(R Z7133 u110 110),(R (R (R Z192 u72 72) u76 76) u100 100)⟩,⟨Z1190,(R Z4876 u72 72),Z1190,Z1190⟩,⟨(R u36 Z2244 36),Z5843,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R u127 Z3056 127),(R (R Z6508 u94 94) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4132,Z7389,(R u90 Z504 90)⟩,⟨(R Z1494 u94 94),(R Z5045 u76 76),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2454,Z6032,Z2454,Z2454⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z6636 u104 104),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u79 Z742 79),Z4504,(R Z7565 u88 88),(R u79 Z742 79)⟩,⟨(R u36 (R Z1842 u4 4) 36),Z5245,(R u36 (R Z1842 u4 4) 36),(R u36 (R Z1842 u4 4) 36)⟩,⟨(R u113 Z2635 113),Z6159,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3417,(R Z6762 u4 4),Z3417,Z3417⟩⟩,⟨⟨Z977,Z4719,Z977,Z977⟩,⟨Z2116,Z5645,Z2116,Z2116⟩,⟨Z2859,Z6311,Z2859,Z2859⟩,⟨Z3686,(R Z6881 u4 4),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,(R Z6949 u88 88),(R u65 Z25 65)⟩,⟨(R Z1071 u86 86),(R Z4760 u72 72),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2149,Z5727,Z2149,Z2149⟩,⟨(R u49 Z2920 49),(R (R Z6360 u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u102 Z291 102),(R Z3992 u72 72),(R Z7205 u88 88),(R u102 Z291 102)⟩,⟨(R u90 Z1267 90),(R Z4898 u72 72),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2271,Z5866,Z2271,Z2271⟩,⟨Z3111,Z6547,Z3111,Z3111⟩⟩,⟨⟨(R u15 Z621 15),Z4206,Z7486,(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5095,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6078,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3255 127),Z6679,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4622,Z7736,(R u15 Z764 15)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5303,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R Z2696 u100 100),Z6198,(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3488,(R (R Z6800 u4 4) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3773,(R Z6990 u94 94),(R u65 Z62 65)⟩,⟨(R u22 Z1089 22),(R Z4783 u72 72),(R u22 Z1089 22),(R u22 Z1089 22)⟩,⟨Z2177,Z5751,Z2177,Z2177⟩,⟨Z2977,(R (R Z6387 u88 88) u110 110),Z2977,Z2977⟩⟩,⟨⟨(R Z375 u4 4),(R Z4046 u72 72),(R Z7246 u94 94),(R Z375 u4 4)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z4934 u76 76),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2340,(R Z5959 u4 4),Z2340,Z2340⟩,⟨(R u127 Z3151 127),(R Z6576 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z689,Z4358,(R (R Z7524 u88 88) u104 104),Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5167,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6102,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u63 Z3272 63),Z6706,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z864,Z4662,Z7794,Z864⟩,⟨(R Z2024 u104 104),Z5457,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2745 113),Z6222,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R (R (R Z6835 u4 4) u94 94) u110 110),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3849,(R Z7092 u88 88),(R u65 Z117 65)⟩,⟨Z1171,(R Z4838 u72 72),Z1171,Z1171⟩,⟨Z2214,Z5831,Z2214,Z2214⟩,⟨Z3008,Z6432,Z3008,Z3008⟩⟩,⟨⟨Z460,(R Z4102 u76 76),(R Z7293 u88 88),Z460⟩,⟨(R u92 (R u90 Z1431 90) 92),(R Z5032 u76 76),(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R Z2369 u38 38),(R Z6008 u4 4),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3198,Z6611,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),Z4468,(R (R (R Z7548 u88 88) u104 104) u110 110),(R u15 Z726 15)⟩,⟨Z1817,Z5187,Z1817,Z1817⟩,⟨Z2593,Z6139,Z2593,Z2593⟩,⟨Z3324,(R (R Z6741 u4 4) u104 104),Z3324,Z3324⟩⟩,⟨⟨Z950,Z4698,Z950,Z950⟩,⟨Z2083,Z5499,Z2083,Z2083⟩,⟨(R u63 Z2815 63),Z6264,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3637,(R (R Z6856 u4 4) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3879,(R Z7159 u110 110),(R u1 Z206 1)⟩,⟨(R u22 Z1194 22),(R Z4880 u72 72),(R u22 Z1194 22),(R u22 Z1194 22)⟩,⟨Z2248,Z5847,Z2248,Z2248⟩,⟨(R u127 Z3063 127),(R Z6516 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4144,(R (R Z7404 u88 88) u104 104),(R u15 Z519 15)⟩,⟨Z1499,(R Z5049 u76 76),Z1499,Z1499⟩,⟨Z2477,Z6042,Z2477,Z2477⟩,⟨(R u63 Z3235 63),(R Z6652 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4524,(R Z7585 u94 94),(R u79 Z746 79)⟩,⟨Z1885,Z5260,Z1885,Z1885⟩,⟨(R u36 Z2655 36),Z6166,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3433,(R (R Z6768 u4 4) u94 94),Z3433,Z3433⟩⟩,⟨⟨Z1000,Z4732,Z1000,Z1000⟩,⟨Z2131,Z5659,Z2131,Z2131⟩,⟨Z2878,Z6320,Z2878,Z2878⟩,⟨Z3697,(R Z6903 u88 88),Z3697,Z3697⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3708,Z6912,(R u1 Z7 1)⟩,⟨(R u92 Z1011 92),(R (R Z4740 u72 72) u76 76),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2137,Z5688,Z2137,Z2137⟩,⟨Z2884,(R Z6335 u110 110),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z226 65),Z3885,Z7183,(R u65 Z226 65)⟩,⟨Z1199,(R Z4886 u72 72),Z1199,Z1199⟩,⟨(R u36 Z2253 36),Z5853,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3092,(R Z6526 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u79 Z556 79),Z4164,Z7421,(R u79 Z556 79)⟩,⟨(R u22 Z1509 22),(R Z5054 u76 76),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6052,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u63 Z3241 63),(R Z6660 u110 110),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4536,(R Z7696 u94 94),(R u79 Z751 79)⟩,⟨(R u102 Z1899 102),Z5287,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u36 Z2666 36),Z6175,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3451,(R (R Z6782 u4 4) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3747,(R (R Z6955 u88 88) u110 110),(R u65 Z30 65)⟩,⟨(R u22 Z1078 22),(R Z4769 u72 72),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨Z2154,Z5735,Z2154,Z2154⟩,⟨(R u113 Z2943 113),(R Z6368 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4006 u72 72),(R (R Z7211 u88 88) u110 110),(R u15 Z315 15)⟩,⟨Z1287,(R Z4903 u72 72),Z1287,Z1287⟩,⟨(R Z2291 u76 76),Z5872,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R u92 Z3116 92),(R Z6556 u110 110),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u79 Z647 79),Z4243,(R Z7498 u88 88),(R u79 Z647 79)⟩,⟨(R Z1629 u28 28),Z5131,(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2533 113),Z6084,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3260 127),Z6686,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4632,(R Z7755 u110 110),(R u79 Z787 79)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5310,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u49 Z2706 49),(R Z6206 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3498,(R (R Z6805 u4 4) u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7042 u94 94),(R u65 Z67 65)⟩,⟨(R u22 Z1094 22),(R Z4807 u72 72),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2185 u110 110),Z5820,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R Z2991 u26 26),(R Z6396 u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4070 u76 76),(R Z7258 u104 104),(R u1 Z414 1)⟩,⟨(R Z1366 u28 28),(R Z4980 u76 76),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2347,(R Z5968 u4 4),Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R Z6587 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,Z4426,(R Z7529 u88 88),Z695⟩,⟨(R Z1762 u100 100),Z5173,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2551 49),(R Z6114 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3293 127),(R Z6713 u4 4),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u90 Z905 90),Z4676,(R Z7832 u104 104),(R u90 Z905 90)⟩,⟨(R u36 Z2035 36),Z5462,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2774 u38 38),Z6228,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3596,(R Z6842 u4 4),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3861,(R Z7120 u94 94),(R u65 Z129 65)⟩,⟨Z1181,(R Z4852 u72 72),Z1181,Z1181⟩,⟨Z2236,Z5836,Z2236,Z2236⟩,⟨(R u63 Z3024 63),Z6447,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4112 u76 76),(R Z7315 u88 88),(R Z484 u26 26)⟩,⟨Z1447,(R Z5037 u76 76),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6019 u4 4),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6620,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z732 15),Z4488,(R Z7556 u88 88),(R u15 Z732 15)⟩,⟨(R u36 Z1824 36),Z5214,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u113 Z2621 113),Z6147,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3392,(R (R Z6750 u4 4) u88 88),Z3392,Z3392⟩⟩,⟨⟨Z965,Z4704,Z965,Z965⟩,⟨Z2107,Z5604,Z2107,Z2107⟩,⟨(R u127 Z2841 127),Z6284,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3661,(R (R Z6868 u4 4) u104 104),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3719,(R Z6921 u94 94),(R u1 Z18 1)⟩,⟨Z1023,(R (R Z4748 u72 72) u76 76),Z1023,Z1023⟩,⟨Z2142,Z5694,Z2142,Z2142⟩,⟨(R Z2906 u104 104),Z6340,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z3976 u72 72) u76 76),Z7192,(R u65 Z238 65)⟩,⟨Z1235,(R Z4890 u72 72),Z1235,Z1235⟩,⟨(R u36 Z2257 36),Z5857,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨(R Z3096 u28 28),(R Z6532 u94 94),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z587 u4 4),Z4176,(R (R Z7440 u94 94) u110 110),(R Z587 u4 4)⟩,⟨Z1516,Z5062,Z1516,Z1516⟩,⟨(R u49 Z2514 49),Z6063,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6668,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4542,(R (R Z7716 u94 94) u104 104),(R u79 Z755 79)⟩,⟨(R u102 Z1906 102),Z5294,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2682,Z6182,Z2682,Z2682⟩,⟨Z3456,(R Z6791 u4 4),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R Z6983 u94 94),Z35⟩,⟨(R u22 Z1082 22),(R Z4776 u72 72),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2164,Z5743,Z2164,Z2164⟩,⟨(R u113 Z2953 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4030 u72 72),(R Z7239 u94 94),(R u79 Z341 79)⟩,⟨(R u90 Z1322 90),(R Z4916 u76 76),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2295,Z5915,Z2295,Z2295⟩,⟨(R u63 Z3125 63),Z6563,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4326,(R (R Z7516 u88 88) u94 94),(R u79 Z658 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5137,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6092,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z6692 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4642,(R Z7765 u110 110),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1989,Z5436,Z1989,Z1989⟩,⟨(R u113 Z2731 113),Z6212,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3536,(R (R Z6814 u4 4) u110 110),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3830,(R Z7078 u110 110),(R u65 Z71 65)⟩,⟨Z1129,(R Z4811 u72 72),Z1129,Z1129⟩,⟨Z2189,Z5824,Z2189,Z2189⟩,⟨(R u90 Z2998 90),(R Z6408 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4078 u76 76),(R Z7275 u104 104),(R u65 Z434 65)⟩,⟨Z1393,(R Z5008 u76 76),Z1393,Z1393⟩,⟨Z2354,(R Z5995 u4 4),Z2354,Z2354⟩,⟨Z3175,Z6595,Z3175,Z3175⟩⟩,⟨⟨Z708,Z4450,(R (R Z7535 u88 88) u110 110),Z708⟩,⟨Z1808,Z5177,Z1808,Z1808⟩,⟨(R u113 Z2571 113),(R Z6125 u94 94),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3297 127),(R (R Z6720 u4 4) u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z925,Z4686,(R Z7849 u110 110),Z925⟩,⟨Z2039,Z5488,Z2039,Z2039⟩,⟨Z2790,Z6234,Z2790,Z2790⟩,⟨Z3616,(R Z6846 u4 4),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3866,(R Z7125 u94 94),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u22 Z1186 22),(R Z4856 u72 72),(R u22 Z1186 22),(R u22 Z1186 22)⟩,⟨Z2241,Z5840,Z2241,Z2241⟩,⟨(R u127 Z3049 127),(R Z6496 u94 94),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4120 u76 76),(R Z7352 u94 94),(R u90 Z495 90)⟩,⟨Z1471,(R Z5041 u76 76),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6027 u4 4),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R (R Z3226 u94 94) u110 110),Z6628,(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z737 15),Z4496,(R (R Z7562 u88 88) u110 110),(R u15 Z737 15)⟩,⟨(R u36 Z1832 36),Z5220,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2632 113),Z6152,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3397,(R (R Z6757 u4 4) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z970,Z4714,Z970,Z970⟩,⟨Z2112,Z5635,Z2112,Z2112⟩,⟨(R u127 Z2850 127),(R Z6294 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3670,(R (R Z6874 u4 4) u110 110),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,Z6941,(R u65 Z22 65)⟩,⟨Z1037,(R Z4753 u72 72),Z1037,Z1037⟩,⟨Z2146,Z5704,Z2146,Z2146⟩,⟨(R (R Z2910 u88 88) u104 104),Z6348,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u22 Z261 22),(R Z3982 u72 72),Z7199,(R u22 Z261 22)⟩,⟨(R Z1260 u26 26),(R Z4895 u72 72),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2261,Z5863,Z2261,Z2261⟩,⟨(R u92 Z3107 92),Z6540,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R (R Z591 u4 4) u28 28),Z4188,(R Z7472 u104 104),(R (R Z591 u4 4) u28 28)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5072,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2525 113),Z6071,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3252 127),(R Z6674 u110 110),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4548,(R Z7730 u94 94),(R u15 Z761 15)⟩,⟨(R u102 Z1957 102),Z5299,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2691,Z6194,Z2691,Z2691⟩,⟨Z3464,(R (R Z6797 u4 4) u88 88),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R Z6987 u94 94),(R u1 Z43 1)⟩,⟨(R u22 Z1086 22),(R Z4780 u72 72),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2171,Z5748,Z2171,Z2171⟩,⟨Z2961,(R Z6383 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z349 u72 72),(R Z4038 u72 72),(R Z7243 u94 94),(R Z349 u72 72)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z4926 u76 76),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨Z2318,Z5942,Z2318,Z2318⟩,⟨(R u63 Z3137 63),Z6568,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z678,Z4352,(R (R Z7520 u88 88) u94 94),Z678⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5146,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6098,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3269 63),(R Z6700 u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4656,(R Z7787 u110 110),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2015,Z5447,Z2015,Z2015⟩,⟨(R u113 Z2739 113),(R Z6218 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R (R Z6829 u4 4) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3845,(R (R Z7088 u88 88) u104 104),(R u1 Z104 1)⟩,⟨Z1155,(R Z4833 u72 72),Z1155,Z1155⟩,⟨Z2204,Z5828,Z2204,Z2204⟩,⟨(R u90 Z3004 90),Z6420,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4096 u76 76),(R Z7288 u110 110),(R u65 Z452 65)⟩,⟨(R u92 Z1425 92),(R Z5029 u76 76),(R u92 Z1425 92),(R u92 Z1425 92)⟩,⟨Z2361,(R (R Z6004 u4 4) u104 104),Z2361,Z2361⟩,⟨Z3195,(R Z6604 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),Z4458,(R (R Z7539 u88 88) u104 104),(R (R Z721 u94 94) u110 110)⟩,⟨(R Z1813 u100 100),Z5183,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2575 113),Z6131,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3317,(R Z6731 u4 4),Z3317,Z3317⟩⟩,⟨⟨Z940,Z4694,Z940,Z940⟩,⟨(R u36 Z2049 36),Z5492,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R Z2801 u86 86),(R Z6250 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3620,(R Z6851 u4 4),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u100 100),Z3875,Z7136,(R (R (R Z193 u72 72) u76 76) u100 100)⟩,⟨Z1191,(R Z4877 u72 72),Z1191,Z1191⟩,⟨Z2245,Z5844,Z2245,Z2245⟩,⟨(R u127 Z3057 127),(R Z6512 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u90 Z505 90),Z4138,(R (R Z7400 u88 88) u94 94),(R u90 Z505 90)⟩,⟨(R Z1495 u94 94),(R Z5046 u76 76),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2465,Z6034,Z2465,Z2465⟩,⟨(R u63 Z3232 63),(R (R Z6640 u104 104) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4506,(R Z7566 u88 88),(R u79 Z743 79)⟩,⟨(R u36 (R Z1843 u4 4) 36),Z5247,(R u36 (R Z1843 u4 4) 36),(R u36 (R Z1843 u4 4) 36)⟩,⟨(R u113 Z2636 113),Z6160,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3418,(R Z6764 u4 4),Z3418,Z3418⟩⟩,⟨⟨Z983,Z4720,Z983,Z983⟩,⟨Z2121,Z5647,Z2121,Z2121⟩,⟨Z2871,Z6312,Z2871,Z2871⟩,⟨Z3689,(R Z6882 u4 4),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3742,(R Z6951 u88 88),(R u65 Z26 65)⟩,⟨(R Z1072 u86 86),(R Z4761 u72 72),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2150,Z5728,Z2150,Z2150⟩,⟨(R u49 Z2921 49),(R Z6362 u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z3998 u72 72),(R Z7207 u88 88),(R (R Z294 u72 72) u86 86)⟩,⟨(R u90 Z1268 90),(R Z4899 u72 72),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2274,Z5867,Z2274,Z2274⟩,⟨(R u92 Z3112 92),Z6548,(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u15 Z622 15),Z4210,Z7488,(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5099,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6079,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3256 127),Z6680,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4624,(R Z7748 u104 104),(R u15 Z765 15)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5304,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R Z2697 u100 100),Z6199,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3491,(R (R Z6801 u4 4) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3774,(R Z7020 u104 104),(R u65 Z63 65)⟩,⟨(R u22 Z1090 22),(R Z4800 u72 72),(R u22 Z1090 22),(R u22 Z1090 22)⟩,⟨Z2178,Z5752,Z2178,Z2178⟩,⟨Z2986,(R (R Z6388 u88 88) u110 110),Z2986,Z2986⟩⟩,⟨⟨Z377,(R Z4048 u72 72),(R Z7247 u94 94),Z377⟩,⟨Z1341,(R Z4935 u76 76),Z1341,Z1341⟩,⟨(R Z2342 u110 110),(R Z5960 u4 4),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u127 Z3152 127),Z6579,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z690,Z4360,(R Z7525 u88 88),Z690⟩,⟨Z1712,Z5168,Z1712,Z1712⟩,⟨(R u49 Z2547 49),Z6103,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u63 Z3273 63),Z6707,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u22 Z876 22),Z4664,(R (R Z7819 u104 104) u110 110),(R u22 Z876 22)⟩,⟨(R Z2025 u104 104),Z5458,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2750,Z6223,Z2750,Z2750⟩,⟨Z3578,(R (R Z6836 u4 4) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7093 u88 88),(R u65 Z118 65)⟩,⟨(R Z1176 u88 88),(R Z4841 u72 72),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2217,Z5832,Z2217,Z2217⟩,⟨(R u90 Z3009 90),(R Z6436 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z472,(R Z4104 u76 76),(R Z7296 u94 94),Z472⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5033 u76 76),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R Z2370 u38 38),(R Z6011 u4 4),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3199,Z6612,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),Z4470,(R (R Z7549 u88 88) u104 104),(R u15 Z727 15)⟩,⟨(R u36 Z1819 36),Z5189,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2594,Z6140,Z2594,Z2594⟩,⟨Z3325,(R Z6742 u4 4),Z3325,Z3325⟩⟩,⟨⟨Z960,Z4699,Z960,Z960⟩,⟨Z2084,Z5501,Z2084,Z2084⟩,⟨(R u63 Z2826 63),(R Z6268 u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3639,(R (R Z6863 u4 4) u104 104),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3880,(R Z7163 u110 110),(R u1 Z212 1)⟩,⟨(R u22 Z1195 22),(R Z4881 u72 72),(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2249,Z5848,Z2249,Z2249⟩,⟨Z3068,(R (R Z6519 u94 94) u110 110),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z531 15),Z4146,(R Z7405 u88 88),(R u15 Z531 15)⟩,⟨(R u22 Z1502 22),(R Z5050 u76 76),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2478,Z6043,Z2478,Z2478⟩,⟨(R u63 Z3236 63),Z6654,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4526,(R Z7616 u104 104),(R u79 Z747 79)⟩,⟨(R Z1892 u38 38),Z5261,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u36 Z2657 36),Z6167,(R u36 Z2657 36),(R u36 Z2657 36)⟩,⟨Z3434,(R (R Z6772 u4 4) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u92 Z1004 92),(R (R Z4733 u72 72) u76 76),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2133,Z5660,Z2133,Z2133⟩,⟨Z2880,(R Z6322 u104 104),Z2880,Z2880⟩,⟨Z3701,(R Z6906 u94 94),Z3701,Z3701⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3710,(R Z6913 u110 110),(R u1 Z12 1)⟩,⟨Z1012,(R (R Z4743 u72 72) u76 76),Z1012,Z1012⟩,⟨Z2138,Z5689,Z2138,Z2138⟩,⟨Z2885,(R Z6336 u110 110),Z2885,Z2885⟩⟩,⟨⟨(R u65 Z227 65),Z3886,Z7186,(R u65 Z227 65)⟩,⟨Z1200,(R Z4887 u72 72),Z1200,Z1200⟩,⟨Z2254,Z5854,Z2254,Z2254⟩,⟨(R Z3093 u28 28),(R Z6527 u94 94),(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨(R u79 Z557 79),Z4168,(R Z7434 u94 94),(R u79 Z557 79)⟩,⟨Z1510,(R Z5055 u76 76),Z1510,Z1510⟩,⟨(R Z2505 u104 104),(R Z6058 u94 94),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u63 Z3242 63),Z6663,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4538,(R Z7703 u94 94),(R u79 Z752 79)⟩,⟨(R u102 Z1900 102),Z5288,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u36 Z2667 36),Z6176,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3452,(R Z6783 u4 4),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R Z6956 u88 88),(R u65 Z31 65)⟩,⟨(R u22 Z1079 22),(R Z4771 u72 72),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨Z2155,Z5738,Z2155,Z2155⟩,⟨(R u113 Z2946 113),(R Z6371 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4008 u72 72),(R Z7212 u88 88),(R u15 Z318 15)⟩,⟨(R u92 (R u90 Z1316 90) 92),(R Z4910 u76 76),(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R (R Z2292 u76 76) u100 100),Z5883,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨(R u92 Z3117 92),Z6559,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u79 Z648 79),Z4250,(R (R Z7512 u88 88) u94 94),(R u79 Z648 79)⟩,⟨Z1630,Z5134,Z1630,Z1630⟩,⟨(R u113 Z2534 113),(R Z6087 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3261 127),Z6687,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4634,(R Z7759 u110 110),(R u79 Z788 79)⟩,⟨Z1978,Z5311,Z1978,Z1978⟩,⟨(R u49 Z2707 49),(R Z6208 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3500,(R Z6808 u4 4),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,Z7043,(R u65 Z68 65)⟩,⟨(R u22 Z1095 22),(R Z4808 u72 72),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2186,Z5821,Z2186,Z2186⟩,⟨Z2992,(R Z6398 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u1 Z415 1),(R Z4072 u76 76),Z7263,(R u1 Z415 1)⟩,⟨(R u92 Z1369 92),(R Z4995 u76 76),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2349,(R (R Z5974 u4 4) u88 88),Z2349,Z2349⟩,⟨(R u127 Z3164 127),(R Z6588 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,Z4428,(R Z7530 u88 88),Z696⟩,⟨Z1765,Z5174,Z1765,Z1765⟩,⟨(R u113 Z2568 113),(R Z6115 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3294 127),(R Z6714 u4 4),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z913 u86 86),Z4678,(R Z7833 u110 110),(R Z913 u86 86)⟩,⟨(R u36 Z2036 36),Z5463,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2781,Z6230,Z2781,Z2781⟩,⟨Z3613,(R Z6843 u4 4),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3862,(R (R Z7121 u94 94) u104 104),(R u65 Z130 65)⟩,⟨(R u22 Z1183 22),(R Z4853 u72 72),(R u22 Z1183 22),(R u22 Z1183 22)⟩,⟨Z2237,Z5837,Z2237,Z2237⟩,⟨(R u63 Z3025 63),Z6448,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4114 u76 76),(R Z7321 u94 94),(R Z485 u26 26)⟩,⟨Z1452,(R Z5038 u76 76),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6020 u4 4),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,Z6623,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z734 15),Z4490,(R Z7558 u88 88),(R u15 Z734 15)⟩,⟨(R u36 Z1826 36),Z5215,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2622 113),Z6148,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3393,(R (R Z6753 u4 4) u94 94),Z3393,Z3393⟩⟩,⟨⟨Z966,Z4708,Z966,Z966⟩,⟨Z2108,Z5605,Z2108,Z2108⟩,⟨(R u127 Z2846 127),Z6286,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3665,(R (R Z6870 u4 4) u110 110),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3721,(R Z6932 u88 88),(R u65 Z19 65)⟩,⟨(R u22 Z1025 22),(R (R Z4749 u72 72) u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2143,Z5698,Z2143,Z2143⟩,⟨(R Z2907 u88 88),Z6342,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3978 u72 72),(R Z7195 u104 104),(R u65 Z239 65)⟩,⟨Z1247,(R Z4891 u72 72),Z1247,Z1247⟩,⟨Z2258,Z5858,Z2258,Z2258⟩,⟨(R Z3097 u28 28),Z6535,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨(R Z588 u28 28),Z4178,(R Z7441 u94 94),(R Z588 u28 28)⟩,⟨(R u22 Z1520 22),Z5066,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2515 49),Z6064,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),Z6670,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4543,(R (R Z7717 u94 94) u104 104),(R u79 Z757 79)⟩,⟨Z1913,Z5295,Z1913,Z1913⟩,⟨Z2684,Z6184,Z2684,Z2684⟩,⟨Z3458,(R (R Z6793 u4 4) u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R Z6984 u94 94),(R u1 Z40 1)⟩,⟨(R u22 Z1083 22),(R Z4777 u72 72),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2165,Z5745,Z2165,Z2165⟩,⟨(R u113 Z2955 113),(R Z6378 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4032 u72 72),(R Z7240 u94 94),(R u79 Z343 79)⟩,⟨(R u90 Z1323 90),(R Z4917 u76 76),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2300,Z5931,Z2300,Z2300⟩,⟨(R u63 Z3126 63),Z6564,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4328,(R (R Z7517 u88 88) u94 94),(R u79 Z659 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5140,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6094,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R Z6695 u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4646,Z7768,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1990,Z5439,Z1990,Z1990⟩,⟨(R u113 Z2732 113),Z6214,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3538,(R Z6815 u4 4),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z87,Z3831,Z7080,Z87⟩,⟨Z1130,(R Z4812 u72 72),Z1130,Z1130⟩,⟨Z2191,Z5825,Z2191,Z2191⟩,⟨(R u90 Z3001 90),Z6411,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4080 u76 76),(R Z7276 u104 104),(R u65 Z437 65)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R Z5009 u76 76),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2355,(R Z5996 u4 4),Z2355,Z2355⟩,⟨Z3177,Z6596,Z3177,Z3177⟩⟩,⟨⟨(R Z718 u94 94),Z4452,(R Z7536 u88 88),(R Z718 u94 94)⟩,⟨Z1809,Z5178,Z1809,Z1809⟩,⟨(R u113 Z2572 113),(R Z6127 u94 94),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3298 127),(R (R Z6724 u4 4) u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z926,Z4688,(R Z7850 u110 110),Z926⟩,⟨Z2040,Z5489,Z2040,Z2040⟩,⟨(R u102 Z2791 102),(R Z6238 u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3617,(R Z6847 u4 4),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3868,Z7131,(R (R Z190 u72 72) u100 100)⟩,⟨Z1187,(R Z4857 u72 72),Z1187,Z1187⟩,⟨Z2242,Z5841,Z2242,Z2242⟩,⟨(R u127 Z3050 127),(R Z6500 u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4122,(R Z7380 u104 104),(R u90 Z502 90)⟩,⟨Z1490,(R Z5042 u76 76),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6028 u4 4),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R (R Z3227 u94 94) u110 110),(R Z6630 u104 104),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z739 15),Z4498,(R (R Z7563 u88 88) u110 110),(R u15 Z739 15)⟩,⟨(R u36 Z1835 36),Z5221,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u113 Z2633 113),(R Z6155 u110 110),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3399,(R Z6759 u4 4),Z3399,Z3399⟩⟩,⟨⟨Z971,Z4716,Z971,Z971⟩,⟨Z2113,Z5640,Z2113,Z2113⟩,⟨(R u127 Z2852 127),(R Z6306 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3680,(R Z6875 u4 4),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,Z6944,(R u65 Z23 65)⟩,⟨Z1063,(R Z4756 u72 72),Z1063,Z1063⟩,⟨Z2147,Z5725,Z2147,Z2147⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6352 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R Z269 u38 38),(R Z3983 u72 72),Z7200,(R Z269 u38 38)⟩,⟨(R u90 Z1262 90),(R Z4896 u72 72),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u36 Z2262 36),Z5864,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3109,(R Z6544 u104 104),Z3109,Z3109⟩⟩,⟨⟨Z618,Z4194,Z7481,Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5090,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2526 113),Z6072,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3253 127),(R Z6675 u110 110),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4550,(R Z7731 u94 94),(R u15 Z762 15)⟩,⟨(R u102 Z1960 102),Z5300,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2694 u100 100),Z6195,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3465,(R (R Z6798 u4 4) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R (R Z6988 u94 94) u110 110),(R u1 Z44 1)⟩,⟨(R u22 Z1087 22),(R Z4781 u72 72),(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨Z2172,Z5749,Z2172,Z2172⟩,⟨Z2965,(R Z6384 u88 88),Z2965,Z2965⟩⟩,⟨⟨Z369,(R Z4040 u72 72),(R (R Z7244 u94 94) u110 110),Z369⟩,⟨(R u92 (R u90 Z1330 90) 92),(R Z4930 u76 76),(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2319,(R Z5955 u4 4),Z2319,Z2319⟩,⟨(R u63 Z3139 63),Z6571,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z684,Z4354,(R (R Z7521 u88 88) u94 94),Z684⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5147,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6099,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3270 63),Z6703,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4658,Z7788,(R u113 (R u65 Z856 65) 113)⟩,⟨Z2016,Z5450,Z2016,Z2016⟩,⟨(R u113 Z2743 113),(R Z6219 u110 110),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3561,(R (R Z6830 u4 4) u94 94),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3847,(R Z7089 u88 88),(R u65 Z115 65)⟩,⟨Z1167,(R Z4835 u72 72),Z1167,Z1167⟩,⟨Z2211,Z5829,Z2211,Z2211⟩,⟨(R u90 Z3006 90),Z6430,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z455,(R Z4098 u76 76),Z7290,Z455⟩,⟨(R u92 Z1427 92),(R Z5030 u76 76),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2364,(R Z6006 u4 4),Z2364,Z2364⟩,⟨Z3196,Z6607,Z3196,Z3196⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4462,(R (R Z7546 u88 88) u104 104),(R (R Z722 u94 94) u110 110)⟩,⟨(R Z1814 u100 100),Z5185,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2576 113),Z6132,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3319,(R (R Z6734 u4 4) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z948,Z4696,Z948,Z948⟩,⟨Z2050,Z5493,Z2050,Z2050⟩,⟨Z2806,Z6256,Z2806,Z2806⟩,⟨Z3632,(R Z6853 u4 4),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z194,Z3876,(R Z7141 u110 110),Z194⟩,⟨Z1192,(R Z4878 u72 72),Z1192,Z1192⟩,⟨Z2246,Z5845,Z2246,Z2246⟩,⟨(R u127 Z3061 127),(R Z6514 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4140,(R Z7401 u88 88),(R Z507 u76 76)⟩,⟨(R Z1496 u94 94),(R Z5047 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2475,Z6036,Z2475,Z2475⟩,⟨(R u63 Z3233 63),(R Z6644 u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z744 79),Z4508,(R Z7578 u94 94),(R u79 Z744 79)⟩,⟨(R u36 (R Z1844 u4 4) 36),Z5255,(R u36 (R Z1844 u4 4) 36),(R u36 (R Z1844 u4 4) 36)⟩,⟨Z2645,Z6163,Z2645,Z2645⟩,⟨Z3420,(R (R Z6765 u4 4) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R u92 Z998 92),Z4722,(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2122,Z5655,Z2122,Z2122⟩,⟨Z2872,Z6314,Z2872,Z2872⟩,⟨Z3690,(R Z6890 u94 94),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3743,(R (R Z6952 u88 88) u104 104),(R u65 Z27 65)⟩,⟨(R Z1074 u86 86),(R Z4763 u72 72),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2151,Z5729,Z2151,Z2151⟩,⟨(R u49 Z2930 49),(R Z6363 u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z300,(R Z4001 u72 72),(R (R Z7208 u88 88) u104 104),Z300⟩,⟨(R u90 Z1271 90),(R Z4900 u72 72),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2280,Z5868,Z2280,Z2280⟩,⟨(R u92 Z3113 92),Z6551,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u15 Z634 15),Z4238,(R (R Z7490 u88 88) u94 94),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5126,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6080,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3257 127),Z6682,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4626,(R Z7749 u104 104),(R u15 Z766 15)⟩,⟨(R (R u102 Z1973 102) u104 104),Z5305,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R Z2698 u100 100),Z6200,(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3493,(R (R (R Z6802 u4 4) u88 88) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,Z7029,(R u65 Z64 65)⟩,⟨(R u22 Z1091 22),(R Z4802 u72 72),(R u22 Z1091 22),(R u22 Z1091 22)⟩,⟨Z2182,Z5817,Z2182,Z2182⟩,⟨(R Z2988 u26 26),(R Z6390 u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z378 u4 4),(R Z4052 u76 76),(R Z7250 u104 104),(R Z378 u4 4)⟩,⟨Z1355,(R Z4955 u76 76),Z1355,Z1355⟩,⟨(R Z2343 u110 110),(R Z5962 u4 4),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u127 Z3153 127),Z6580,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z691,Z4362,(R Z7526 u88 88),Z691⟩,⟨(R Z1737 u38 38),Z5169,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2548 49),Z6104,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3274 63),Z6708,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u22 Z877 22),Z4665,(R (R Z7823 u104 104) u110 110),(R u22 Z877 22)⟩,⟨(R Z2027 u104 104),Z5459,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2753,Z6224,Z2753,Z2753⟩,⟨Z3589,(R (R Z6837 u4 4) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3858,(R Z7094 u88 88),(R u65 Z126 65)⟩,⟨(R Z1177 u88 88),(R Z4844 u72 72),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2218,Z5833,Z2218,Z2218⟩,⟨(R u90 Z3010 90),Z6439,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z474,(R Z4106 u76 76),(R Z7307 u88 88),Z474⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5034 u76 76),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R Z2374 u38 38),(R Z6012 u4 4),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3200,(R Z6615 u110 110),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z728 15),Z4472,(R (R Z7550 u88 88) u104 104),(R u15 Z728 15)⟩,⟨(R u36 Z1820 36),Z5209,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2597 49),(R Z6142 u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3326,(R (R Z6744 u4 4) u110 110),Z3326,Z3326⟩⟩,⟨⟨Z961,Z4700,Z961,Z961⟩,⟨Z2096,Z5503,Z2096,Z2096⟩,⟨(R u127 Z2834 127),Z6272,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3641,(R (R Z6864 u4 4) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3881,(R Z7169 u110 110),(R u1 Z213 1)⟩,⟨(R u22 Z1196 22),(R Z4882 u72 72),(R u22 Z1196 22),(R u22 Z1196 22)⟩,⟨(R u36 Z2250 36),Z5849,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3071,(R (R Z6520 u94 94) u110 110),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z550 79),Z4148,(R Z7406 u88 88),(R u79 Z550 79)⟩,⟨Z1503,(R Z5051 u76 76),Z1503,Z1503⟩,⟨Z2479,Z6044,Z2479,Z2479⟩,⟨(R u63 Z3237 63),Z6655,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4528,(R (R Z7693 u94 94) u110 110),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),Z5265,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u36 Z2661 36),Z6168,(R u36 Z2661 36),(R u36 Z2661 36)⟩,⟨Z3436,(R Z6774 u4 4),Z3436,Z3436⟩⟩,⟨⟨(R u92 Z1005 92),(R (R Z4734 u72 72) u76 76),(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2134,Z5661,Z2134,Z2134⟩,⟨Z2881,Z6330,Z2881,Z2881⟩,⟨Z3703,Z6907,Z3703,Z3703⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29953 ok29953)
