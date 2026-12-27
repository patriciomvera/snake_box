import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s34413 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 16375513124) (lf 57349)) (node (lf 1826959) (lf 1008923977362178134) (lf 1826959) (lf 1826959)) (node (lf 119310502109321) (lf 8855446067257749012544) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040712) (lf 1098987173548294214) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1188989885118226436) (lf 3178861) (lf 120952453562424) (lf 1188989885118226436)) (node (lf 1351139265865875468) (lf 783712102706954268) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 1071978770998018190) (lf 882810539452432392) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 7748515291257270468616) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 878304192388087836) (lf 115461874925636) (lf 10035172900632860393480)) (node (lf 134702322573461) (lf 7527136368864564609070) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526963769431) (lf 105014769303588) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846119099) (lf 9395732492) (lf 16846119099) (lf 16846119099))) (node (node (lf 972865490509791368) (lf 1008908582051905594) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 96718788228421268288241696) (lf 8855401024664405458996) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1827023) (lf 1004411580500721714) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 7453367392674450538516) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1204359) (lf 3342667) (lf 11140923430) (lf 1204359)) (node (lf 12953329809) (lf 8264843985735028801552) (lf 12953329809) (lf 12953329809)) (node (lf 129206509478091) (lf 1117002666804412488) (lf 129206509478091) (lf 129206509478091)) (node (lf 15772246187) (lf 14764728412) (lf 15772246187) (lf 15772246187))) (node (node (lf 5033271307) (lf 3252619) (lf 14093533240) (lf 5033271307)) (node (lf 1433745) (lf 7527109337371195686940) (lf 1433745) (lf 1433745)) (node (lf 1089990970954113218) (lf 1098983321566609416) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905641320629) (lf 972852293282758664) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10403094675) (lf 1116999920441557020) (lf 1098986069003403332) (lf 10403094675)) (node (lf 855784546461073558) (lf 1080959575597416494) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711950553) (lf 1826852) (lf 16711950553) (lf 16711950553)) (node (lf 1056863) (lf 108861046964236) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 107215269298240) (lf 14698111123) (lf 14698111123)) (node (lf 97926090784102505085681668) (lf 8043699250522946633782) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 876647) (lf 778296) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 134150351650836) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483200005) (lf 3408215) (lf 8117450191423830261802) (lf 2483200005)) (node (lf 12282355879) (lf 7084369458605781860368) (lf 12282355879) (lf 12282355879)) (node (lf 59928551710733) (lf 8265123241897275113548) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584211051) (lf 1062972121699680338) (lf 7584211051) (lf 7584211051))) (node (node (lf 5167620109) (lf 734172510832263184) (lf 1098986069003108412) (lf 5167620109)) (node (lf 102816619602099) (lf 8265042150715703230492) (lf 102816619602099) (lf 102816619602099)) (node (lf 64327672078421) (lf 891817738975625228) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 9395535884) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981059645553156114) (lf 1080971124630487086) (lf 129755928952906) (lf 10182981059645553156114)) (node (lf 94902964506261946789871642) (lf 7527136372163099492404) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8191345281055680184474) (lf 12819152934) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023615) (lf 8707809035685718540300) (lf 2023615) (lf 2023615))) (node (node (lf 121506572230797) (lf 1008916280780783688) (lf 121506572230797) (lf 121506572230797)) (node (lf 98530627489893313900199942) (lf 9150449853951027707962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990851) (lf 778300) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 97860561813540) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10134560903) (lf 3408225) (lf 972875381952970802) (lf 10134560903)) (node (lf 837765199679471754) (lf 918813494458548240) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 130305886822541) (lf 1117015860944044116) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657386792662171752) (lf 8707493781512778776584) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1140973575) (lf 107212048072720) (lf 118754235842620) (lf 1140973575)) (node (lf 33538661834789) (lf 9150566931048665137180) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311441748167) (lf 122605478903828) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058410315284696) (lf 801717703244398604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1237127) (lf 918841538581725238) (lf 134155183489116) (lf 1237127)) (node (lf 4094124061) (lf 918833285667848244) (lf 4094124061) (lf 4094124061)) (node (lf 15101305051) (lf 12819185706) (lf 15101305051) (lf 15101305051)) (node (lf 17249018081) (lf 801722101290909716) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 981897981551394894) (lf 188431) (lf 188431)) (node (lf 1646665) (lf 918839882737614912) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 107764958167108) (lf 16443547845) (lf 16443547845)) (node (lf 3359035) (lf 134148203708452) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 118754235842596) (lf 548869)) (node (lf 4362346525) (lf 1008926176385433690) (lf 4362346525) (lf 4362346525)) (node (lf 972888033719779464) (lf 918844280784126024) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1925227) (lf 1004418179181199434) (lf 1925227) (lf 1925227))) (node (node (lf 13490004103) (lf 3375473) (lf 909834881834975288) (lf 13490004103)) (node (lf 11142328850567594819598) (lf 7379508363183486566428) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757764691) (lf 909832137216704520) (lf 63227757764691) (lf 63227757764691)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 1224996691971784712) (lf 918823944650850332) (lf 129755526299716) (lf 1224996691971784712)) (node (lf 134152566751380) (lf 7600959373956556062766) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526426865737) (lf 12818251812) (lf 66526426865737) (lf 66526426865737)) (node (lf 17248985325) (lf 76972793757708) (lf 17248985325) (lf 17248985325))) (node (node (lf 118757994430600) (lf 1116999922454822970) (lf 118757994430600) (lf 118757994430600)) (node (lf 1597507) (lf 9150593965840568942644) (lf 1597507) (lf 1597507)) (node (lf 106390194929471084095537184) (lf 945860937054306354) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3408145) (lf 8117450179329202356244) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1335435) (lf 3408207) (lf 93462515351594) (lf 1335435)) (node (lf 319523) (lf 783705505637187600) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 8855446071655795523656) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 1826920) (lf 7584194661) (lf 7584194661))) (node (node (lf 11476770955) (lf 3506553) (lf 15838576696) (lf 11476770955)) (node (lf 16174669969) (lf 9150422815860589019164) (lf 16174669969) (lf 16174669969)) (node (lf 8929206034056095482002) (lf 105012755988492) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443547829) (lf 6272559594774731063308) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161207443) (lf 864786796906020910) (lf 120959567364166) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7379517383576880857140) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 122610042732580) (lf 51133398278219) (lf 51133398278219)) (node (lf 115457138689183988937637950) (lf 111060070252556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 1008911880586788928) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907840344261) (lf 1008906378532257846) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892581) (lf 122610042732600) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 9003001981259928535060) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 129753781469226) (lf 10000343173)) (node (lf 15503646887) (lf 7379535378184181071888) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468941) (lf 1080977167783460942) (lf 59929625468941) (lf 59929625468941)) (node (lf 7449731119) (lf 1098997069152944216) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720901) (lf 819744752043212816) (lf 13556596796) (lf 86321394720901)) (node (lf 102816619585683) (lf 918820091528314908) (lf 102816619585683) (lf 102816619585683)) (node (lf 64327403610133) (lf 12818939916) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 76972793561100) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 864790095440904244) (lf 1062960569982451786) (lf 10537312403)) (node (lf 138001260109995) (lf 8043645206227906461748) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 1004423674323501094) (lf 1810525) (lf 1810525)) (node (lf 2105473) (lf 9002983962463372509196) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 927853686511222860) (lf 121506572181645) (lf 121506572181645)) (node (lf 118211393167559) (lf 8265060181606887161914) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315726437) (lf 129755190755388) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 4026990628) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 7969876243231931924530) (lf 13355835527)) (node (lf 8633913991695749628042) (lf 8265069165716397735952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1062962225558880396) (lf 9150593986731289870426) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16175194349) (lf 9127100424) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956875) (lf 1008895936393117712) (lf 134148204068924) (lf 9731956875)) (node (lf 64324987412517) (lf 7379508373079091216430) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311441649815) (lf 122605479067668) (lf 119311441649815) (lf 119311441649815)) (node (lf 140754200477912) (lf 8707664920497642422284) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429642899) (lf 1008913531129298998) (lf 8117540285406610391122) (lf 14429642899)) (node (lf 4094074909) (lf 8855355988668131672116) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 105014769811498) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 81367887446036) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319063) (lf 1080977173353726030) (lf 1319063) (lf 1319063)) (node (lf 57730333745223) (lf 8855355995265201438784) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274535) (lf 1098986074036666436) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 990899676335603748) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 1098999263142838308) (lf 155659)) (node (lf 6510092321) (lf 1080987068958376032) (lf 6510092321) (lf 6510092321)) (node (lf 50033081294923) (lf 8855355999663247949896) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040960235) (lf 1098989372571549770) (lf 16040960235) (lf 16040960235))) (node (node (lf 1122437) (lf 3506545) (lf 990899676335603768) (lf 1122437)) (node (lf 11745419407) (lf 8264952078723155656732) (lf 11745419407) (lf 11745419407)) (node (lf 63227623530515) (lf 14966390792) (lf 63227623530515) (lf 63227623530515)) (node (lf 66528306045013) (lf 118756383326216) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10805715085) (lf 89620667334684) (lf 945863680867319876) (lf 10805715085)) (node (lf 30239992635415) (lf 8855337970971087274030) (lf 30239992635415) (lf 30239992635415)) (node (lf 123709622509769) (lf 107764957872164) (lf 123709622509769) (lf 123709622509769)) (node (lf 1153058959936815324) (lf 7453367388276404027404) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 6107144219) (lf 918839882200645667) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 864791189650931766) (lf 680003) (lf 680003)) (node (lf 123709890961569) (lf 12818284600) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522833) (lf 7748524305053594992660) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1089541) (lf 3195219) (lf 11408998442) (lf 1089541)) (node (lf 1400995) (lf 7379508356586416799760) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 963882476215369804) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057873101) (lf 16376127604) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11476885643) (lf 3416479) (lf 118754235842616) (lf 11476885643)) (node (lf 16174817425) (lf 8043645193033766928412) (lf 16174817425) (lf 16174817425)) (node (lf 48933972369429) (lf 1004396184787566604) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 7748434236364146507923) (lf 918841538044854318) (lf 8117513257211776352326) (lf 7748434236364146507923)) (node (lf 66524816023605) (lf 8855256909476329340980) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733439179) (lf 129755190755364) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105567) (lf 115458116829196) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569877) (lf 1116999922857476160) (lf 51131384569877) (lf 51131384569877)) (node (lf 1026932878649893058) (lf 9150593966940080570422) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1876131) (lf 129757338239032) (lf 1876131) (lf 1876131)) (node (lf 3522847) (lf 882798990016725028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 8707836073776157229098) (lf 13221666949)) (node (lf 1360008) (lf 8265006115321614434320) (lf 1360008) (lf 1360008)) (node (lf 121509793849541) (lf 981902372551442516) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 1099008064269221996) (lf 16040943823) (lf 16040943823))) (node (node (lf 702640716170477700) (lf 864780748316999696) (lf 14764703804) (lf 702640716170477700)) (node (lf 8929043885775664726162) (lf 8855355975473992138780) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 64327135043605) (lf 1004421473555382284) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528306077753) (lf 765688906493804556) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147990677) (lf 107214463991860) (lf 129756465823826) (lf 12147990677)) (node (lf 1126004372998078618) (lf 7527172400960118521908) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51133398294605) (lf 105014769418282) (lf 51133398294605) (lf 51133398294605)) (node (lf 8657969249) (lf 9003074034455920082956) (lf 8657969249) (lf 8657969249))) (node (node (lf 990879889489084556) (lf 981896882039767116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127008023109831) (lf 7600959383852160712768) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852630117) (lf 1004411581708681284) (lf 7852630117) (lf 7852630117)) (node (lf 3162419) (lf 6979780644) (lf 3162419) (lf 3162419)))) (node (node (node (lf 7305658333200028598407) (lf 3228003) (lf 118759201898546) (lf 7305658333200028598407)) (node (lf 4093992973) (lf 1080943082922999824) (lf 4093992973) (lf 4093992973)) (node (lf 1695823) (lf 105012487553032) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 9127264264) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745222795) (lf 1116982327450206224) (lf 7969885260326791331908) (lf 11745222795)) (node (lf 64325524332597) (lf 8043591159733843034158) (lf 64325524332597) (lf 64325524332597)) (node (lf 9076798002144061571222) (lf 1004411578487455764) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 9395699724) (lf 8255135803) (lf 8255135803))) (node (node (lf 10134659209) (lf 900827140340645946) (lf 9003002015344788996178) (lf 10134659209)) (node (lf 516143) (lf 9150512901047276126260) (lf 516143) (lf 516143)) (node (lf 1008927827197264028) (lf 105015306289202) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3219847) (lf 990873288056438804) (lf 3219847) (lf 3219847))) (node (node (lf 1269911) (lf 119859854393428) (lf 1269911) (lf 1269911)) (node (lf 48933166948361) (lf 981890277923520576) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781959) (lf 13288333382) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 972886377069330468) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204357) (lf 3195211) (lf 765703200144965670) (lf 1204357)) (node (lf 15100813469) (lf 7084252365015470014480) (lf 15100813469) (lf 15100813469)) (node (lf 99740291179273090748661770) (lf 963880277192114248) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943819) (lf 14966997074) (lf 16040943819) (lf 16040943819))) (node (node (lf 13490069641) (lf 3195253) (lf 945864778902454328) (lf 13490069641)) (node (lf 131403384971431) (lf 7527091322972686172188) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438002440724053245970) (lf 105012488110088) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434528969722038816768052) (lf 134149546344456) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 5570207763) (lf 981891931620196380) (lf 9002983993249698086980) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 927837186387722286) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14564384969) (lf 111063492804644) (lf 14564384969) (lf 14564384969)) (node (lf 137455329968348) (lf 8117450174931155845132) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 10537361547) (lf 927847087293972544) (lf 10537361547) (lf 10537361547)) (node (lf 1728707) (lf 900819986669961270) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 108864469516344) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277077) (lf 118757188632596) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 1062942977796046890) (lf 4630585349)) (node (lf 1368103) (lf 7896017190651223769104) (lf 1368103) (lf 1368103)) (node (lf 59928551710789) (lf 1117004865827668044) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177933) (lf 1004421478253002834) (lf 16175177933) (lf 16175177933))) (node (node (lf 1155085) (lf 3441023) (lf 945863679390810172) (lf 1155085)) (node (lf 32439284424723) (lf 7527172387765978988572) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135158341) (lf 122604942196748) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 9002677717688710758412) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122323) (lf 963877534318641198) (lf 115462277578826) (lf 46732801122323)) (node (lf 1531963) (lf 837768492375031860) (lf 1531963) (lf 1531963)) (node (lf 121510733373595) (lf 1004400584578973734) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056415) (lf 129751768203276) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280084) (lf 927851487487967304) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1026932878448541828) (lf 864793388674187322) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892515) (lf 108864469516348) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 990885382684229668) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3244381) (lf 97863514652722) (lf 2617319431)) (node (lf 102816082649227) (lf 7896107262643771342864) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849485) (lf 1008926169741606996) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040714415) (lf 7305541231908302716936) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095354028164) (lf 918841536031588368) (lf 972892974139195452) (lf 918820095354028164)) (node (lf 33538930286643) (lf 1008892084881096732) (lf 33538930286643) (lf 33538930286643)) (node (lf 48934106587207) (lf 1062954524816015372) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950812216) (lf 7969759128750899150860) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1237015) (lf 1116991674574110772) (lf 129756868477016) (lf 1237015)) (node (lf 4362575931) (lf 8043681235024925491252) (lf 4362575931) (lf 4362575931)) (node (lf 53332555767837) (lf 882798991828877354) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105585) (lf 972858889278357524) (lf 2105585) (lf 2105585))) (node (node (lf 270351) (lf 113260637093966) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 8265042170506912530496) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7852564517) (lf 14966882372) (lf 7852564517) (lf 7852564517)) (node (lf 3506487) (lf 118753161871396) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188959098322862084) (lf 3178857) (lf 111055640952888) (lf 1188959098322862084)) (node (lf 7315365925) (lf 9150593946049359642640) (lf 7315365925) (lf 7315365925)) (node (lf 113813078204559) (lf 860285394489851912) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577896691) (lf 972852292208787464) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 878300893853155356) (lf 7969903274725300846660) (lf 13892968591)) (node (lf 33538661720085) (lf 819750795330633774) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287348821) (lf 105013293416468) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056379) (lf 76972793724940) (lf 2056379) (lf 2056379))) (node (node (lf 14563942549) (lf 927848738104918074) (lf 1099008059235991656) (lf 14563942549)) (node (lf 1564847) (lf 1080962874132299828) (lf 1564847) (lf 1564847)) (node (lf 778319) (lf 882810542271004722) (lf 778319) (lf 778319)) (node (lf 3326211) (lf 9932603412) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 123158389325908) (lf 1237135) (lf 1237135)) (node (lf 12101532535098123534344) (lf 8265105220901695832128) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 66527500755017) (lf 1004421477447696454) (lf 66527500755017) (lf 66527500755017)) (node (lf 3547567) (lf 14496235556) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 990907372917112868) (lf 90117)) (node (lf 8191210140627507527822) (lf 1080981571400237142) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746303684) (lf 9150593972437638709312) (lf 118760746303684) (lf 118760746303684)) (node (lf 13282196222757368004680) (lf 1099000917913403462) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9731907719) (lf 3195245) (lf 6979813432) (lf 9731907719)) (node (lf 1433647) (lf 6715425576528734748700) (lf 1433647) (lf 1433647)) (node (lf 8781650092016033906830) (lf 1004410478170505224) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 7969876220142187741192) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035172900632860393480) (lf 864780749122306076) (lf 118760409858116) (lf 10035172900632860393480)) (node (lf 12148162708) (lf 864786791604420654) (lf 12148162708) (lf 12148162708)) (node (lf 66526426882121) (lf 122606955348004) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846332141) (lf 945832893065166860) (lf 16846332141) (lf 16846332141))) (node (node (lf 118757994446996) (lf 1008913531397734458) (lf 118757994446996) (lf 118757994446996)) (node (lf 11806492703664705601568) (lf 8265123228703135580212) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1843297) (lf 12819251250) (lf 1843297) (lf 1843297)) (node (lf 3293449) (lf 107762072190996) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1335431) (lf 3391821) (lf 129753513033766) (lf 1335431)) (node (lf 15100813457) (lf 9150287701274697891856) (lf 15100813457) (lf 15100813457)) (node (lf 113813212455051) (lf 8043744296414825070664) (lf 113813212455051) (lf 113813212455051)) (node (lf 9224444023324234301610) (lf 14967079004) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5033517067) (lf 3424633) (lf 14496235576) (lf 5033517067)) (node (lf 1974447) (lf 837755298235498524) (lf 1974447) (lf 1974447)) (node (lf 981902380672499858) (lf 1099000913752653832) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16443662517) (lf 9003001974662858768392) (lf 16443662517) (lf 16443662517))) (node (node (lf 12013707411) (lf 878301994572759086) (lf 9003074065242245660740) (lf 12013707411)) (node (lf 1107989974220161190) (lf 1116988373153251374) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711885001) (lf 115461539381284) (lf 16711885001) (lf 16711885001)) (node (lf 1007727) (lf 7748524300655548481548) (lf 1007727) (lf 1007727))) (node (node (lf 12550627467) (lf 963877535526600768) (lf 12550627467) (lf 12550627467)) (node (lf 97926681079912863791333380) (lf 8265060179407863906358) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942183) (lf 1826872) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 8117513229723985657876) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 108863060230186) (lf 4630683653)) (node (lf 11745419399) (lf 7379517363785671557136) (lf 11745419399) (lf 11745419399)) (node (lf 59929625468997) (lf 9150566957436944203852) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584211047) (lf 1098993770618060882) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720907) (lf 878287698908119056) (lf 13288128572) (lf 86321394720907)) (node (lf 100617462112403) (lf 8855337961075482624028) (lf 100617462112403) (lf 100617462112403)) (node (lf 51133264076821) (lf 1004411577950584844) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 945832893064970252) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182981059645083369476) (lf 1116999921649516590) (lf 134153975529546) (lf 10182981059645083369476)) (node (lf 94905178124558541550665754) (lf 7600923348458071916596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675162) (lf 14966636582) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1958111) (lf 9002956940865608237068) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 1080973874818842696) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217785703672605851654) (lf 9150485882748046737466) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990819) (lf 1826876) (lf 1990819) (lf 1990819)) (node (lf 3326251) (lf 11945787428) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208302727) (lf 3440993) (lf 990889780730888242) (lf 11208302727)) (node (lf 1053944579064422562) (lf 8265060158517142978576) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 130306960629901) (lf 1117024657037197396) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657395039200723052) (lf 666607514057605128) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 963859940119330832) (lf 1062968266563715132) (lf 3154255887)) (node (lf 33538661834773) (lf 9150593952646429409308) (lf 33538661834773) (lf 33538661834773)) (node (lf 135804250415315) (lf 1004393986301149204) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200477940) (lf 7231925394598193938444) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1499287) (lf 927848737836482614) (lf 15838576744) (lf 1499287)) (node (lf 4362575925) (lf 7896125296833490157620) (lf 4362575925) (lf 4362575925)) (node (lf 123709890977949) (lf 11409285162) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018049) (lf 97866467393556) (lf 17249018049) (lf 17249018049))) (node (node (lf 778255) (lf 1008919577168183374) (lf 778255) (lf 778255)) (node (lf 48933166964805) (lf 7896125303430559924288) (lf 48933166964805) (lf 48933166964805)) (node (lf 134156258156740) (lf 107759119622212) (lf 134156258156740) (lf 134156258156740)) (node (lf 3391803) (lf 13153894436) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 1062968266563715108) (lf 90119)) (node (lf 6509830173) (lf 1080983770423492698) (lf 6509830173) (lf 6509830173)) (node (lf 118760746303624) (lf 7896125307828606435400) (lf 118760746303624) (lf 118760746303624)) (node (lf 7315742795) (lf 111063493050442) (lf 7315742795) (lf 7315742795))) (node (node (lf 13490004103) (lf 3441009) (lf 13153894456) (lf 13490004103)) (node (lf 11745452199) (lf 7527082315773431414812) (lf 11745452199) (lf 11745452199)) (node (lf 47834460741651) (lf 1004413776705437704) (lf 47834460741651) (lf 47834460741651)) (node (lf 9224480056519836713138) (lf 7969885227341442498568) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1224996691971768328) (lf 918841536836894748) (lf 134153572876356) (lf 1224996691971768328)) (node (lf 16376045716) (lf 900815588623450158) (lf 16376045716) (lf 16376045716)) (node (lf 66526963769417) (lf 14965735460) (lf 66526963769417) (lf 66526963769417)) (node (lf 17248985309) (lf 1062926485121630220) (lf 17248985309) (lf 17248985309))) (node (node (lf 1269787) (lf 900825483422728227) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 9150666023434607001652) (lf 565315) (lf 565315)) (node (lf 12987084341976450695200) (lf 1004421476105519154) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3440913) (lf 8707745989688981749780) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1597579) (lf 3457359) (lf 882798990016839722) (lf 1597579)) (node (lf 352291) (lf 6715425569931664982032) (lf 352291) (lf 352291)) (node (lf 8634058124478226456770) (lf 9150593976835685220424) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584194637) (lf 15839256684) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624254603) (lf 3539321) (lf 16375513144) (lf 13624254603)) (node (lf 1581201) (lf 7379562406379015110684) (lf 1581201) (lf 1581201)) (node (lf 51133264076883) (lf 122604942032908) (lf 51133264076883) (lf 51133264076883)) (node (lf 1117027414004498612) (lf 666609714423037964) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013756563) (lf 878307492130979886) (lf 13288407110) (lf 12013756563)) (node (lf 35737953558581) (lf 7527091336166825705524) (lf 35737953558581) (lf 35737953558581)) (node (lf 67626072694859) (lf 120959097602084) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105595) (lf 8117477196528920117260) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 112713432342661) (lf 1080963973643927606) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925349) (lf 122610311200824) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 11140382756) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 134151828045866) (lf 13221568645)) (node (lf 15503515783) (lf 7379562399781945344016) (lf 15503515783) (lf 15503515783)) (node (lf 12249124496039062568972) (lf 8265123242996786741326) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16175194347) (lf 1099000919121363032) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787525) (lf 878301992559493136) (lf 972888576092618812) (lf 112709673787525)) (node (lf 133603213631667) (lf 7896125283639350624284) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045637) (lf 9396019212) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 1098955282677268492) (lf 2039929) (lf 2039929))) (node (node (lf 12147925139) (lf 900827139937992756) (lf 9003074068540780544074) (lf 12147925139)) (node (lf 138001260109979) (lf 8265006135112823734324) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555817045) (lf 1062972118746890278) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658034801) (lf 8707854071681992327180) (lf 8658034801) (lf 8658034801))) (node (node (lf 720662262378037388) (lf 112161125466188) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 127007486189767) (lf 1008908577555513402) (lf 127007486189767) (lf 127007486189767)) (node (lf 7852597349) (lf 129757338239036) (lf 7852597349) (lf 7852597349)) (node (lf 3408175) (lf 107756703383588) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 8707746006181656166450) (lf 11208417415)) (node (lf 4093992997) (lf 963849490866536464) (lf 4093992997) (lf 4093992997)) (node (lf 1062970472097464460) (lf 860264503768612872) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 17248952557) (lf 972852292208590856) (lf 17248952557) (lf 17248952557))) (node (node (lf 9731956871) (lf 1008913528579162128) (lf 7453376426261984362564) (lf 9731956871)) (node (lf 64324987412501) (lf 7527082325669036064814) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116066455) (lf 122605479100436) (lf 135804116066455) (lf 135804116066455)) (node (lf 140754200461528) (lf 76969840934924) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 12282159239) (lf 1080971125167358006) (lf 9002984000946279481426) (lf 12282159239)) (node (lf 532543) (lf 9150503893848021368884) (lf 532543) (lf 532543)) (node (lf 15101305037) (lf 1062954526829281322) (lf 15101305037) (lf 15101305037)) (node (lf 3162371) (lf 882786895388934164) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 1117005970372755534) (lf 1319055) (lf 1319055)) (node (lf 48933166964745) (lf 9150503900445091135552) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1099000917779185732) (lf 6912794663) (lf 6912794663)) (node (lf 3350935) (lf 1098986069003108388) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424585) (lf 129749620686884) (lf 77978150488493595035746308)) (node (lf 1319069) (lf 1117015865977405536) (lf 1319069) (lf 1319069)) (node (lf 58829174317131) (lf 9150503904843137646664) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846266603) (lf 1099000918181838922) (lf 16846266603) (lf 16846266603))) (node (node (lf 13490004101) (lf 3539313) (lf 107759119401016) (lf 13490004101)) (node (lf 16040452263) (lf 8855247889082935050268) (lf 16040452263) (lf 16040452263)) (node (lf 63228026183699) (lf 945860934235734024) (lf 63228026183699) (lf 63228026183699)) (node (lf 66528305913909) (lf 120955406614536) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 720655664502898824) (lf 107212853379100) (lf 9002956971651933814852) (lf 720655664502898824)) (node (lf 65424633258023) (lf 9150485876150976970798) (lf 65424633258023) (lf 65424633258023)) (node (lf 136904298930391) (lf 122608700391460) (lf 136904298930391) (lf 136904298930391)) (node (lf 140754267570412) (lf 107761535320076) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 3959644179) (lf 918839888039215168) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 8265006136212335362102) (lf 1614019) (lf 1614019)) (node (lf 1153045214564942040) (lf 14965768248) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522835) (lf 111060607123476) (lf 3522835) (lf 3522835)))) (node (node (node (lf 872488965) (lf 3227987) (lf 972870983906459690) (lf 872488965)) (node (lf 1466531) (lf 7527082309176361648144) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 981896874993287244) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726093) (lf 16375513183) (lf 15906726093) (lf 15906726093))) (node (node (lf 13624369291) (lf 3359103) (lf 1098999263142838328) (lf 13624369291)) (node (lf 131954281660560) (lf 8265006121918684200988) (lf 131954281660560) (lf 131954281660560)) (node (lf 51132995625029) (lf 860285394758287372) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798679) (lf 81373255860236) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 927848737299611694) (lf 9002956972751445442630) (lf 1220629)) (node (lf 1405158271937331252) (lf 7084387492795500675124) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 138003542139091) (lf 129757338239012) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105535) (lf 118756651761676) (lf 2105535) (lf 2105535))) (node (node (lf 51131384569869) (lf 918844286085726280) (lf 51131384569869) (lf 51131384569869)) (node (lf 918844288368394372) (lf 9150666024534118629430) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925351) (lf 134153237332024) (lf 1925351) (lf 1925351)) (node (lf 3178789) (lf 11408850980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 882786900221427845) (lf 3473755) (lf 8707854088174666743850) (lf 882786900221427845)) (node (lf 1400875) (lf 9150449830861283524624) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 1008923970718318676) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943791) (lf 5460866824533992112136) (lf 16040943791) (lf 16040943791))) (node (node (lf 7526974222789667537028) (lf 878307490117713936) (lf 852028) (lf 7526974222789667537028)) (node (lf 8929061900174174208146) (lf 9150503880653881835548) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726248130400632900) (lf 1004423672578670604) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305946681) (lf 7231889365801174908940) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147925125) (lf 981883680853491747) (lf 134154512400466) (lf 12147925125)) (node (lf 1126004372998013082) (lf 7600959377255090946100) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 51133398294557) (lf 105014769451050) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 765693303332306964) (lf 8657969217) (lf 8657969217))) (node (node (lf 990878240020267148) (lf 1008918479804039244) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 118211393151111) (lf 900825484228100160) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315693637) (lf 909834883244310596) (lf 7315693637) (lf 7315693637)) (node (lf 3326259) (lf 129749620293668) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1122313) (lf 3260771) (lf 11946229810) (lf 1122313)) (node (lf 7315365931) (lf 1116971880478834704) (lf 7315365931) (lf 7315365931)) (node (lf 12322920488879339945998) (lf 122604673597448) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 972852292208754696) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892706443) (lf 1116999919636250640) (lf 8117459212916736180292) (lf 13892706443)) (node (lf 31339638464533) (lf 8264952088618760306734) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061472918) (lf 12819005460) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2056435) (lf 945832893065134092) (lf 2056435) (lf 2056435))) (node (node (lf 14563860629) (lf 918836589504331834) (lf 1098993765584797778) (lf 14563860629)) (node (lf 1581247) (lf 963869282075836468) (lf 1581247) (lf 1581247)) (node (lf 794719) (lf 122607492333618) (lf 794719) (lf 794719)) (node (lf 3285391) (lf 81370840236052) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 123151745450019) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 1008911876090396736) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 14966898758) (lf 16577781927) (lf 16577781927)) (node (lf 3473729) (lf 1062958370958917668) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3244363) (lf 11140562982) (lf 1335429)) (node (lf 1319057) (lf 7379400270195359711248) (lf 1319057) (lf 1319057)) (node (lf 99740291233316286277107722) (lf 981894675970031688) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040943787) (lf 14497079384) (lf 16040943787) (lf 16040943787))) (node (node (lf 13490069641) (lf 3277173) (lf 972886377069330488) (lf 13490069641)) (node (lf 131403384971407) (lf 819740899725983772) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020455122562727954) (lf 74773770788872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724904574675183108148) (lf 7969939270536971042824) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 5570453523) (lf 1008895937198424092) (lf 990899677141106756) (lf 5570453523)) (node (lf 100617327796375) (lf 963865983540953134) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 122609103093796) (lf 16711885015) (lf 16711885015)) (node (lf 140753864851676) (lf 882782499758440460) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 12550643867) (lf 927848738507571264) (lf 12550643867) (lf 12550643867)) (node (lf 1613893) (lf 8265042165009354391606) (lf 1613893) (lf 1613893)) (node (lf 1153045214564909216) (lf 122608834625592) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3293461) (lf 120956211920916) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1098971775351881770) (lf 1409392645)) (node (lf 10847144912193109418018) (lf 8264952072126085890064) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 42336231399437) (lf 8043744298613848326220) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1004423677276291154) (lf 15906676941) (lf 15906676941))) (node (node (lf 1946296333) (lf 3473791) (lf 972885277557686332) (lf 1946296333)) (node (lf 63225878437907) (lf 7600959364060951412764) (lf 63225878437907) (lf 63225878437907)) (node (lf 46734814781461) (lf 105012756185100) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 801717702841630732) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190509573) (lf 981891932828155950) (lf 118760812511306) (lf 46731190509573)) (node (lf 33539064487979) (lf 8264979113515059462196) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855819) (lf 122606687027238) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056383) (lf 134149814779916) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663781805736280076) (lf 109964249694280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630279) (lf 8043645209526441345082) (lf 1630279) (lf 1630279)) (node (lf 1990891) (lf 122608834625596) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 93465468026916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3277149) (lf 1062947375842525234) (lf 4764803079)) (node (lf 129205167055019) (lf 8265042144118633463824) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871693) (lf 1080983764853276756) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855513644349823500462) (lf 7453115184498247565320) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095555379332) (lf 927831143100301328) (lf 990907372917112892) (lf 918820095555379332)) (node (lf 31339638579237) (lf 1080949679992766492) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151174) (lf 1062972117002059788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 8117333081340843999244) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838659603) (lf 1116999922052169780) (lf 134154915053656) (lf 5838659603)) (node (lf 35738222026781) (lf 8265042163909842763828) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555702301) (lf 891817740988891178) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105569) (lf 1062930883167944724) (lf 2105569) (lf 2105569))) (node (node (lf 778273) (lf 113262784577614) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 8855337980866691924032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 945863680263340100) (lf 6778560549) (lf 6778560549)) (node (lf 3178809) (lf 120952453562404) (lf 3178809) (lf 3178809)))) (node (node (node (lf 9740205138888510980100) (lf 3211625) (lf 491576) (lf 9740205138888510980100)) (node (lf 7315169293) (lf 6641611578635998052380) (lf 7315169293) (lf 7315169293)) (node (lf 1071978770998051014) (lf 1004400582565707784) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 74773770502152) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 819744752848519196) (lf 8117477227315245695044) (lf 7600842263877932630150)) (node (lf 64325524299813) (lf 9150404811357684154414) (lf 64325524299813) (lf 64325524299813)) (node (lf 48934106603593) (lf 1062954525352886292) (lf 48934106603593) (lf 48934106603593)) (node (lf 16846315739) (lf 1062926485121597452) (lf 16846315739) (lf 16846315739))) (node (node (lf 14563844233) (lf 107214866645050) (lf 14563844233) (lf 14563844233)) (node (lf 1581121) (lf 1116991671688134708) (lf 1581121) (lf 1581121)) (node (lf 1843423) (lf 882803389875388466) (lf 1843423) (lf 1843423)) (node (lf 3482023) (lf 972858889278554132) (lf 3482023) (lf 3482023))) (node (node (lf 1564823) (lf 131954482479188) (lf 1564823) (lf 1564823)) (node (lf 119310502125765) (lf 9150548936441364922432) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642341) (lf 1004423676470984774) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178821) (lf 14764703780) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 1098993765584617508) (lf 155653)) (node (lf 1318945) (lf 1117010368419266646) (lf 1318945) (lf 1318945)) (node (lf 972888033719779464) (lf 9150666030031676768320) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 13282196226605860044872) (lf 13556768842) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 9731907719) (lf 3244397) (lf 134148203708472) (lf 9731907719)) (node (lf 11142112669538808283150) (lf 6862999529118679597084) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1728595) (lf 891817738707189768) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 8117450172732132589576) (lf 16846315731) (lf 16846315731))) (node (node (lf 1224988445433233416) (lf 878307490923020316) (lf 120959433146436) (lf 1224988445433233416)) (node (lf 16376045746) (lf 9150449847353957941294) (lf 16376045746) (lf 16376045746)) (node (lf 53332287332425) (lf 105015306240036) (lf 53332287332425) (lf 53332287332425)) (node (lf 16846332125) (lf 972854491232043020) (lf 16846332125) (lf 16846332125))) (node (node (lf 118757323341960) (lf 1080966176089964602) (lf 118757323341960) (lf 118757323341960)) (node (lf 11806492703664705568800) (lf 9150566944242804670516) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 12987084341976450695256) (lf 11946156082) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3326217) (lf 7748515297854340235284) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3490125) (lf 801734195918815274) (lf 1597575)) (node (lf 15101075617) (lf 6641611572038928285712) (lf 15101075617) (lf 15101075617)) (node (lf 129207314784459) (lf 8265105225299742343240) (lf 129207314784459) (lf 129207314784459)) (node (lf 1941613) (lf 1564776) (lf 1941613) (lf 1941613))) (node (node (lf 9597722763) (lf 3449251) (lf 14764703800) (lf 9597722763)) (node (lf 12953444497) (lf 8264979100320919928860) (lf 12953444497) (lf 12953444497)) (node (lf 1089988771729391762) (lf 860268902083624972) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712114405) (lf 1062924286098735112) (lf 16712114405) (lf 16712114405))) (node (node (lf 14161191059) (lf 837765199141748782) (lf 115462009143366) (lf 14161191059)) (node (lf 1107989974220161174) (lf 6863008549512073887796) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117015867454570696) (lf 122609640030244) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 974959) (lf 7969885229540465754124) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 981890282822516800) (lf 14698111115) (lf 14698111115)) (node (lf 97926681115941660810297348) (lf 9150503894947532996662) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942187) (lf 122609640030264) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 9002956945263654748180) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3473751) (lf 115460130095146) (lf 4630814725)) (node (lf 15503581351) (lf 819734302656217104) (lf 15503581351) (lf 15503581351)) (node (lf 51132458639373) (lf 9150593979034708475980) (lf 51132458639373) (lf 51132458639373)) (node (lf 7584211023) (lf 1099000918718709842) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787531) (lf 783715955024183312) (lf 972886377069330492) (lf 112709673787531)) (node (lf 133602945179827) (lf 9150485866255372320796) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610181) (lf 909832137485139980) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 972854491231846412) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371454885892) (lf 837768497676632116) (lf 8117513259410799607882) (lf 83418980840616371454885892)) (node (lf 94905178124558541550600218) (lf 864790090139303988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956933029609626) (lf 1004418176765280294) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1958079) (lf 972854492306014220) (lf 1958079) (lf 1958079))) (node (node (lf 121506840682645) (lf 1117002671837872200) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821732469624815622) (lf 918836584202731578) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8929278100447367282850) (lf 122609640030268) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 972875381952888868) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355786375) (lf 3473761) (lf 1098976173398392882) (lf 13355786375)) (node (lf 1053937981793255562) (lf 9150503874056812068880) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1062970472097464516) (lf 8265123247394833252438) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1657395039200723048) (lf 81372987424776) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 1098997064119550012) (lf 5301739535)) (node (lf 64325524299827) (lf 6715425586424339398702) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748119) (lf 860280997248581652) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058410315284696) (lf 7453286323483111211020) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1761431) (lf 107214598209590) (lf 16375513192) (lf 1761431)) (node (lf 35738221977629) (lf 8043699249423435006004) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853197) (lf 1004418177033715754) (lf 14832853197) (lf 14832853197)) (node (lf 17248952545) (lf 7969795161945964691476) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 1008919579315667022) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57729259987013) (lf 8043699256020504772672) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892455) (lf 1062957277017636932) (lf 1892455) (lf 1892455)) (node (lf 3473723) (lf 945863679390810148) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 1098997064119549988) (lf 155655)) (node (lf 4362346513) (lf 1117012567442522202) (lf 4362346513) (lf 4362346513)) (node (lf 118760746287240) (lf 8043699260418551283784) (lf 118760746287240) (lf 118760746287240)) (node (lf 7315742763) (lf 1062960575552520266) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731907717) (lf 3457393) (lf 945863679390810168) (lf 9731907717)) (node (lf 11745452175) (lf 7600869292068403839004) (lf 11745452175) (lf 11745452175)) (node (lf 63228026200147) (lf 12818907144) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007157) (lf 111059801817096) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 927831143905607708) (lf 7969939303522319876164) (lf 9731956877)) (node (lf 1499191) (lf 7896107279136445759534) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584173128) (lf 12818284580) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 17248919773) (lf 1098955282677465100) (lf 17248919773) (lf 17248919773))) (node (node (lf 1946378251) (lf 900825483422752832) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 7379562420672666271798) (lf 581699) (lf 581699)) (node (lf 12987084341976450662432) (lf 1062954527366152242) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3457297) (lf 9002893894868871446548) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1597587) (lf 3490127) (lf 11408965674) (lf 1597587)) (node (lf 417827) (lf 6862999522521609830416) (lf 417827) (lf 417827)) (node (lf 8043708269824413548682) (lf 9150666034429723279432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429734148749317144652) (lf 15838576735) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 11476787339) (lf 3187075) (lf 990907372917112888) (lf 11476787339)) (node (lf 1974465) (lf 7527136358968959959068) (lf 1974465) (lf 1974465)) (node (lf 48933972369477) (lf 1004393985764278284) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 666609714691473420) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 900827139535339566) (lf 129755660517446) (lf 14161240211)) (node (lf 66524279136309) (lf 819754093865517108) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 122610311200804) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105591) (lf 8707773006888699510796) (lf 2105591) (lf 2105591))) (node (node (lf 33537050976269) (lf 1080969474624847936) (lf 33537050976269) (lf 33537050976269)) (node (lf 125907571875973) (lf 1116992771199762486) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990885) (lf 12818645048) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 93462246801444) (lf 3473695) (lf 3473695)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 8117513241818613563434) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 7527136352371890192400) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285601153036) (lf 8855419053356566134862) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175194343) (lf 129755190755432) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479126669) (lf 837759150552727568) (lf 14093533244) (lf 112710479126669)) (node (lf 6863008549520194945170) (lf 8043699236229295472668) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995510293) (lf 14966423564) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528440295481) (lf 91268860657676) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99516339626131) (lf 918841538447507508) (lf 120960372670546) (lf 99516339626131)) (node (lf 855786745484361882) (lf 8855301945472603127860) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332555817037) (lf 1099000915765919782) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658034785) (lf 1062926485121990668) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117288054694580748428) (lf 112163272949836) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 113812943986823) (lf 1080966172667183162) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047258181) (lf 134155384815676) (lf 7047258181) (lf 7047258181)) (node (lf 3457327) (lf 458788) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 108863597101106) (lf 13355901063)) (node (lf 2885984269) (lf 981863889644453904) (lf 2885984269) (lf 2885984269)) (node (lf 8707854107422429315212) (lf 1004379691844468744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 140753663541484) (lf 93467615510536) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11745239183) (lf 1080953530431176720) (lf 108864805060676) (lf 11745239183)) (node (lf 33538930286629) (lf 7600869301964008489006) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076798002144061571270) (lf 1004410478975811604) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2056315) (lf 882782497342423052) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 864793393975787578) (lf 990907373722501202) (lf 14429642887)) (node (lf 516155) (lf 927840484922605620) (lf 516155) (lf 516155)) (node (lf 15101304989) (lf 1062972119015325738) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 9932570644) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 117660831105108) (lf 1564833) (lf 1564833)) (node (lf 57729259986953) (lf 927847081992372288) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1004413780866187334) (lf 16040911047) (lf 16040911047)) (node (lf 3375425) (lf 909835981346619428) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1106053) (lf 3457353) (lf 134148204068900) (lf 1106053)) (node (lf 10805813393) (lf 1117024662070427760) (lf 10805813393) (lf 10805813393)) (node (lf 58829174300683) (lf 8855365006862502707272) (lf 58829174300683) (lf 58829174300683)) (node (lf 15906726091) (lf 14094426194) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490004101) (lf 3424627) (lf 1098986069003108408) (lf 13490004101)) (node (lf 16040452239) (lf 9150395794262824747036) (lf 16040452239) (lf 16040452239)) (node (lf 102158438020456222141603906) (lf 1004418174752014344) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13724918087124272316468) (lf 9127657480) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 1204243) (lf 963877533110681628) (lf 8117540277710028996676) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 918829987132964910) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272279) (lf 108864469516324) (lf 15101272279) (lf 15101272279)) (node (lf 140754267570396) (lf 7748515293456293724172) (lf 140754267570396) (lf 140754267570396))) (node (node (lf 6107389979) (lf 918839882200670272) (lf 6107389979) (lf 6107389979)) (node (lf 1630403) (lf 8855301946572114755638) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764448) (lf 107764957872184) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3178773) (lf 8707773011286746021908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409359877) (lf 3277139) (lf 990885382684377130) (lf 1409359877)) (node (lf 6778429477) (lf 7600869285471334072336) (lf 6778429477) (lf 6778429477)) (node (lf 1679437) (lf 1008918473160163404) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 16376389748) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624500363) (lf 3383707) (lf 891820483057057852) (lf 13624500363)) (node (lf 1466419) (lf 8855301932278463594524) (lf 1466419) (lf 1466419)) (node (lf 64327672045651) (lf 1004400582834143244) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 7748299120674179547148) (lf 7986667575) (lf 7986667575))) (node (node (lf 29139004465171) (lf 95668451049518) (lf 972886378143219782) (lf 29139004465171)) (node (lf 1405189058262908980) (lf 7379535397975390371892) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 121510733439131) (lf 134153237332004) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056439) (lf 120955675049996) (lf 2056439) (lf 2056439))) (node (node (lf 85835946946058649289785356) (lf 918844288233209928) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 8412634141899923931268) (lf 7379562422871689527354) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990887) (lf 134155384815672) (lf 1990887) (lf 1990887)) (node (lf 3195173) (lf 945849385739436068) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3490139) (lf 97860561862706) (lf 1105927)) (node (lf 3959808043) (lf 7527172381168909221904) (lf 3959808043) (lf 3959808043)) (node (lf 112713566560397) (lf 1080981565829988436) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040911055) (lf 630578717038575624) (lf 16040911055) (lf 16040911055))) (node (node (lf 918813498284261508) (lf 900827137522073616) (lf 15838576700) (lf 918813498284261508)) (node (lf 8929061901273685835922) (lf 927827290783072284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 105012756545548) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66527500640313) (lf 93467883945996) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 99516339626117) (lf 981891933230809140) (lf 120960775323736) (lf 99516339626117)) (node (lf 9224227823600260169882) (lf 900818887158333492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398229021) (lf 122606955495466) (lf 51133398229021) (lf 51133398229021)) (node (lf 8657838145) (lf 81367618846740) (lf 8657838145) (lf 8657838145))) (node (node (lf 990879889489035404) (lf 1080976073842098252) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127007486173319) (lf 7896107289032050409536) (lf 127007486173319) (lf 127007486173319)) (node (lf 7315693605) (lf 13154902084) (lf 7315693605) (lf 7315693605)) (node (lf 3408183) (lf 134148203675684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 40133315338247) (lf 3309923) (lf 134152364916786) (lf 40133315338247)) (node (lf 7315218445) (lf 8265105194513416765456) (lf 7315218445) (lf 7315218445)) (node (lf 12322920488879339913230) (lf 1004393985495842824) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7718199347) (lf 882780298319200264) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 783715955829489692) (lf 111063828348996) (lf 11745222791)) (node (lf 64325255864357) (lf 9150395804158429397038) (lf 64325255864357) (lf 64325255864357)) (node (lf 9076798001593970114710) (lf 9932890132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056427) (lf 972854491232010252) (lf 2056427) (lf 2056427))) (node (node (lf 14563860617) (lf 918841538850160698) (lf 9003002018643323879512) (lf 14563860617)) (node (lf 1564859) (lf 981883680853753908) (lf 1564859) (lf 1564859)) (node (lf 778331) (lf 105015306321970) (lf 778331) (lf 778331)) (node (lf 3293443) (lf 1062930883168108564) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 123156241842260) (lf 1564827) (lf 1564827)) (node (lf 57730333745161) (lf 1080969471202066496) (lf 57730333745161) (lf 57730333745161)) (node (lf 15503777959) (lf 945864786217418822) (lf 15503777959) (lf 15503777959)) (node (lf 3506497) (lf 13556596772) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 107763280150566) (lf 1597573)) (node (lf 1581217) (lf 7526974222785304559632) (lf 1581217) (lf 1581217)) (node (lf 99740291233317385788735498) (lf 1008916274136907848) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250187) (lf 14496292952) (lf 16846250187) (lf 16846250187))) (node (node (lf 1646729) (lf 3309941) (lf 108858631045176) (lf 1646729)) (node (lf 8781505959233624260750) (lf 7084387479601361141788) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222074355730) (lf 1062954524547579912) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087123332661300) (lf 8117513223126915891208) (lf 13724918087123332661300) (lf 13724918087123332661300))) (node (node (lf 82814444134824463330082835) (lf 1008913529384468508) (lf 8707854102468317904964) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 981880382318870574) (lf 135801968418983) (lf 135801968418983)) (node (lf 136904298930377) (lf 1564708) (lf 136904298930377) (lf 136904298930377)) (node (lf 1056891) (lf 8707745985290935238668) (lf 1056891) (lf 1056891))) (node (node (lf 14698127515) (lf 105558753935395) (lf 14698127515) (lf 14698127515)) (node (lf 46734412161093) (lf 9150485880549023481910) (lf 46734412161093) (lf 46734412161093)) (node (lf 843877) (lf 122609103093816) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 9932963860) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483134469) (lf 3490133) (lf 107763548586026) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 8855247882485865283600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59929625469003) (lf 8265105227498765598796) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080994218402152652) (lf 115461539561554) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42333143965709) (lf 3506559) (lf 990899676335603772) (lf 42333143965709)) (node (lf 92487031301390908245950482) (lf 900805693018800156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 122604942229516) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 76969572335628) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801187861) (lf 1008901984982138926) (lf 120959835799626) (lf 46732801187861)) (node (lf 32439015923739) (lf 9150422829054728552500) (lf 32439015923739) (lf 32439015923739)) (node (lf 120410684874907) (lf 1004410480183771174) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 7969939272735994298380) (lf 2023663) (lf 2023663))) (node (node (lf 86322065875085) (lf 963880284506996808) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 8265006138411358617658) (lf 47834058006599) (lf 47834058006599)) (node (lf 1925315) (lf 122609103093820) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1098971775351734308) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3318163) (lf 1098976173398360114) (lf 4765048839)) (node (lf 129204361715851) (lf 8855337954478412857360) (lf 129204361715851) (lf 129204361715851)) (node (lf 130306960629957) (lf 1117012562409111636) (lf 130306960629957) (lf 130306960629957)) (node (lf 1974385) (lf 76974940848136) (lf 1974385) (lf 1974385))) (node (node (lf 1171471) (lf 927848735286345744) (lf 1098993765584617532) (lf 1171471)) (node (lf 31339638579221) (lf 1116978477548601372) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 1099000914021089292) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554777) (lf 765688909446594572) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 5838921751) (lf 878307492667850806) (lf 14764802140) (lf 5838921751)) (node (lf 4094124085) (lf 8855337974269622157364) (lf 4094124085) (lf 4094124085)) (node (lf 51132995575837) (lf 909832139498405930) (lf 51132995575837) (lf 51132995575837)) (node (lf 2105537) (lf 93468420816916) (lf 2105537) (lf 2105537))) (node (node (lf 221207) (lf 963883583041880142) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 9150485886046581620800) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443613413) (lf 1004418178778546244) (lf 16443613413) (lf 16443613413)) (node (lf 3211577) (lf 6979813412) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1188989884648439812) (lf 3309929) (lf 115454224334904) (lf 1188989884648439812)) (node (lf 7315365901) (lf 7379481341585722294300) (lf 7315365901) (lf 7315365901)) (node (lf 999912930287337614) (lf 105012487716872) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 7305793433487435923464) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 878301993364799516) (lf 8707773037675025088580) (lf 1187857)) (node (lf 64325524299797) (lf 837765193840148526) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426882133) (lf 1099000914557960212) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315707) (lf 1098955282677432332) (lf 16846315707) (lf 16846315707))) (node (node (lf 14563942537) (lf 963877535123947578) (lf 14563942537) (lf 14563942537)) (node (lf 11806208975238779568160) (lf 8043744285419708792884) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1827035) (lf 1004410480989077554) (lf 1827035) (lf 1827035)) (node (lf 3383707) (lf 1098959680723976212) (lf 3383707) (lf 3383707))) (node (node (lf 1826967) (lf 136352529055828) (lf 1826967) (lf 1826967)) (node (lf 110514274869385) (lf 8265123235300205346880) (lf 110514274869385) (lf 110514274869385)) (node (lf 66528037642313) (lf 108864469794886) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195205) (lf 852004) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 990910671452045348) (lf 286725)) (node (lf 2214830097) (lf 1008926174237950042) (lf 2214830097) (lf 2214830097)) (node (lf 110514207752328) (lf 7600977402648716738632) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196226605860028488) (lf 14966931530) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1122439) (lf 3285391) (lf 891820483057057848) (lf 1122439)) (node (lf 11142328850567594852366) (lf 7084360458003596869660) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 50033618231379) (lf 1004411577682149384) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846315699) (lf 9002893888271801679880) (lf 16846315699) (lf 16846315699))) (node (node (lf 1224996691971784716) (lf 900827138327379996) (lf 13154189380) (lf 1224996691971784716)) (node (lf 134152566751380) (lf 7527172397661583638574) (lf 134152566751380) (lf 134152566751380)) (node (lf 66526963769429) (lf 122607492284452) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846266589) (lf 990868890009960460) (lf 16846266589) (lf 16846266589))) (node (node (lf 118757994446984) (lf 1080971125435793466) (lf 118757994446984) (lf 118757994446984)) (node (lf 140750441922720) (lf 8855446060660679245876) (lf 140750441922720) (lf 140750441922720)) (node (lf 12986944728738600517664) (lf 14966734898) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375377) (lf 7969876226739257507860) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1204363) (lf 3359055) (lf 801734196187250730) (lf 1204363)) (node (lf 303139) (lf 7379481334988652527632) (lf 303139) (lf 303139)) (node (lf 120410282221707) (lf 9150548940839411433544) (lf 120410282221707) (lf 120410282221707)) (node (lf 62129722712141) (lf 852063) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10403029131) (lf 3473785) (lf 852024) (lf 10403029131)) (node (lf 16174817455) (lf 8855274910680699322396) (lf 16174817455) (lf 16174817455)) (node (lf 1089990970752647314) (lf 1004384090159480844) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16712114357) (lf 666609713080860684) (lf 16712114357) (lf 16712114357))) (node (node (lf 12013723795) (lf 878304193596047406) (lf 118760544075846) (lf 12013723795)) (node (lf 1107989974220062870) (lf 7084369478396991160372) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1794139) (lf 118760074313764) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 891789699013197836) (lf 909407) (lf 909407))) (node (node (lf 14698373275) (lf 981891934036115520) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115943859833552900) (lf 981884780365381686) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 118760074313784) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 8117540251321749930004) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 11409358890) (lf 9463472261)) (node (lf 12282290311) (lf 9150404794865009737744) (lf 12282290311) (lf 12282290311)) (node (lf 59928551661581) (lf 981897974504915022) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584210991) (lf 118760074444888) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093899) (lf 878297594512916496) (lf 108858631045180) (lf 112710479093899)) (node (lf 133603213615283) (lf 7600977378459460927516) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972254741) (lf 1004413776973873164) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 990868890009763852) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182981059645553156100) (lf 878304193998700596) (lf 8707854105766852788298) (lf 10182981059645553156100)) (node (lf 102816351084699) (lf 7896071253637961613364) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 1004421475300212774) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445859000902036996286) (lf 8707836057283482812428) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 927853684363739212) (lf 121506840682637) (lf 121506840682637)) (node (lf 98531217821735768159698950) (lf 8043699252721969889338) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876069) (lf 122610311200828) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 1098976173398310948) (lf 3457325) (lf 3457325)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 107764085456946) (lf 11208351879)) (node (lf 1053944578863022218) (lf 8043708236831480463376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 990904631520952460) (lf 9150593984532266614870) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1657395039200706664) (lf 882780298319003656) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 5301985295) (lf 981891930814890000) (lf 1062970465587003452) (lf 5301985295)) (node (lf 29140480991253) (lf 7084360467899201519662) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804250415303) (lf 860285395295158292) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905708437720) (lf 97865930522636) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282159251) (lf 981891933365026870) (lf 134156257230956) (lf 12282159251)) (node (lf 4362575901) (lf 8265060178308352278580) (lf 4362575901) (lf 4362575901)) (node (lf 121510733389981) (lf 990896932791222314) (lf 121510733389981) (lf 121510733389981)) (node (lf 17248952513) (lf 9002812830075578630164) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319067) (lf 1080977171206242382) (lf 1319067) (lf 1319067)) (node (lf 40136939708425) (lf 8265060184905422045248) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1062972120760156228) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 972885277557686308) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286727) (lf 3293511) (lf 1062970465587003428) (lf 286727)) (node (lf 6509830161) (lf 1080987066810892384) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 8265060189303468556360) (lf 1663051) (lf 1663051)) (node (lf 7181262891) (lf 1062972121162809418) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731907717) (lf 3482023) (lf 972885277557686328) (lf 9731907717)) (node (lf 16040452267) (lf 810733700471226396) (lf 16040452267) (lf 16040452267)) (node (lf 50033483997203) (lf 9127583752) (lf 50033483997203) (lf 50033483997203)) (node (lf 66528306159701) (lf 115457848393736) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 9731940489) (lf 927848736091652124) (lf 8117513256112264724548) (lf 9731940489)) (node (lf 31339772796967) (lf 8265042160611307880494) (lf 31339772796967) (lf 31339772796967)) (node (lf 12691792317210438565960) (lf 14965768228) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443613405) (lf 7305793435686459179020) (lf 16443613405) (lf 16443613405))) (node (node (lf 3959660571) (lf 900827140743299136) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 7527136373262611120182) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 1099000916571226162) (lf 141302345474265) (lf 141302345474265)) (node (lf 3490065) (lf 108861583835156) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 1062942977796014122) (lf 7158066364012550996100)) (node (lf 1368227) (lf 7084360451406527102992) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 927853679062138956) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177963) (lf 15839518828) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624270987) (lf 3219847) (lf 1098993765584617528) (lf 13624270987)) (node (lf 1974417) (lf 864776895999770652) (lf 1974417) (lf 1974417)) (node (lf 64327403610195) (lf 860280996711710732) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 7231790286609372577804) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161436819) (lf 918829992434565166) (lf 134153707094086) (lf 14161436819)) (node (lf 66524816023607) (lf 8264961099116549947444) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608357357895706) (lf 12818645028) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105583) (lf 9002920912068589207564) (lf 2105583) (lf 2105583))) (node (node (lf 51129237020685) (lf 1080971125838446656) (lf 51129237020685) (lf 51129237020685)) (node (lf 125907840311429) (lf 9150548930943806783542) (lf 125907840311429) (lf 125907840311429)) (node (lf 1876163) (lf 129755190755384) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 93462515236900) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 8117540263416377835562) (lf 13221601413)) (node (lf 1368201) (lf 864770298930003984) (lf 1368201) (lf 1368201)) (node (lf 12249124504285601103884) (lf 8855446074954330406990) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194319) (lf 134153237332072) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479093893) (lf 878304191582781456) (lf 14496235580) (lf 112710479093893)) (node (lf 8929061901273753084066) (lf 8265060165114212745244) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327672045589) (lf 1004418175020449804) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077785) (lf 765688906225369100) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312389) (lf 927848737702264884) (lf 14093713490) (lf 10537312389)) (node (lf 1126004372998078634) (lf 9150449850652492824628) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 53332555816989) (lf 860285396771553322) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034753) (lf 1098955282677825548) (lf 8658034753) (lf 8658034753))) (node (node (lf 990879889489084564) (lf 963882483530252364) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023060679) (lf 7527172407557188288576) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047258149) (lf 891820491177246788) (lf 7047258149) (lf 7047258149)) (node (lf 3506479) (lf 118753161838628) (lf 3506479) (lf 3506479)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 115460666966066) (lf 13356032135)) (node (lf 7315218469) (lf 1008885487811330064) (lf 7315218469) (lf 7315218469)) (node (lf 1062970472097415308) (lf 860268901815189512) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1990771) (lf 7969795155348894924808) (lf 1990771) (lf 1990771))) (node (node (lf 13892722831) (lf 1080971122617221136) (lf 7748524331441874059332) (lf 13892722831)) (node (lf 33538930286613) (lf 810743596075876398) (lf 33538930286613) (lf 33538930286613)) (node (lf 8191327264458147414166) (lf 891817739512496148) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255332411) (lf 909804095509299212) (lf 8255332411) (lf 8255332411))) (node (node (lf 14429905047) (lf 878307492936286266) (lf 8707854110164899299410) (lf 14429905047)) (node (lf 516151) (lf 8265069185507607035956) (lf 516151) (lf 516151)) (node (lf 14832738461) (lf 1098983323848310826) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 945837291111645204) (lf 3195139) (lf 3195139))) (node (node (lf 1826977) (lf 119857706909780) (lf 1826977) (lf 1826977)) (node (lf 57730333745221) (lf 963875879145603136) (lf 57730333745221) (lf 57730333745221)) (node (lf 16040911015) (lf 13289119814) (lf 16040911015) (lf 16040911015)) (node (lf 3408193) (lf 13288128548) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138821) (lf 3162443) (lf 1099008059235991588) (lf 1138821)) (node (lf 12953329821) (lf 6641530507245635469328) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385855918146) (lf 9150512912042392404040) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15906726059) (lf 14093639762) (lf 15906726059) (lf 15906726059))) (node (node (lf 1187977) (lf 3178869) (lf 13288128568) (lf 1187977)) (node (lf 96218744414351) (lf 7379517370382741323804) (lf 96218744414351) (lf 96218744414351)) (node (lf 102157552558725185994768402) (lf 972882532000006152) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13724918087124272185396) (lf 129751499767816) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 3422724115) (lf 981874339434151964) (lf 972885278631592004) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 8043699246124900122670) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136903762043081) (lf 122608834625572) (lf 136903762043081) (lf 136903762043081)) (node (lf 140754267504860) (lf 7969876222341210996748) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 10537361555) (lf 918841539252813888) (lf 10537361555) (lf 10537361555)) (node (lf 1663171) (lf 7527172402059630149686) (lf 1663171) (lf 1663171)) (node (lf 9445746397716005191840) (lf 122608700391480) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3195157) (lf 115458653700116) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3293523) (lf 93465468174378) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 810727103401459728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 51132458688581) (lf 1080976068271833164) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507057823949) (lf 972892981051457618) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 7453250302387237781643) (lf 3408255) (lf 13153894460) (lf 7453250302387237781643)) (node (lf 32439284441139) (lf 9150449837458353291292) (lf 32439284441139) (lf 32439284441139)) (node (lf 51132995624981) (lf 105012756152332) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 8707529812508821061644) (lf 16712130803) (lf 16712130803))) (node (node (lf 46731190509587) (lf 107214061338670) (lf 1062958370959196230) (lf 46731190509587)) (node (lf 1405189058732695604) (lf 7527109350565335220276) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 138003542139083) (lf 134155384815652) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056431) (lf 9396092940) (lf 2056431) (lf 2056431))) (node (node (lf 85837127537679366701088780) (lf 927851485340483656) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1026930679425286276) (lf 7527136375461634375738) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892547) (lf 107764957872188) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 972870983906312228) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1006706695) (lf 3539291) (lf 11945836594) (lf 1006706695)) (node (lf 90068884532267569981440010) (lf 7600959357463881646096) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130306960629963) (lf 1117010363385823316) (lf 130306960629963) (lf 130306960629963)) (node (lf 16040911023) (lf 7231754255613330292744) (lf 16040911023) (lf 16040911023))) (node (node (lf 918820095555379338) (lf 918823943845543952) (lf 16375513148) (lf 918820095555379338)) (node (lf 1482805) (lf 981870486714220572) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 122604942589964) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 7748398199865981878284) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 810733704834072708) (lf 1080971125033140276) (lf 14496366680) (lf 810733704834072708)) (node (lf 35738222026805) (lf 7896107282434980642868) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767885) (lf 882810541734133802) (lf 53332555767885) (lf 53332555767885)) (node (lf 2105593) (lf 9932406804) (lf 2105593) (lf 2105593))) (node (node (lf 270359) (lf 1117004870861127756) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 8043681241621995257920) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7852564549) (lf 13154115652) (lf 7852564549) (lf 7852564549)) (node (lf 3424567) (lf 491556) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133315338245) (lf 3342691) (lf 107756703416376) (lf 40133315338245)) (node (lf 4093943821) (lf 9150548910053085855760) (lf 4093943821) (lf 4093943821)) (node (lf 131405532717255) (lf 860280996443275272) (lf 131405532717255) (lf 131405532717255)) (node (lf 111830139851395719213236274) (lf 9127297032) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 13892706439) (lf 878297595318222876) (lf 7748542345840383574084) (lf 13892706439)) (node (lf 64325255864341) (lf 7084369475098456277038) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777753) (lf 14966489108) (lf 1777753) (lf 1777753)) (node (lf 2056411) (lf 990868890009927692) (lf 2056411) (lf 2056411))) (node (node (lf 10805747849) (lf 927843788759089210) (lf 1098999263142936668) (lf 10805747849)) (node (lf 1564855) (lf 1008905279020630068) (lf 1564855) (lf 1564855)) (node (lf 778327) (lf 122607492366386) (lf 778327) (lf 778327)) (node (lf 3318163) (lf 1098959680723943444) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 123151745450051) (lf 1826971) (lf 1826971)) (node (lf 12101532535098123534404) (lf 1116998268757901376) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1108016365720617126) (lf 1004418178912763974) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3522881) (lf 14093533220) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 108862791794726) (lf 1138823)) (node (lf 1843361) (lf 702640712344371216) (lf 1843361) (lf 1843361)) (node (lf 120410416455883) (lf 1080973869248577608) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250155) (lf 14967046232) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 3342709) (lf 990902974870536248) (lf 2885787659)) (node (lf 1581231) (lf 7379535384781250838556) (lf 1581231) (lf 1581231)) (node (lf 133605361377491) (lf 1062972116733624328) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114419) (lf 9002956938666584981512) (lf 16712114419) (lf 16712114419))) (node (node (lf 10134659219) (lf 1080971123422527516) (lf 9003002007648207601732) (lf 10134659219)) (node (lf 135801968418967) (lf 1008901980485746734) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272265) (lf 778276) (lf 15101272265) (lf 15101272265)) (node (lf 1056879) (lf 9002893890470824935436) (lf 1056879) (lf 1056879))) (node (node (lf 12550627475) (lf 105564055699520) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943860034904130) (lf 918834385179476022) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 942181) (lf 1564728) (lf 942181) (lf 942181)) (node (lf 3375389) (lf 129752305074196) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 7969876238833885413418) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 9150395787665754980368) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132458688525) (lf 9150548943038434689100) (lf 51132458688525) (lf 51132458688525)) (node (lf 1957999) (lf 1062964973599031378) (lf 1957999) (lf 1957999))) (node (node (lf 5167521805) (lf 107215269134371) (lf 107759119401020) (lf 5167521805)) (node (lf 92487031319405306755432466) (lf 7896107269240841109532) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 51133264076869) (lf 1004410478438940684) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 882782497342259212) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182836931262867980292) (lf 1008913530592428078) (lf 13556842570) (lf 10182836931262867980292)) (node (lf 67623924949035) (lf 7379562419573154644020) (lf 67623924949035) (lf 67623924949035)) (node (lf 9224371956933029675210) (lf 1004413778718703654) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2023647) (lf 8117513225325939146764) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230805) (lf 981894683016511560) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768226848834) (lf 8855301948771138011194) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925283) (lf 1564732) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 97860293378084) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9597689991) (lf 3375457) (lf 11945869362) (lf 9597689991)) (node (lf 129205167022219) (lf 9150485859658302554128) (lf 129205167022219) (lf 129205167022219)) (node (lf 121509793800333) (lf 1080987063388209236) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577380161132323242088) (lf 630578721601978376) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1140973579) (lf 89619862028304) (lf 990910671452045372) (lf 1140973579)) (node (lf 64325255864371) (lf 8265123215508996046876) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215052822) (lf 105013292859412) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956283609) (lf 9002776796880513089548) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1237139) (lf 900827140072210486) (lf 129757136912476) (lf 1237139)) (node (lf 33539064504349) (lf 9150485879449511854132) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839352759550854397980) (lf 1004413778987139114) (lf 12839352759550854397980) (lf 12839352759550854397980)) (node (lf 17249018097) (lf 8707628896098669903892) (lf 17249018097) (lf 17249018097))) (node (node (lf 221199) (lf 981897979403911246) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 7600977398250670227520) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676933) (lf 1004421477313478724) (lf 15906676933) (lf 15906676933)) (node (lf 3277113) (lf 129749620326436) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1188989885118226438) (lf 3342697) (lf 118753161871416) (lf 1188989885118226438)) (node (lf 1351139264657915916) (lf 7527055294175667142684) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 1071978770998050958) (lf 122604673761288) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 107761266884616) (lf 16443662515) (lf 16443662515))) (node (node (lf 9346855575561) (lf 837759151358033948) (lf 9002920942854914785348) (lf 9346855575561)) (node (lf 64324987297813) (lf 7379562416274619760686) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287348809) (lf 122606686879780) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846250203) (lf 882782497342455820) (lf 16846250203) (lf 16846250203))) (node (node (lf 87970997764232) (lf 981891933633462330) (lf 87970997764232) (lf 87970997764232)) (node (lf 11806492703664705601592) (lf 8265105214304626065460) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1827031) (lf 891817741525762098) (lf 1827031) (lf 1827031)) (node (lf 3178761) (lf 7305793440084505690132) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 981902379597906006) (lf 1564815) (lf 1564815)) (node (lf 119310502125705) (lf 9150566950839874437184) (lf 119310502125705) (lf 119310502125705)) (node (lf 13282196226605860044900) (lf 1062972120894373958) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227973) (lf 15838576676) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p34413 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x171293ec37702c60c8293dc8631147229445152798ae6082c2ac8588a4ef0a2c1314f2f8872111c7974e9d9f52447c25d917097831cb439a8710956f0e2c02181431d3a0e92252c68909492aa65e08ab706b22aa293ac57f0d860f3c279527399fa391425d8deaa1bb3df486e84bb2181129609784a49d5b3c0c75684bb1dfd49c62b987550b1247bc1c1526f93620d6c4c4526d809a1efa935c57b0a3e087c3ad8596a353013c8d4435186ea0d42934c1e703e205fa3e1c7eb0f850ee622883b8a4cf07bc0fe817ea4cb4964931c21303e2073a930c125094d497e16a802f04b2068c1a9525d8afa15fc250525b8be617bc3a342bd845a0af292cc21302fd2f061b083671781495e1cc81250949495637c8350a3cb1d648f252538eba0e1a928c3990949493e2f3805b0c0601f4926c87d0f0721743c1524b8436061a8ddc373043a0e1a3e4d1bb0f9149260718288a48f08542b7924286a70dd41a9524586ea1be41a9524383360742920c621016a099a89ac5cd0c053d2e32b86530b890e861c583a08b371d942cd4f2b94aa02ec55c4f1d9e3a445c1f690f09e3b0fcc1f391349e233c4478e8f1908723d2a78ecf111e5610dc78e4f2d87e617341d24f2b887a3c467968f2b08863c4291fc7350e561ba291ec16509e148ee1ba867b0cfe0d5288ec43f0876447291cc1e703e2060291bc3750cf619fc1a752358ba60e9a401c85d100548ce0f381f1030d3a8e8cc81428f3721743cd4e9d900a1e763f5879c9d0b3a7475184b91d0948c609e81b88ed3141c2c4422586e61da41128386908b15dc413882b116a223c3c38845020e075c26f522f8eba1c5a916c64706e2038c143522b8ae61d442c55229a40a1d5c3a35227872a16042bf83dea44b1da491247d1915a1f42912c57b044a166a911c21b244303bc08941898d3e17120c2c18503d2062290fc12f09510c561b78314a43b1e043fe51ed86d647b290dc039074548661ca806901f20f7a90bc0ab085948563f69213916a1f22908c1ed03fe044a907c5730b1606dc906c8610f4322c43d0520b843a48260b28186a40f46ec41352058dea1bcc2e240db8c32196a06bc0d7002e036a901c0ab085d4806900910923f243d2900d201087610e479c5201a282111c79451ff83be041a8fec6f70ad21c5a8fdc1910a5d47e622084391e2511fe2c080f908fd47de0558430a3eb47d488484451e7147d622184491e2547ce79a915f088e44128f8c573042247b42c591ef8fea219e4348866a3db08441c251eb809a001c01751e982c608740c351e78de206541a151e58c961d1a8f1c57d06ea1c043a351e18d1204bc16841d58cf2171435c86aa83a7074c0f381d4a3bf173c11b51dd8bd601741e251db80f647663da8781915e1e028ebc05b00f9475611387b30ff621e411b83a50d26180a375c6f90e8d1b9e375872d0dcd474e3ac8710a3a31db43fd51cf808e043c06a51cd8426060a8e5c0d1037a070c10151c98ffe221645088848ee71dcc44d869aa38f1b1c0b78324902f205c45687b2a38b05dc0b88202a37f17042d691a988be0ee28d2c4bd023205128cfc6c702de13c28ccc7b70f33221c3cc48098dee150a3dfc0a901a11dc62bd859a823f0e5c31080b5085d0026054828b04c9001e090811f0405000e0019199233e00dc8da839300620ee401b85df1ffd000e071807701ca03f406e8037006a46647ab91a9233e0e4c01b80310012000c8e2843508aa3fd46908d1d0c16106440c87710f7e202400391af1f563fbc117806f234a06f40e180c7237d11fe32c847ea38b00c48cd862501b6072438c51c38b021964241471b84e63ee21d9c39307651c6638c872b0e35461e1198301230d47060b1817ea37f080c08f802ea37b160423f480f90ba203a8ddc8b5111146e64568816900f0e4c1dc476d8eda201a003c007000217a411e51b7900e22b443c51b588c23ffa8d2c037006246948d9c2731fad466e1c9919aa363059410148358ee620d28d7c009000246b62f383c2a35711741dc487b8ee221ea8d4c0371ff9469e3b88808a34b03440548fb2a347206c4508832a3430e4c1db519f807200dc7f1519d915e1efa8cdc5e10771466601b80331d81207e09181568eef1ddc40f47bd915a1ef28cbc12502ad4656085919390ca1e36447878c82d305a40b6802ea32305ac0b3802ea31f05840af802ea31b1bdc0ce8542a317038c084477d8afa107c23f438386d60e0a3bdc6470ea215d4071820f0b16217c432877d0ef6213c3c6888d0a5e041c2208662811f02b41468268810b0214047802e97770d8c8c4835d177a152c5dd518986ba2ee2535ca7314de14045355187824619fc168509f83d207c40e85089a112424421d909ea11310fc2229088a30b084c0b18186a30706640ce8430a2ff08bc01285b7049941560f581f303a13f0626584b3215d3a2e1f283f307de3a2a172c2e51f8241527e3d17f1f8e0b641768fc29f8f417c16d8fd69f833f047f082db20c90b9617282f105b20bb47e3518193a2417624389ce9f830b7c17a8fc0a0ab4154172d05d05ca0bec7df505d9faa0b8482e50559f9241541749084a2ff415c7e682e120f545f6033806b040545ee027917a9cc701340ab4e53a2fa394c01980371d4d394e8be8e63007a394a8bec0350076010472a517b88aa0ee21c0c2110701) (ReplayFast.packedGroup 6 0x4bbe20f92ed834e1c042a246678e7a13ca330c6670e3e1982975c20925cd4ba610887c6a5cf1d4c1c152e584aa0a1a971c78f0fe91f1e96c855716f50a061c182810f8e1fca970c75507054b7e95b92dda41a06ea96dc8670f9d4b663aa838323de162a96bc0e508e54b560c781baa5a715645bd52d181560362967c1bb241a162a966c6f70a894b2e32283bd08e94b263fb8892a58f087c28f8770a58b03043158280a5874af42c652c1890e14b295fc58b257b219c44852bb904e1e1a946c64905111e463c886648f4b1e343d25289906a2002941c8631086137293bc1f9030d497e8c98108a49f200c3d6524990e2217a91ac0ad016a46f28cac20f017e46542c5521b80be0184101520f8eea1eb28fdd195256d07960f28874a3eb041c33187918f22224a8f9c64f090147c6327866ca3cb0f2427951df81ca04223f4c7e910d54756097868905a5472e00a802102ad46b6119925ea23b175c8ea4f2d840e4a0a45ec04d239506262ee81888ef715343bd48bb8d5e4a3245cc3ed249d22de105920e8ed31d343b448b586d647c2459d1f523e522c62ba9288915f110488e48ad80723cb2452c6f523c92286117927687730e5c1dc489b86e2492244ac38b2469223e1c5921a90d315d48fd485d871a46b242ac22723bd00261188008870b0dac1c2428786e20a1a12bc22b04ad10761c7841c8ff308348c5458b8ae6162a1dfc38d077d0f161c683c4862f0dbc18b423f845208fa11dc229047508f6114823c85130dc4144428586e20a1220cc38f08310c661b78318846f089c11b42bf845a0afa1c0c36b07010dfe1b5837e86fb0dac1be43a387160e8a1cfc38b073d0e9e1c583a689330e4424c43c1871a0f021e1c38d07850f1e1c683c6892b0e4424a449d8722127224bc391092d14be2ba852e88e715e423947938ff21e4a08ec7f902391fde3fc87f68fd31fe43f447918ff21e420f2c86903c920f6434883c8f4f21a43d3482590d22092416c86910591fae43488548f1f21a43c740138fd6004a3ddc7eb0f751e163f587848fa71fac3e9477590ba1dd241bc85d106d2236447888c9057223c4154815911e20523e6c88f0f991f1e44787c68cef229433b4843914a210a409c8a5102521464588850907722c441d48239162208a3f1c8b10fc51f1645887c490e322d44384779916a1de2427c8b5109d20fe45a883e904f22d441347e1916a1f82443c8871135216e443885a909b221c42647df910e1f7a42cc8a110b1206e450881a909722bc42547dd915e1f723d8c8ad0f611dae456876a905f22b4417472991761ca243bc8b70e5121d645e872890e722e4394487191661ca233bc8950ced169e43985a690df21c42d3486d90de169a3d8c86d0b4d1ebe43b85a68f5b21d42d341e58f5e07923d5c7ad03c91e4e3d881e48ef31eac0f2411d8f260472009c77900251dd63ba80128edf1dbc009476b8ed6004a95cc051100d0d061b6834086870db41a1434586da0d12296c5750a59136e2bb84da89bb15dc26e44df8aee137a23ac57908e9106e1c7841a882f0e3c20b449b8722126a2c4c5730b1116162b985848b0f15cc2c352a784624a9a8d5c39323554a661089298a50b0dd494243b787260eda404c57d1011166e2bd859aa4a70dcc92951a9872646a291ec57f247949561ba9254a48f033492352618732498295bc20f245547b63aa91eca42f0e5c90b521f8d12487a8fbc39723ed479e1b691e6a4070e5c90151dd871a47728dfc04f237d46362b4918c853b0de414e44838b02120a130c23104c10996118826484c708c4131517b872e45ea1dac393076914fe2be853e87630e4c1d84433872e10ca216c397085910ae1cb842a88fb160423e447b8b0211ea240c58109010c8e1bb8322864f0ddc193432986ee0ca2250c39909410d561ba8354869f0dd41a7434d86ea0d32126c22f0499099e1188266811f08c404742cd84660b32168c23305a112a61cc84a889470e6425143dd872a0f7227ac57f09e913ce2bf84f289e315fc278432186ee0c82192c37706490b5611982d4859f08cc16742d384660b4a134c23104d10f7e1ca83de87b70e541ed43d7872a0f5a1ecc39507b110be1cb842e88630e5c21844a78732129a276c57f09d913be2bf84ee870f0dcc1c345978af6165a3bec64f0ef9151e2be85468a8715f42a145418afa15022a2c57d0a89460e1cb91828b2b15ec2ca45938af6164a2ccc57b0b314a861ca92a0a4eb146493a525d87324972920c2312481467e2bf919ea3c308cc8f051c786ee471a95ac05123354ace0ef81b4a563010c1d2484790d2211a3ebc8a50fad4abe0338202a55b066c0e552ab874a200c44e52a9822e2ada953c28d015a0992952c79b113917ce2f986e2a357177c8d552a38c5e18d42e252a180de17d41ef529f84661be437982d4a53b03d4078802e874b0e2c1d2529b86ee1af40b18324a53315cc3aa8588a52f49fc336529186b64a4294ac6f70ad21c52252c39909494a4e1b392918ab249c293ac16524e906e6104835b031e06e2947c4bd221d4a363a685772512121c4278851116a22c442f88410ed2075c26e47a98ff21ea2945c1b904fa06da938c21124e14a260ca86f1090e14b2943c21b02fd4a1637c834ea50702ec8ff81b68b1b15cc2c643b780960eda940c57f0af6149293fc64d0c96)) (q (ReplayFast.packedGroup 6 0x13406852e982ca4792969c1910a59064e0c98342971721ec3fe4b89809e46aa5c2c049243600ba5bdc04b07652dae1b393b496bf18848de4b4f8be20f7259ec6f725f52bd63ac934c947f1d949a7495b8eca4b1a4acc3cd08f91f1e31c866c854b147c912408d8f8e2dec152930517121f1c04680cd16d6043406480c3147e2d3c10a895b12b218ac57a8b5f06b22cf41ba819b24aa49145c5854d170a15f48c6939d04052e2e8af861716e30a841324b5f8f8e0a9404680cd16d628fc5a7930525d22e2257ac7c7054a02340668b6b0c5628fc5a7930517121d54108810d017215242b4858b170a21844328823111a1134331840f082218fc8de8b70811b1f1c5bd82a50f8e08544ad895916be02349d181d0811b2d7c51f8b4f054a4c145c4875504221f1c4ad89590a9215bc9aa858b16d60d64432862b167a22340cd92450cc6191c57a808304b202325bdc2af17152d7e152930517121d443e382150226488406e905516e215bc2b48b6b170a18ac9c94a9584d63b02152ca9525a62dac9ab82a517121d6c5bd8a3f169e0d9c9638b5f073a4d2485b42a58f8e082c9d28b4f05620a945c55357a5a62dac54a80c10f8e4d5c78042218442494a152c7c704160a929adc75b258d4b4e54a87c725a64d5e1b393a0a6a716ac2dd86aaa5a72a543e393471712082c51f92d3169d28fe15587c7947e4db49828b89041e4f1c5a7935716d61f1c0ce819b170a2cf42a6835925b11f1e9ab936d278e2d3c9a9935b0f8e0d6459e86f906a602a406a804d26bb084c0e753599086218a3e3ca3f26da4c145c4820f278e2d3c9ab87c716d54d5e9e38b4f26da4d741ac8b3d0df24e145c5819b270e4db49828b89278e2d3c3aa935b017228fc1079371275a4dc49ab8b8526da4c145c4935326b2457a9b8d357170a4d749b6930517124d4c13c93591ff54d5e9e38b4f26ba0d6459e86f926a64d6c05c8a3f26da4c145c4820f26ae15145b8840f0c8a03949b88472a6bb4db49828b89278e2d3c3aa935326b602e451f820f25b24c7c072935ca70f4db49828b89278e2d3c3aa935326b602e451f820f270e0aca9e5c3cd09014f261379030a7233ecc13c9048a6a74d6c05c8a3f26da4c145c4854927924e449a98b4ea777084c921535ba6da084c9b6930517124f1c5a793c926b64eea9e4d36d260a2e243aa8a3f041e15242b7856925b2162c5b5835910ca02fc59e878d2722066c37c8353020e2bd412d825901ca10c423f8b70a78f4db49e2c21724a54eee79a90d104ee3fea9d8c25306a54db651f8a95040e02ec9d88b8b0eb24eec5a783671e02035c31c936d171215ac9e1c717277b1cdc336536da6da4b629ddd3bb276328fc54a80bb040e19749de8b4f05660d9c3a98f01263e035c0ef93b1276a2e242a493c18eb64d3a9dfc56b0b314ef614f875d147e2a5405d820715ea038c99d8107167a1e1c909922d04a649140f38386a7770ab45c553b9a3264dba9dbc85110c14ed61c181bb0f4e1fd29d8ca3f040e4c7c96c80e50a9e4ec45b853b381ca041a9d8d2f317094ebe99f83a4a75b116c23f8b712757191407291f4a753103c23f408d842a023401781970292072a9d3c16509e91a0e34186c8a74b156c1b392d8a747065c0cc8084a7430aac5a7539f8f92198a9ced19123c14e6e0cb8199005d0a963a8855b0b16219444682a515ea191c9ccc62b0cc54e5e1ac9362a72b19f492b53938c8a10449c947ab8f1a1eaa9c9c663240e11ca414c85110514e4610780e3020e1e1c3c6921310ca162c38f828704a6095459e938f833649129adc1d1033a4d6a9c6c5e10d554e2e1dd8474a6f7191c071885f10ca484c3c6888d245a4dec083477b832a1bc43bd53898e5a1cd438b53878eb22bd49918359167a066c37c92450e2e02a43178264a70b1d642b786390e2d4e0e35f8746a70310443248472a6ff1a0c3a3537d8c920a1a9bdc2750cc54de6301937790f61ed29bac7f510ce16329b9c18f06b606ea9b8d2bb020d4dbe0718106a6db15242a787170dee2e129b5c7650b314da630b8262a6cf0e7487a53658bc246828d8c57f23614d8e10680bf263d205640a8864a627053c989536184aa0d129afc51524114c163ad9304a6bb2dc49ab935b970a4d662a58b7aa6af1bdc0ce92faa6ab084496c52c3a586198a9a9c29f15e94d463ad856b269f087c2cc534d8c7247c29a5c40f08e54d2602783b2a63b1d4c98e53478eb615ac97b534583e620229a1c2b506854d0611b933f8f76201299ed1930b194cee0718255020e48b499cd2130f0d4cde0fc817ea66b1bc4208852ea6674644193533181ce11d2997c7010a8d4b7e10580bb256e4b7c43281df0f1a041a996c4ff26570ef4994c6b502ba137a993c16306494b5e32292d6a64b039423a83ed0cc94c8e071931ea6430134069531f87064b8c083531da5d64c6e9648662a63309ec76a53179db209ec82847a583761e940835315832a14ba989c149005d4c461648320a61f07ac0fc8180a61b058c193530ba3fe06ea984c5df07614c1e9718382a60b08642b68598a60706742a253018c8a11ca97fc5f507b94bf60f98112a5a74b4c96c52fb883e151297cc09924454bde1118598a5bf082c96f52f5884602da979c41f08fd4bc610780e50c8a198c44888670f1e20b42c6810908ea13dc03983bb0809) (q (ReplayFast.packedGroup 6 0x38046508d350072512411b4cef99aa0b5c63c8de506ea0ddc1bc824d0b6a0b54091945905ae51dc67d8d791a2a37d46c68cee99f734c471f8cfb1b1b011442a84bb275d35e61ba837706f209342da82d5024604542d9945905ae35e46918cdf1b1312ec55b4d79808a2154a24948698f351dc6bc8d7f1a0a011463c885499ab0dd41bc8dfd1a0a36346c485b304de335263cd449049e31e26c4c37506ee0de4126801f04de36226fec37506ee0de416782cd0b6a00841264de59a22379413c8db69b5b51dc6b4cd691b9e0fb464e4d69a8ee0f941f99488991332246f08c999a5e39341278c9928ee37f41f380451ad2382c21c888f100a1eec11b82db1b59521605482689ad333141378d68994b16cc2f2920308e20f0a644cca51912521264ec24f190132266448c97849e3272644d48f192e093c6444c97998a093c64b548f881e522aa46d47706ee0de42f285e7049a018c642548b8e760dd43a2837706f2521c2d98623049a007c1305489849e3212a43c37506f209bc1318c77849e31daa42cca52907093c6384ca5994a37bea3b8dee994b329468e544980725122652cdd529020fb4652888ea90300dc2f383ed00b60de41b988050ffa1e1443d807b0c0203f4a3ec65d0565329601b8ca51c56512442a82e104de354aa24c3ed1c1b016ca244d6b90aa0b846e44d5d87da016c3bf807c994b32946628e0d0876513c66c4cc586ea0de431080b504d132962238439194a02a405a8cc4994b0dd41bc826098df20143c2807c90bb3504a3b837506ee0de463785a90b8e16ac2d685e10bbe093402a801f0042018c1348ca528fa217469a8e5104de35ba42ec37506ee0b541bc826910ba34146a7826f1b1921766f78e25071a19cc11683e106ea0de413485e729021db43d8947b10ba35ac238860b085e3572a40c7b31a3a00dc1748854a8f7179c1c6947aa8fb3504637837906ee16a41268015076551ee3b687b110ba183c3068471085e3832652cc9d18e2325e1378c7699274ddc3004c6f9a823294a3e8c970e8251dc0fd84f709e60ddc1bc8807002a0064028804b049a31bc64285b524a2324c26c84b11861325e6a0947d192e07ec0f683b1080251ea64bc24f192d51fe00c8806a8fb01cc0fd81ed28f7201c028817e994b32946a054798bb208da9bcc5cf26f22152a24d1d900f936261308d4e99ab098c6a74cc1822e0b9ca244ca5a8ee0dd43a281ff06ee0de440383b1002a005c00c803100a2012c027824d0b6616d42f28269194a12042174caf906e1ee2652c37506ee0b546528caf071e02846798c8d1bde0f8468e805b06ea0ddc16a822719821db43b583c50232045c26b92511b1133063bf80bf00f532be6ae826d1a31329666a8ca5198232cc6628c6b195232bc1c6822d05ce045c02d80a310aa1dd43dc547786ee0de4a3ac5f500de0932723d47528ee39243688e46a8ef1b543698e4ea8eb369c6d686cf1b6551ce02082f3289151c62d9801f049951be30a91f6a8db1eec11b546b8bce0efaa34c53123ed519e270946580ca0f72a31c0a30c1e106aa30c6cf09921a62a2fc5e1235151763db88870d29516e2308806a8b30dd41bb9457825e1a2416a43b580960ed2a2ac04f100d514e23083b4a8a307ec0f6817ea89f0dd41bc944aa89b0dd41bc9368a54b050c95286989cc70724731544b81520982a24c14323322152a23c5df08ba0ec2a22c3ed0bce016c1e254438bc20edaa20c041285d50fe8cc8236a87b0f942f39134a87719b4a1cc37906e60acaa1bc4e124ad50d639987410dd150ce2f0943188020edaa17cea3046d50b644387b6a85719f49305283899a12ec9419298a853464ca0154278c8e198aa12c753263f083498f537f8d0e4dfaa11cf6d21560bfc7e65421817a081c0dd541f843e05942cb872d09e5507635785030dad506e32386648f2b1dac3ca8142a83305940c053cd841e03949e6858ca82f033410a81d0a82b00dc2ec82f5282701f4a08d1d9046d0e8602c803900fa48741d0540f834e1c042a1540d81d203ac01753bf8eb64efa971d2e30709502e2a684112279502610c8596a80f088c3b854058eaa500a9d9c20f2765500e107858c862f1ad40ae8316a803176c1d253ff825200ba9fed191005e0b0c19251eb815208c48f553fb841606442a792dda5ba16229fcd2410462151c05881a104ce16f401753f782de13d29fac6af0db14fce0cb81caa7e33c4445790fb088e451a094c12d0252080a9f7c1d12486066413353ed86ea066c10153cb81ee193c9e553eb83360d4a042c0210046009400f8215019a02140758112a7d3090414e4b5f84ca19445af53e78cb203e424052f5833203cc97a538582ba4e129f2c2d727460b929f1d3c505654b86108825506b21bc40ca92e1068a1f8c3f753e181524f7e30b8264a7bb084497053db83364952523c32b148d4f6633f86aaa7af05ec12853d5841a48b43a992130fda0e12918c1910aa648c2985c2070f1e1e9c98553d3a326041a9d5c751041e4eaa3d5c7ab020d4f4602380d0a79f4f3c0d082cca79f478416786870a854f3623993c7905621929d6c2b723cd4e9615b8342a747048c16653a182de13ca9cec16509e54e4e1cc83970a814e1e12a922ca70b1ad418a4427884e06942a25371817647d29b6c07302114d5e95d8108a69b15140f991bca5f7) (ReplayFast.packedGroup 6 0x1e740a144139a3a104c6b08ca9191a516467c8e3d1ad601146ad4d6ba8b238f425d8119008a35aca174d8d8032009c06a4d7f803e03526bac019004e034a6b5c37506ee0b5c17982cf0cfe36ca6b4c019004e03626adc2ff1ab535866468de09ab708dc25e81191d45350625e8d358ce21a6a654cc8d1bc20ddc1ba93a305ae01146548d2fa8da227a654c37706ea4e8c654918728b234ac6978e4f0cde0b5c34d4d2f9a5e390c256817b1c9134be26284b902f638da695c0631a4f08e41284d2380b201f2646d45906ea0ddc6ea8045191a461c65493a30cde0b5c42a87b7110e38547188d9f097233ce3688698991b33cc6ea804528b2348c42a87b90f3632342688e15193b04640a14c8d99923234a278d60991b011442a94591c2a1ee4401879b0716018c2f4837506ee046425d8145074e22b40d58435193a0b5400c802701a6043c6464c9d8cde19fc64e4d2386ea0ddc16b82ff059e19fc7184c9d8716018c11487b30f7220bc3d888030936183430783a70a4e3944708843528dd325e22d946e98ef0dd41bc8617290931ae3dd885480c734746a08063008a00dc6358c9c80c7350442e8c9718ee347471285cf00c610d47158d831ac237f413682d719922154230824f0f723754646880307e60e8a64bcd1d1a8209bc42e8d6098fb0fb48eb4c779a3a350442e8c77199209b46b04c779a3a31f46a0885d00c61184715826f1ac131ae68e80631a8231dc635846108aa522c64b4c779a82217468e826d18ed322636a860298fb35041278d231baa350468e8e250b9e018c21a947718fa0e8c64688050f76350442e8d231a3a38942e79477290221546ad8c8904de35aa635cd41049e31aa691cd41049e347401b8c8c9a331d14399943a9a2b179c3004d11802a468266fc67d24a1326611b933f0745321633e85c499030bd411b4c6f807231ba63ec3e507e6321242ec37506ee0de4131947104c1018e42e80630827104c2e785cd1a21104e6f085db1a5d018e0318e2484d31a9c37140639a82217420982691912337c6408045046e1ed443d806307e651dc1bb837918fa17942f3824d1b320154a0a4c7d87e644d43688d9e80c709a46448413008a08dc3da887b28ee0ddc1bc948d18fa018c12685a90b66326432e863c993317fc30086d107ca366263ec68d28ee321463e8ca09903350442e8c811a2a08da640cd4128ee21746e785e70f6a21ec6408c990bfd32063da887b1a8251dc42e8dcf0bce0ddc1bc865d1932180c1f68c8100c634141264cdf9a822174a3b8d691a82217420982691912337c43f87bb046e0114a268d5704d636da66fcd4110ba51dc66f8dcf0bce18046a0885d082609a46f485dd0cba36dc31e861704d6355a68ac0371939337e6a0885d082609a4a3b8cdf289a356c1358db89a0b16a42d9863c99bf350442e82691912104c02282370f721e0c8eb824f191932a61ba837718e3048c16a4413a8ee34446978d1507ca104c4088785049e31c4652c03923ad104e1348d11191234bca3b8d1507ca329466f80431b2a20143ce8785082634ac2668d2b19be0dd41bb8379195209342da8d0d036236340a24ca9a8ee34540318ca8882709a468282691a2235fc697841328ee348c68a4ca584d234446bf8d2f082651dc68a8ca51a5634243878d191a693296a3b8d15194a34d4691cd091a331b44a1e4ca59a4e51dc68a83e5194a20143c2824f1953475c6384413a8ee345469783e510f221f43b688031b2a337c2098d2b194a34d426583a5073e00fc8d78437195211c468c861524053296a3b8d1506ee0de48bf822f0bba349c1d283a3096610dc2228d231a3232a433e81250c2a02ac02685c5005e01546524d278072520a209d4771a2a34bc1f2887d1006365466f8879082634163878d3488271db4a3b8d1507ca179c1c5873b03ea0ddc1bc8413115a0e941cf8c71000200fc8d78063078a32a41268d0909ae16d465286d124ae34642a3841118b9104e3b6838b097213146918d2728b2341411686730f62104c4478d74882751dc68a837706f236b412685b524ae498426b8531077e104c68c4dad8c12015400f83c308e2104c2178d189b2b010c1d284d1099a34d43878d2a9b1b045408b82d51a0935fe36594771a2a34bca418039117135e629884a09aeb05ec6384cfb89a24aa2650c04519f608da63ecca10da231f26b8c6d10119353e02094129a030fb466ac05b2825322616b8dfd1912341468482d91a19322616b8c8905c20b6c6c84c899bfa51346a7826b1ae909a664482691a3a0b5c6fe82e905ea35c2134cc8928ee09a46e78de11a22179c1278c8107da00dc11b87b510f6180c64cc6d11b2909a664482691bde326466a8d31008a36bc11b86d119f71ed443d943c99ab326466a8d1c84d33224712947704d234546bf804528b237d433884b9046e31e63b987b684d30f9463c945904d234c471f8045097233be9d7823684d351641f285e707160dd41bb837919aa348c33884b919de09342d985b505aa009c091826919be3404021822b0c1a493c1d24cef87ca0e2c1ba837706f2015400f802100c60b5463885bb115a09a43fd8d01045651ea66ac045044e0f942f3838b046e44743dc87b5100621ec1d283a3287a180434786270f613226a3b837506ee32247128dad19aa0b5c63c8cef0042018c16a867f1bd2)))) (q (q (ReplayFast.packedGroup 6 0x15f42c080ab0865518602791a0a3f715f42c08455242d44d61f483e51bbd331e97e8ccc996332c47f98cc698df083c8fd488f98de223a720c2d106a9383e70785291c810afe08d8675057d2e2e5c59134a8b719c434c4d4b8afe16042f485e71a9535b613d826d1ad937fe1f9888e9a9737fc9508d4aa8b301649d7543f8d6221c2a1dc5e90c01505630b82669a2f0fcc1f283ef1be632446698e1e99ff17a42f38cff2542345a678c2110eaa0e148f7929889271dac24987b099c715fc2c085e90bce338c9508cf098bb505462e4e039c065056630854f15b95026569854f18894fde398873f1bdb1b8c9404d3f8afe16042f485e71a7e4a846f653b582f632529d7c3f318dd334e2bf858119a54cf6072820f1ba34cf40844d3d8afe16042f485e71a7a4a846e853a38776101a9becfed1bb9380e2be8c5c9a8f15fc2c08d47254237e26a6c57f0b0235349508e02998715fc2be8cc29bf7048c1694d498afe16042f485e71a924a846fd53418af615f42a9855918814bfe95e8662a5fb348413b8dc298ef14a463b52a98cfe048c18082d290e71b5c45188729b5f19c46d7527b809e177ca2d524f809e46ac8bf5203a4f61b6a8d7c065244d45fe39c87310e2545e6305843d0a52105a3b9c7731001452623092b4a26f117488ec5df2571404e00c84a29fe715f42c08f4d816a18842194ea388a23932727c01f01a139362be8581085a10ac00b85ab100d38fe2bf857d1cb538de1928327058a38c612485c499af039c9be4cd387fe38f2668c7390e624ae495a85df0e2532d61058c6d0b15212e287884b0ff9329e3a892b718db4af43324ab799ae2adc6688c6d156e33446538cd3196a335c71f85cd1c6e21f4401839f086a39247188ff299a712b47f68cce996b2adc6688cd719ba13143678cb4998704942544cb59c7e173471b887d100639341d24ca799ae2adc65380431c7e173466884c7074a1ff443d8e3719a231b636a8cb8956f335c71f85cd197a3a8c6618ca700863d341d287fd10f638dc36580431e9a0e9440287850f3a4a0465a8cdd05fa2adc04e800d00fa31b265ac5dd0d561c3c33e867f19a6333c65a81b102320b8c0a24cc399ae330c7268fed199e38fc2e68e4f0f0a20141d284b31fe71c3c6694cc39fda333c66b8e3f0b9a337472684b919860e927f6c57f0afa3982751cea30072010c636817b194d3a8e16b8cd71c7e173475183a5100a1eec11b8caa9d47335c71f85cd1d4632aa7a6c4d1097633746678ea58cfa4972751c2d70afe08dc3dc87831c9e329c18184bb094a333a730c1250945396e1cc921e9ca30bfc11b4cc3900a1e147274cad995a330a727c57f0b0205ec63691d700fa330c02c8cada54232b2726c045195539262be85811c8718542154e3f8afe16041f083f307ca31b46618e3d80ca0f6271bc5cd0afe1604a1e8cc3254232b42f4860307c20fcc1ec806518d938c621b8445198d38ae3ad8e158ada5022708c701034e0d4a705c06f25fd380693d86d89bfb1d7c37446eb8eb21baa6facb8b0c0137be1f785cd191137a609492509bcb079c97e4de18b96518202ec05d0479373e2dd8266875f012c02883af1cc936fe3af86e118f31cf433643af875e012c63c8e689b731bdc29f4db38a5230ca6d7d1a50d371e6c44e869a98f300c463c4dad8c2e18f263ccc7905fe51e2646c28b27bd31e62ec82ff097a19c463c48398c2a10ba24cc62108610ebe0258e98875b013c02580510bc2177c1d783ad093220e464684bd1e75323641c84bd200220e425e827b22cd1e56006807c89331e5424c883990723aca635c5e900b208f241ccf9f04f63d5a2d3c2e91ec512662d585c70b5200c400b80151b5e3234734867102320e4411382ff1b5a398441c84990936135c29383dd0862396472d85e70c161dcc2d3483985fe31ac41c4dad84f63a5a646c5c71b5a32321e1c5e707da016c1e14dad8b8e36cc6d682fd05ee3f226d6c5a90b8e36cc08c85ab1b5a19c408c84990936135c29383dd0862050c3cb87811b7231f47f94db99b720fb47f74db99812475c2208fec9b67046417f942e991b04646d9942f1b663234338889f0d321b4475e4c8d9b6604646464db385fe0bdc75e4daf9b5e36ca6dbc5e707da180a6d9c1191d9651cc77e4dafa2ce09ec80047959f3a1e548bc901504f63d3a3cac5ab0b8e16a40188daf20263a947a682ff1b6619c408c8031002e005424c849b09ae149c1ee8431226e452402d80a10f2936be6d78f369b6751b441c479585fe089c08c83910f2936be13d8ffc9b5b323441c4d9f82ca13ba6ccc7350e5a365635487129b0702cc05a83529adf1b1c9fb4d6b807a00dc72b4d6786024f626adc67d0a6249826abc7550b1533e62ed8ce7808a08da672c209276932de2ed8045268132cea1f814498ef046c33a849a83eb36fc68e841303da07d463b8cb303960b84181806319f20c3c65b4c779a3a104c63b826b289e355a63bc30306ea31dc6ad8ce705c22ce419d8ce49ab70dd41b982f916720d645a24c779b06018c1ba837706e60b841358ce509a2133463b830f1ab531de63b82791b5d31de63b8d6f0e1e359a672d44f19c922ae3fb88aa8fa71164a3442bf857e1f4c3d74d618e9e1b6445587f70709356e5928359164d33e61ba837706e62c94593835b150532a6294849a991b) (ReplayFast.packedGroup 6 0x9e46e1479da8663242007c00f198d0f166858cb904ee364a007cce307ca1734752800f078a04e402183a5100a1eec3ce8d2510b70bcc11b479d801e3a946d243c58b9a33dc7f68d25008a308c11b94492769003e67183e5001e0f141d08d331b62254c1768dca878b003c0218ce307ca173409c83a51002216c40287bb0f3a15f463d8c9716fa1c3c3fe83c498f7338c1f285cd008604e41d288050f7634cc11b82f31b610f1668d8d2d078a14a421b855e96fb04640a282370e1e0f124a9c3e50b9a33dc1d08d33008a08dc3dc878302f6475c64f43c59a5a06c4687400f99c60f942e6800f078a33dc02183a5100a1eec69082370ffb0be41798d92878b34841f285cd07360eec02a8045074a1ff443d86030d9638ec940400f99c604e42598cf7078a003c4a98d9d05ae01340e4881f1ae5254e16b804d1a1634b40e48d0f02ae0b640918d06878b00e4022817b18e5003e25983e50b9a0e3402a857d1906322c3b68b7d0f62003c113822d078a341c243830112a52df61f280550afe15f4244848d0cea0f145be805b060205ec63d4c8b8af615f43d987fb046e0e8c69684351bd9320e2e686090c1651a468d8237289205ec645487f89b2306241ec00107491056a2f924e8787136470c4139827220f41e1841505e6365c75284bb1b4910561e1883d0082173c09c8ce3082a21fc6808c8290ff3a9402085cf09760f9466a8c94882b0f0c752883d0b9e338c2bd857f10fe131c25d8e3919421b2c20a487f8272376220ac09d0a490f0e41e8139026615fc2be83c31bd60bfc25e8ddd0732487c6f587310e7e0c243718d711b2d0f0e41e80410b9e04e40998ce300aa15ec2bf857d0b02134426392731c960e6490f84a324ba363c08a80270cde16ec17384331c26328436585250786027465143c38b9e089c1c6805b046e1ecc3b6876b0f6210541e1483d827220f468984d11a6d20f641e8ea51a4920f609c84bb1a25134e36588b8827304e42d6925d0bc2386425e8e34827304e4a188e1f099212c470c8ea51c6904e66718d11235232440998e531d460e6c690805b07da15241c68055044e173c8eb88b90efe1e143c0876d10fe1ed41e183c50c0208dc27e86af0e960bfc17c82f302721b643b588a9107a134c24487b1082a36f2688cd391a22388a69ccea51c46133c71a4d11896e3862679c1fd03de0602671c5810afe350c9508df2995b34441ec4c878b9e0bcca39800d1a9d31d60208e508287046425881428d3312f434c40558bca17a42f3805518ea46bc6568d3a956f07f40f7818680ab179c2f4805503fa15fc39f85811a76321c6a68ce319ee2adc16d8cad25420c9c8c38d3899c701cc6714cad80aa179c55b82ed1b75321e02a82f5156d22162bf858107f60f5a3cbc7810f2d1ffe0208119285d1e663ff88850c5917e664385f880ab179c2f480551a8e4bf46568d450bf21e6425584ad095e352469e945f1a991e662f485e71a8a17e469d8799156e33dc97e8cad009a01546a3859d0b4615ec2be8cef1a7a47ec69f8d9b1a9a33cc44b889f105e1eec11b8005093614a46a4845f1bdb07242b84d9b83fa07bc2f091a11b0302740c34cef808a0fbc6774d458f32321e7f68cf68f3307f40f780550266060a02ac79919c601522fcc57f0b0235149508df680ab01542f485e71a761e6463a8c870b3a1ce439892fd19ee32b455b8123230e0c040268037061a055c11b81c90f6e1f7c19a85f91a970e8438b40558bd2179c69d879918ea321c71f859d0bca353497e8cad156e00dc9fb82371b361ee43db8d4b0f06221c93d805519e634f425c8df699c704cc9334799990e38fc2f38cd31bee05ec6718d811c1204642ce81430f3220046f68d3d1a2e0e92679c59d0b4633ca6f6c4010e621cfca198dec9b03179c2f484bb097a34f4a198d4c990f321c6718d811c13010455b4d81990e338c39f85e70e62499c6698d81013a2adc66092810dc63a94a198df7097634f2643c5e90bce16742f28ab702f631d401b82370f721e0c6f980558afe16041eb922707c2015403e4c758afe160464392a118e9366e1f085e70b3a08dc3dc88031b3634f41fd8df29b3716742be8581074610d421c92171a7d34ee2bf85811b364a8469d4cad8afe16046564dc78f7a1dfa67fc04519dd2ade2bf858119fd0e8667b92fd1c5215f47f683a11a4a32ac64b91490e1e346c6898d2d0b9a10dc259839f0ff620bc63b8ab71a0d36ae0548264956f33dc8c392a925fa32ac39c81fd03ee1cfc19383530c2e00221d0cab707421c3c6cecdab05da371a1d0cab719ee4bf42be946d28de325c61183a11b3a0bb46de4c239fda36941768dc4874314a4a368ab719ee15fc2be858128ee3824a3d8c2329064a84a408dd91a86324421b83a0a907387c26c8df2a90315fc2c08e3ca8f715fc2c08403254235cc0fe873f064e461a704c4b31c1151dea36857d28ee306ca3cc4b31bb135ce6b982db05da35daa3bccf70afe16040bd8407254209426b9cd9305c235ca704c4ab1bbd36ce25984371b652ade71485cf19ee3fb497e857d28ee011455b8237192e1ee440183a3074a1c3c70484b31c45504e01b8059282551de67b92fd28ee51b465f5477a2923762a38c09d080d38ee0bd84069c1338ec21b8e08a8df2adc65f546d99ee4bf48a48ccca8a7177c0279452a8d3)) (q (ReplayFast.packedGroup 6 0x54062d5865aa7ff1d143a1873d00e213d41cc93fea98f16dca6354e98e8a1cdc3a1872f29d153fe30c842ea9fb1d143a194fb814e029410154f9809e0342a7bc015002e03ea78ec6af077a3c7426f54f58c360992a79c2b7270953c6203840d0a320f7aa77c0b1040553b65ee84fb17ed53ae5fd8bd50a122fbaa74d25b0499533e8c794cf005d38062838e00a9cf084c0a89265039e02440438197033200bc1198302a9cb06f406c54e3858249540f88324a9c3005400f80d8a9bf007c1ed52498ae6492442c54dd8c36098aa6dc41122811fa6105818f28d21fa41a054d98e6e1cbc38984630e29535e2ad88b6a9ab0ef42c693c72661534e04b8163249553460bf814b02a65032731c1231cc5533e0a5817ea99b16d42dd865a90ef15e475186f110ed530e0cd94c2a997068c13254c98c721c42a63c5bd0cb50afe11682bea9871cdc9f594c3039553160cd82c106a10c8e11782330645530e30d8daaa9831cdc397871290ef214443b54bf8e8a1d0c0df8155281a080aa5ec6110c79328e32a8ca2a9770e7488154b9803a00ac06c54b7a506463445654b5848601c29d0c32b274147ee2fe91faa9671cbc39e85230dd105b627884ed02da0f6aa58c399072a13b2a57c23307321a242e254ad83820362162c2c5064947ee19791faa9570b1499354a98a122fcaa53c5211bf952960ce84a696fb03045be54a381f6080a50cc20b143138063a686930aae3802a50c5650a8931ee1058c7a9847308c2c34c7b8b0e218406087a118f5527e2428546a93b02b4132549ba4a2151aa4cd15722060f9489354979d4620a47ac5495a14e425c1f2908a9c0338042c25493873a113aa48c5692605523e3a6858ca91b0b048e3548ba08e0fcc81e548982de0ca2a43c15d09b94836397873d0dc5169e2d390011eae0bac7e14c23a41a308aa42cf370da23ceaa41ce5d1e6e0fcc789480f901e0172a40c367217543ee2a8841121f534e669c8ffca8ff104489c5043a0860f9481e4d2d9a5a442a69ccd391fc551ee16092548f031e043b7547784164b561b092d4a8df151429f81a124a1197e2fe82110cbd51b61b1925ca8d31d442c654498aa22ff2a17c7510b09507e2fe865ea82315842a253b5a542101a9d0c36524b93c760f084749d173c7474553819cd23f8c1f98ffc80f3504403c465f8a16197a9b9c5e726f14d7e02283a68cbf1d4432f858ca68304ac1015335834e067c253532582de0c9a991ce9722c60fb4896504589724112081d193020501762f5805ca5b3422c73883e7212d4b4681e904307ce39b2901c129094d365639b872f1b292906520832d145d2eae6318bf5065e2eaa8eec45f07653a863a692029d173a847458e8289d301b427483dc9c9f0054727480f8f82203c8ee525d84224972941c5152739205640a858ca503048c1685273a53247bc1c0525d8eaa4dd41c052498de24922927c02701a1480e28592030b19489e1208326a43f090498651fb8d621b6a8f9c19b06a1197e432888d0cbd452e4018df685330a6432d5123815203527a8d123229610ec7a84dc7824e0b4203dc03907e601646358dc700f546be02380d4a31b01941ed4df59bea0e8a15fc391057d36be25e8dae9bd33a946f44d4189f24a0a2afc4b30abd31462a58c5099df173467742fd85fa3502660c041198132862e68ca09a9f0bcc6a74d11841a4c8a45dc501117534066888d0090b3082c42c4c9f841e327a63dc54f18f544d608793d090b7010442d479d896e1e72375c3750dd533462b78cd09ecb08740bf4f5981ce4e02751c19526693a26106936e9cfb083c96c47698ae61da2704c5db1c11350e0b58d429ca70d9c9754e518aba4d026b5c0451ad5392e28a941e967b159459e48ad843e4d7a1c5c38b11590e063aa83809c7703bc8f94e398eba46ea709c57d2319382602283a29bff179c2f4901e9bef17346ff4dcb809e11549684dc38a6210c26ddc00702ad36c602485e107fa4682673c5cd19cd367636393a09b3706742a14d9380da0f626a4c1f103d207326a3c5ed07b5351603482029a87091c1934d3f9a7e3d941708f589a7f0be41718fc49a7b085407582029a7734ec69e8d1107da441a69ecd011cfd34ee69d8d011cf934ee68890ec9a730f947f74d2da25e0f948b245a78b4e0b9c17f90748b4f169c7d04d1187e60f9c8954d019d2a0f947444cf3a6fe0b4a671c58101de080a63bc22f072a17d490248598a9e16222afc4370a5231dc2af8859106533561ab835b152132ce31080b50ade15a42184ca98c8a03943fa87f30f1e20b444693250211328e32885c4993f038c9e992b696d7082c3aa8b6a916b1d5445a4c9581ca191423a4539816614e42184c8b8152099a643c7570dc1320e37c82c106a207c41904217842e0e1a1d0c4b10992131c1d08dea98f706446114c5189f222c49db85869847082c0dd4b7d84124dca4a9c4a30b5a51fa1e1c6730579003e66383c31d4a003c671945f23f6388c4a98e190a52381a4a9ce190afe15f426c84ab18a1003e0078e1e8f3b046465443c399c60eec007879d19ee3fb46a183c3049e10221e1c73f0e621ba489a8e1f0afe368c36a83c3184d1e763ce824f1a851e76099800f19e50e867528ddc82730104659400f801e3764671879d07da0e8409c8d21190e368a1d0cce30f3a0fb41d08e2f1a42) (q (ReplayFast.packedGroup 6 0x141c612555d983a30842808c18aa8f3ebcaa34fb1aaba09ec13a8fb0aabb3b4c1378ebeaab7280c505848713f5555eaab90ed07d2441a881d103088a3ccaaacc0651a8d555e1f183ef22555556799913b0876440aaa9c3c91b3955467ee8f0904da40daaa7cbf3155e153c5f8554da482119a97cc54f17ad3ed621b8f289daf15542ad8c589d874be476b8fb504e23b0c25c8eca9daf09dc1358ed709723b7aaa4c26d206132662ed804519313c5625e8f14aa632bf4581835b1501545e5f0836715914be6a8b826b04ee3b4a955c5d700861344955869c9cf34be473c552da29e44941f68e8ea5ff1d4497f942ea57f1d4495f8662a5934b24a9d531985824a1214cc5ef05313ebe7d7826f26313ebe7d78ec0a05f173c1f6805b23b53bee7e98efb04da40ba7d7c27504fa3eba97cd2f91f6e09d4762551f84ea09ec7d94e79a0a23d1c136900a9ceb39d473c4e5fa5924b9a72cce5907ca397a964d2c92a5d545e7d882711d7d54467828fd904da40ca7dacfbd1f6212e47da4e9f899612cc74f55018bbe52f27bbd18f250d3dae7b58f7709723dba6c4c1191b1153f6389945f0e2d52fe7ff84391fe942bea5f84d1097642baa5fd095097a4232612c4fd18494e9e9d385249b2b1cdc39787131b2a1a8c93f548ba11639c41f990a6a7fb522c73653179cee434c1f990b6829b025c150814d04a2086ca8f8186a5f309bc98b51db806e476c11b4ae5a31e061a40ac26b21c50536a96814c84471a24572414d812e0abc1508223268e053440a814b02a60944a98822f102a05cc39e852527fa13d41cc92f8a7fb08bc1ca92f8902b086ca4f817e829b205410d82af0542088c9a3814d0e8a1cdc3a1872f018a0434065951127fa05fc101814b04a208bc017806f297e101c22f8716a97f1cf429284f529fa52fc2b2853d08c952fe93081a90b7652faa7ec455234211f4a8053fd82c64ff2a63c5cf1a9d4fc619788b49fbf0d6c4c145e38d52178a54fca9f15560d845da4223812e088c40ac2a1029a530410a8fdf02a254740fc81631029088ea9682af0542088ca639517012e4fc497c54d18a3248229f8c2a1012e086c9f854c38a9e30ca97cc21b0226527ca684a9f86ce0d6454f4223829a1cdc397871705420534111809704361cdc39794c325f215c4aa480d9004e53f405380ab02ca151c92886a30e25552e2838ac8aa93054c0bf951f04a1530e1118097298554662929232a987086c077922329c2530c06c81530ca1530e32a94fd01560594a8c465182fe06140b285248447195432880ef0e5e088c2cc8561012e488c45692c723ee5384a8c48158e6e1cbc38983030d462052961c75125851f963f287cd19ad3f7ea61830127b53c2e785903904da3f7aaa3cf3921aa09c48244bb786c22edaaa2c12909452a9e1b38359154d550e00d802901b14b0e31592c2aa83095466b553fa8d217f4636553d8bfa19927d1cfa309723e22a9dc753070954be3a98662a7ff50bc95ed2bd0cc138de9ba91ec8b870f9c793414d8e7a18440a6863b05420abca8880971c6e086c9a3952d2a5e4ff4a8e817f030e170c0a581530a4a4ffca9cc22f04a14ffe30887450e6e1d0ca0681130406116c23180c5035214fc270849f27fe17bc2e254bf858e532a0a6c2af0542184431e95010436025c911814d27e11e8e3a892c28637210c3d1414d842a1cdc39785a90b5e16c4354830b04a21c54182814d037e52fc18d92aeaa6f05441855535842254ce3aa858d23de4f722e1c0970e7a184415082af2a2218ec71b821b0e8a1cdc3a1952f27fa05fc0c3814b02a61464a98846108b6118c062810d080e080c2f681a90cb651bc1e685c3299d54c610d951125f2044ca8b940ca7fb025c9fe8250aa5f18ec15082af2a2218443a287370e861cbca6582c70466171492d8250aa5b1cbc39e8268aa5717a49bc5529a5924b9a71bce310646527c06280cb232138c61918e36858b0c8c0b79325058a38c2a65d28529964952a4fc1e903f2044a9f8c2512a3e05fca7e815301b133be2628cee880b0e541c98404902b205416a52cf889a208c43050fd8316527a1a1c1f103f202dc8c741dd83ba0d0a788c20f259d22be78893f1115e112422290fca59f02f42ad92ceaa4f10447945303a3aa35ba2b1c56326054fd62a88876915722ac9fa55258a2a060aa91d0a70d9e42aaa90d0a322af456c3689156a5d308442c652af8e8a1d0c9fe92af0499040e081858a95f714649744ae5825e129a529c5610e21291e198832f15c929061958afa945728ac5208a529457291c198832f1455291e523808caa3f058c9fe551d82a24962a8dc1e70b314d061e68070a1630f9468a4c23831e308a84dd09b21620f9484748158e8a1d0c093934087f320541fc551987ba11f2a8bc5b90b7e196aa88c3952a213e2e21d8f8aaa2b2d1c5998b4911622d12a89c67f05a154461cb94c72a1f03bc23e550d8e9a1d3c600550b81d601c22eac5d51a9d4ff603594e89cf73a4489383ed22ad350e6a193fc9ceb39ec1f783f51ce939ee85f83f11cf539e687090bb07e639e260dc54f0ab2306aa84ce9122060fcc8ab55078bda0f5aa80c5a92a015416011801f002a091c8c88070a70b4e1415b8bbc973b0cc45ce54ed8e9e1d4c61654eba9d653b428184fd17a52c3628585011619540e285850117a9) (ReplayFast.packedGroup 6 0x15ac2c9513ba27610ec7994cff8bb633fa1d6c3b3075a0ec29e3c1650d76146c27852cb81ca13fc96593c72b415456aa48fd6a91f213ca8a5489841e523a15ec67305be0af2644c6c729112e2e1f98b8b1bed21b610e91c08c1b17a4644409f80b6179c1c880330b9208ac04f860d10da1eb48d3877509165112b2bc5f5238e0932b2ac61d0a6e10c2310c0b50c420992b29d5b7094d419613d8fc29efb14c42534f679ece0b9c17c90649ecf3df41708f66aca3148cb104d81843e058c6c0564f8d7a4c32983c20d06ce02ec983556d8d5e140cab652eb86b64baa8ddc76323754c0e98191c6ac9b0344aa3564b8b76129a9a5c7f5105a1914072934b01ca1fd43f9878f111a041cad380b90c4a11aa9c1c57f270559269bf82d4a76f0b94046485381823392415c4110de2065475193b710a6076441584728683063c1a052a58ce2046495256478c5654baae7c0492b9d56661fe9442820b04140ec810a8db71d2c3f887f311462234acc86daac8b0394a1256438a9a10449db5357841a03949ab8c94a76f162c9db852ea69b107c2b2864f269959063128712a57b4af495b5207a40e3d62aeec45b2bb9480e07c95b7240558fe3a6858aac7b15bc38c54ef84c202b4a77563b8c8e1d4463695a0ac731d449bd95a0a15f14cc2504f6ba15e3daab1bc2231add58d62008b7aac67265c4c9802eac63093c613562fa20e111c8b1562d8c2a10c2acac4672b2a11bab15c22328560c12b14c4ad098a3d0aac1c2312b05589e1618320ac4b4e6c0e556238a3e588604e818483db07ec0f68186ac3f01246dd81bf23890af62f4830f0c0621e43de87d1047e003415e4d179a2e38a2697c5d91a5e34d2b0ec70f1e0d126e338849aac37087c0c15619ab4247bca9d52d38aa64b4a428c52d10832144420561786f2195c3a352dd84164b72b0ac6570565584e2b08808ac23146491e560f8aca109aafac1a52be958360b2960b84260602b04c7590cd9581e04e840cac0b11ecaf991bcac071bec2e284290a8958062b0934eabff069c3808350abfb1fdc1c155e9abd2100aafdc5dd0cd957e62f083b0abef19f491e55e5872e1774af251e58e5e1cb48f255e9abd2201aafac1a1005d57ce0f984790a8d166e10f859a8ee31d6c3b855f1817a33923b8c21f0ee157be23d847d0e7a07e427a551b8dee151aa08c7350e561b8a997c1a7265d1bfe3ad85612a36504237dc6fb0dfe1712a64c759299157b60778480abd701448d055e98096102aaf3c7610b25579630a85c4a8cf19a43a34837906e2272307c3ff28cd028e2bc85750146183c20e4c4b8af215d42bb857318ca0f2462555e38eb6501aaf0c64f2bbf1d7c33646e18d761b82000c7b90f06000240bc81708395776055804d01a9576e22d95d981560352aebc4d105fe0502aeac0a5015646f220bc5790aea182c20b546b8af215dca355289a512574e2ba85770232125aae8c46101ad573e092802eab9b1d948f855cb80b60f02925c0510bbe114c40340838106492aae4c60b083532d632285591969571e28d807eab8b51a49ac84dea46b193c91a93deab871a7c3528ca2ab830ddc35e8746893302d424c55bd80de56f2adfc21f0b2945f635d86e29e8b006c01480d49e4b45f41264f179e2e3c941f28f44ab7b17d41ed55bb8d8613caadcd37f059d56de34286810e8d56d635f87470d0a13d27f2c4b51fc956ce25c90028cf719ec33c8746915708343a788ab07094dc61039370ab630834946c359070536a6073928c9b4f36a46d382029c6f084471b55af8d721adc2e255ad87764f9aad5c617191556a63af92a30d6e1a7c37155a78c8a198aad2c20d2b4947961e491e503f21202ad2d2e30211568e35e921eab030acc07c86592b0147fe8ff81b4ab431d44a01559f8eae1c42acec3c927cd566e3a5940310c62194451888d0dae566639286649c8f391c04640818d3e321a03fc6bb09e50006040800100fd565e3b0851d0b25565630a8432ab270f5ca8395918be21d1aac7c46b08ce56362ef91a0ab17384c37b93950e2156262818f1cab0f1d842908596a2e712cc2659172ab0b053c0a48379253a080c0cc9312ab0708bc14e558188fe490414e54b5810e52d2abfc5a9234155f603483d8aaf7191ca9e5579841a0e0aabbc20d0ea632a41c147c98c8e0a243e4953d8e9654f278ec6450e9617f4332888b1122210c78e5575a5c6041aab9c393072a34eaab0d5611f3946660208237233204fa898cf91226213348774f1d905a3c72ab8c5a92acf559c23d556f8cfa12828c4d18906c60d6459c5189a3122d12ab6c5fd0db555ae3228e5ea60f4c1c085556984e63f72ab3c3dd00d246f218ac051076507763f887ed0fae1f840ee8314aa7f1d2ca9f5375849e05fa98dc74f042247b42859374801f003c71447ff843e14843b0877086ff1d4c98d837e828f176c25d87fe8283051c0028140996b1d4465a5565899a12ec79f55619f060f947c7555d872a5582558c5590a962ac22e8d08b07de429a17ec5d105f922ee2a588ba8533186c14c550d8e965432a08c6f728214cc63249330a95700dc42a54918d8252aa992c6f72921309e363932489270e442494c25aaba309461584f9184d558e387830aaac317b42e251c984ea40b21cfc62d23920e7aaafc4451de15026a048c429e173ebc7854c25aaba))))) (q (q (q (ReplayFast.packedGroup 6 0xb544d0818b049a25741ce8779203a0c44833452ba26226ac4c78395117e0e5ca87899b071224ac073864925e215cc1b883930732546cb1996bb134e24142a7820b0b0e217c413877908ea11cc0ac83bd134613d435686bb13621d34438852b012e3a3c1f39100ad77546c01583930ade56560669594ac67546c4d388bf03160644482856f282d263e012898f117e4d9c1c985b7013253c2a8dc56527754d9e1ca83972a1d44c645f875b2262263c28f9406a2635ab44d388bf268e265c1ca839707c2543c4cd89a108224d9a45fc389056600b4012802b072600741cb88bf2c6618e42348025003a00b401588bf2c6644c499cc56f01a144c6012801d005a00ac45f963312df18e4b5a48bf917e5aea469c3970732546a45fc8bf1356234c107838912560e5c1cc80bf26de4ce43c38255104e25bc7ac9130917f10d4b5888bf13355af61078106ad775ac44cd56b98ebe1b8a9e9c20f27a6162ab5bc20f257d5ad61c9839708c95a9e0b296a6ad6752e490056b1872a0e5cb4c56af8136101a9b3c99707260e5c9b3898ead5b15849dd438985420e22b55c393072e03342b7846cad5318f490056a7872a0e6428a84ee937f0e5c1cc8971265e26fab52c9691ade2802b51cd6f12c15a863128662ad3f232c6b788e4ad3b1d342c2850b0a02235478e88e498db31b42c25659acb2284c3a88a14acb31d2c3a68a10ab0f457c882843922790e2614f8388aa7f23f46b78914a7770e5c1cc8db890d319143d14829a60220a443452f18a0a26821c4c2a3071126be0158393003a0e5c0688466917f265c469802b003a0e5c98286ff120a034c4d380bd2a4d0e261c48997117e263c4d79169873a268245fc8bf08130e4c1ca809d0a3e10224d7c997135e16bc2de83930c7a18ac88448bf8712265c46990fb133626bc1c989ab0ea222fc31592f0917f234c1078645131e22fc4d88e4b8a1654fa45fc8d3131e4b2c4d18399278d0e264d790fb1336234c1c9839522d201cc72583891a76263a1c4c0730712148c202438987c226ac3a8820f0c8a22fc1c489b11e3a268c35785010b1a4f34431885f10ca210c413878d192a4ecc02d80a1006601f43bf89a10ed6056c24584dc9e3b0e541cc81650a3213ba725c0731c96147c2024e4ba1f6266c4d7898f043e0e543ad856b0b2e392cac384f713463c744d85169935e45a43a8874b135626c42b592e1843e561a8f7c51d2cb145a646989af21f6266c32280e507260e5c8b489ab25c215ac084878f11224eec3315169a2d2269c07291eead2f1aec28994b0a5c3081c9828904a3df083c084878d10ca4adc2a589a0a2d30e5c1cc93250dee241429f85490aca15844cb89ab017a31ba87dc65921f544c699789a6a1f70e541cb80f90905439e1ca83970c9e120a829d169222a12e48ba500f8732141428484fb14264f1c500471b8e36439c81a826f1fb51c6e829871b201d414e135827920a543ce3aa940523de56c27bfc393073244c41ce8f7f21de27844ee8551090e443a877c39d07260e5c1de90fb13fd3dfe1c98395073243cc87784b71efd44c61c98395073227444e489cf090e0ef489842a7922607760ee930513f1077615381dd033a27c497088e107260e5c2339696ad370e541cb863f0c8a120c4ed5697939a153405f8f34ad2b0e4c1cb8466a5c30a9c0ee819d13e2066c4bd92e105562682970c393072e4b8449b82a908ce59fe2d785bd07260e5cb3f89cc854f07740ce89f1033625ec0f9930513f20a9c4d0969511c203344e6854d06b24342b4ac75501721d241ac931e854f4c144fc80b903ba066c4bd8395072e5a544709697054e24dc12a933913b65a66327847aa6734ecc99c8cd6ad2f07740f9969511c21d2498289f9041e02e40ce89f107260e541cb89fb0ea211f44ed940b0c8a2734232862523e95a5698289f903ba06744f885af0b7a0ac406689fb139a18f4315854d22bd1d261ca839701c603943a44951a4aa1be4180871483bb0774b498950a38703e48e15693842605440e753bb8c4a11929c9c9651ade27b23a4c9db238624da1c0c2a304c9077616b85c10b5e16f41ca839703ba27f4355871927261be438a87490e5e1d643ae875b13f618f44d089f906c6491c23d833104220e04470934b13b54e4e16b85af0b820774355802d05a60b920eec2d7272627c42e0802d2776259416893db12f61bc415b83992376084c9e389a12b0e27b4195835713f21ad40ee8380a7771d5c16b85c1005a1af494d82d30df24fac38b93bb243e4f82b48d349062a0732b47c21327d95a36855900105da435ab45c50b0a0a2fdaa54d4a918055a262ee863c8a771d1c29d9652ad0f1c343838746ad0b142c5bb568382c60c9cb40c5f10d8e5192b3fc63d115d59f60c7855b06c2030496e43f98ea217f428583f8acf73e8425d9152acf315342ad855715ad59de0598432aceb17c435d9464883311c420c56638c9e5562642c395079e3214b3156738c22184c3a354a3a9f6528ab38c7570dd159be17984c719fd59b633e84a6acd702b40578622acd31cf439786e8accf1a7c35285c4a01b4024368900cac53084cac281829f133e342608f889e7b58a479e84b91e9159962f886bb07bd58beb178f36acc71aec278566197ce141c5f0565f97ce14045f1565d8b9a17a46fa565b9fa21b3c7ea56598eb6) (ReplayFast.packedGroup 6 0x2714509896f13ae0e544798e3b13d627f42ab8ed9056214ac94c885f104e3d648c0492191e625bc4eb89c514260e541cb89430ae228344908e3b281627aa490c921138a284c10589fd12de275c2ab8a15245621ac3fb8e391ca614aa4a1c921138a284c4b789d71db20e5c1cc932f1312250cb2c967c928726244a189c51426248410588f313fa25bc4eb85571db2308c158926e928724844b780c113ad23ce47989c5142625bc4eb89fd0aae3b64107858710ca1e3405f936f128643ec9d989eaa80f11049d951b7a36e36da4b7c9c5142627f41c9839712de2854b2c951b141a152ca698865111a52044a194d511e6327ca039426a9ab52044a194d310ca223442f92132a3628344b78a1521ce2714b2c8a131db24d9c4f5866319ae1894139827527f65aac490548192de2854a69886b0fee0e24a408e53124152062b79480a9a7271450989fd2a3628342a5896f2cb23b642c254b1a6ce27aaa40c9c51426546c4b78a151db200ac1c994812b4223cc9b39594a9035ad4432888d0c4a25bc50a90e7138a5964331496faa3625baa03c625280d25be4b78a0d0ade2484a4094a79c7214aaa40c367138a284c4fe854b1db249c2a03c0b908d14ce61de9124938b27f40158393003a0e5c1cc93392902275c9828921138a23cc06980bd24023cc4789870f140b12e479d49c5ad5a28343ad948113ae27f41c98395072e0e64a87940713d6104487a9139073a121c4e28511140952062b5933987260e5c99c945988ce00ac00e9305268e034299cc9fd005600744eb875b2d5a4c1497b8a0d1242034c4798551017a3cd28c0c2a91285257e76c948910ca1e341078393072e257c496936f22d202e48c089c292bf3b64a44886b0fee1d341c495b127ba47b44b88367065e1be44839339298a257a99cced912964bc6198946c98f70d9c63d4483872a0e5c24148598e9a21628edc0e501c6243c87d88f6a30318e42365169841e58e289dc95f0bfa25aa89ac20f24bd21ce32494d486e3449c1b88ed91f8a17f44395127872a0e6435786b12d49445e1ca839912c635bc4ee50f9872a0e64b4f4923872a0e644918d6f127143161ca83990d5e1ac4a9f4e899db208d40158e8893ff27fc6b78966a01f039498f4fdf9fbe2472804c213039607c40c14f7b8c7e11ea241c0ef09053b6676c84f707260e547bd8403201e27021b8c36b06e20e2449f4f7ba01213fc27c8f7aa11f0ef499850718ea61992807d00f13f13f16322864713ca43ec49f4ed989ee3b647e2506981ca038c8b44fc5a01241a427d85031f8941a64dd84fd0ffe2712804c4f71b3e402281fc2a911d540268048a0113da13dc76c89bd0a121ffc502500993da13dc2828ed913793fc648e856f13a53dee7bd89ba9fcf43ec49b4fc58ffe27f27bdc4f71db30e4c1ca84029b3f0e541cc8d9e9d2302ec6724e8b9d1609dc1358ed89d173b141388fb69d1344d473c4e8384f63f62737c19b069939ae86283e521c137de4e783bd139134feb5696a70ad6460224ec5770aea12724d0c01310421072202c01d086a00ac06a42e187260e5caaa423587260e547458395046a0b5c1708e911ff2449c2ed8c99086a00ac00e839700b6476c07e80d522750dfea2c8df685c308d41cc8393221a0e5c87c8405005616f417083890a5624b415682ab04ca270c46a903f04aa26fc2948225217627041388c9e85c30e4c202818502a252044834235880a0e4c1ca894b05c243c47418fe7006e268411a908f06fe0cc445c911693430e4c4a585c1005a257c168906905ce0adc7c38e6f12e10b86202894b0b8200b417089a112be0b447e282b712e23f647378d3e934310141ca82e11fe239ac99c894b1f9e0dfc19889a120110dfe20283890a560ab41558f7b11a90b86202894b06fe41c416d82e120fd39ce35e8dfc86ff1014739894b06fe0a8c15682af125a14ac46a836325e23a2432496b113714bc6156852b055e235410693dd06fa27049788331063a529c4e24e8981c614ac3fa87ed0f1e484c143826d1d110dfe2028e731296270ca5890fb07120a8412089b906c6235497896450c8a09ec1bf54b1880a39cc7bd94d311a93dee07e91e905653a6e91289c09ce7170401682d120e2252c17082e71ef6257c4a582b712e2170401682d11cdf00b400e93db02ad39ae7358e7307323a6c202894b0b8200b41ca82db1cde0b441698d6f067226f44df848713754ce601c80451cd54bc6195833112be593c4e252d1897233fa8e8c6470c8a45a649890fb139144c635686af2962273a873c6470c8a27ac87d8942936347441d249ab8e6a1cac37249a78e6a1c4a4d0c5cd1171265e106899702120374873499b841e1d542c6886b0fee21943c6885f2426266c03989a12d621d5401585bd07260e5415182652af2269c49989b91d1209c496849a787260e549d98d3b125a268e1388cd6932f1fe44cb49a1841e0e541c9840700e6266e3fc96b10546265e8ef8932931f119499c846892bb0ab4295492b855614aa482c02b0b7a22fe132938e8b6f1534a4b452b931e22fc1c98395072e543c4cd852b132e16dc4829325134e10448b490f48b6f14ac4cb91311356263c1ca88bf072e543c4cd83891256039c32492f10ae60dc42e0802d004a0e4c2db83990416156c2c3885f104e11d47ac83bd134e268c99788d31ade)) (q (ReplayFast.packedGroup 6 0xe5c31f864508f6243a45dc65d013e1ca4982837103b216bc2de8393072e52e4b5488ba92473c4c5028f3091771ca4378857506da22ec3a583950732474443a86af0d625a8c4e741b986b61bc41c98399037122ee3f58d3f25a506e63d387eb03724b4c09984bd21b90dc604f802b072600741cb93050e5227441b880d924010dc61b8809f0e521f362d785bd0c791ca61c983970ad651621b8c9f1013e0e4c1cb930512320d841b889d12972157406092012c3a3cec1c983991dfe12e4781437187260e5c31c856b08c9027e0ec809f06e227c4504874d1db20e4c1cb872913a218e4b5889e10f9a239c23496ab08ca02e448c8549031e0d8496e47cd9db2500c42f886b24261fdcad883892a8224ea394c74d1db2155c39488e7041e22ec2c6893b10d60e243fb95b08e530ac4295835926a90dc6394809f06e21f344ae48bb841e522405f93b88f9b20ac76c929910be213c45d8ea32d621f3245dc82b03b23b641ca8399139a22ec4e78d6f0f262582415c54b0a9a27323e6c1d91db2276c45d89228e530dc404f89d30e5207643a789f90aa25ac44f28ea31056215c32487f7127e56c481f472993a627e42a88389127e5ac4a4b89e486e3027c0ec83710c7210d40ca833907260e5c23284690a923fc42b780b90e521d3c7ef8ce48e530e5c1c9863908ca15bc234802b003a14ac15880d086e318e40ec8ed907260e5c1b88729122621642a788610f4211a405c94768e5318e42dbc393072e16da1b8c63907260e5c1b885b78ade11921b8c54b03b222ec3a696b10de215d41b68ed9072a0e641b890c5121e24546b788fd0f260e2447b864910e2217c2c243719db2077671c8988813f07641ca83970732596404f81dd13f6284450588bb0a96280c6b7896b06e216dc1c489410c9257bc4f445b79db20cbc1ac927286e30e541cc88bb140635bc4b586b10de215cc2a5836d1db20e5c9248871123e217c3b4820f2bde5aec47741dd813e596476c81dd13e228241b889e121f64d9c49d916911cd0dc61b892130c8a16dc76c92e910d61fdc108928c8b6f0e2449d80e725c90dc63228ed910be222493c95a11232239cb5096aa83bb59641b681d9072a0e642ba86f103ba449c4fc8fc510e221d439488890fd61f342db837112d235bc500848712710dc62ba96591f8a07648938875108e27e476c877b1402250c78e89f92cb207641c989c10bfa0dc425c9106928715d47e2912710ea1fac438888912734b4c21a8ff113ca0e4c1cb84650c4a569a3bdc487290d16de87d9367127e4e1c47541ddacb2076476c85b70ef64d9c0ee86450c8e276c49988bb0a960e24491d1170f270cbc67841ddacb207641ca83990f260774490c6af0d624e4a0eec36d1db24924489856f03b91e4eb2c85b70ef61bc42ba836d03b23b641ca83991176152c2c2885f10e21ac43c985fd11e644ec6b789bc91e70e4c1ca96ae8f273b64636477b8de215d41b681d911c222ec2a590f90d621b34438885f2d391b36322864711ba43ec46345b7832a1bc42ba836d03b23b6410795a110be16dc3578c510d9916de76c95a110be15d40ec8395073216dc4f68d6f12ca1ac4366c8710c8a191c7f389da8b6f3b64ad0885f0aea152c2db86cd0d6221c4322864713ba43ec49c46cd9db2568442f820f11e621c465386cd2c3245a41c489228b6f3b64ad0886b10be083c1ca83990b6e23cc43886ad09ea05643c980e301ca1dea479c6450c8e1dee88b90fb124516de76c95a110be083c35888710c8a191c2db8389065e58622dbc395072e0e64af78932813f59641b681d9072a0e644a1809f139a274c4ea91d113a2236445d85730a961bc495b896f139d027e0ec8395072e0e642db88f3013e27ec5088a0b117657bc501409f8b6e23cc87d965906da076404f85750de21dec8938fc513ae1ca23bdc6f10aea43ecb2c836d03b23b641ca83970a9a1614433877b1ef621d23bdc6af0d62248c3bd90f8813f0db40ec8ed907260e541cb839913e2282449d89c511ce155c2b9858501c658ec323820f193e217c43292bf242621c43c68441088e0a1c377810921d6027c87b45b7acb23b641c98921071216dc322882b13e2282449d88e70aae083c9e68c9f257e02e48fc4921acb23b64490882b13e2282450588e70aae161410893cd10ca4afc3c6940693134a4429545b79422282c2db894092874d9c4798989128627ac3228649128127aeb2c8ed9105627c45048a0b0aae50bc43289d7911a4e624e2c39507321abc35889fe931315e4b2c836d03b23b641ca8399139a274c4ea91d113a222ec2a586f1139e25bca174943a6ce23cc2bc965906da07641ca83990712250c4e689d313aa47444e888bb0422152c37889cf0ed225be6b7885f287e25824a1c38926ce23ccb2c8ed9124220ac5048a0b04224b0a415c9430a9a20aa4a1c36d03b2449c9fa89f892431c8c3228a11141608440ca964291e759641b681d91db2276c4f289e913c215cc45d854b0de2445c2c286b110ce21d4323893327e20e220ecc1d911e626220ecc399072e4cbc5068ed9138a284c4b789d7128628544fe8557285e217c41390e71242308c4f58411260207649614c23a1f62412479ced9138a284c4b789d7128628544fe8557285e217c427892111e60e5c9928a0d1d4652c24a1c9210732250c7098a0c9287) (q (ReplayFast.packedGroup 6 0x27c0ec8ed90b8216bc378874d0b0a218c42188a306da25e44f087690ae20aa437c87810d1a1aaca6289630d620cbc36c47818df24e3c109819b06ea10d476c802b0b7a007413287810d26253c0a894c50396258c06a86b10ef603b48d889dc8f030e4c8858399073a26e478e89dd090e454a3b4c09f12f208642e085af0df21d643b486ab0e291da676c8e390a5631ec487819b2d250db60ec874d1db2161443188a30432027c20889c512fe0db44b387690df21d6438a868d0db238e4197852a805b066c2e0802d27b65a4c168476992ce027c4bf81d9086a3b642b8879305510db6208836d03b21d3476c858510ca1e343b488e686db0e541cc8d6f013e25fc0dc81d906da10d41c983950ae25abc0dc809f1db20e4c1ca89bf0a4a0e7487790f086db1be44e294c505520db44aa4769817e4eca378ca090822279210cc1b9013e0e5c1cc8219130e4cbc50586f12ab60e4c1ca8397073257bc4f484110ed243d2378c21907320e5c04f8987265e282c1ca86f1140657bca3f89e88ed30e7478e89c28de30e641c9910103b206e410c809f130e0e641cb932f14161544378878114221da4357819b0b8216bc3d486ab24aa51ec6b3896b278a05742958d41065e3dba3b4c6af07320e5c9978a0b1db21a4c4ab86f9298a25ac3bd883f10be4a643b4852b040a494a3d4c39922a51e0698286f184320e641cb809f130e4cbc505878113d210443788a112d4e1faa3c0c21907320e5c04f8987265e4d9c48f8435005600741cc80d311de02f43c0955b1e611e061ca8397073257ba378c21907320e5c04f8987265e282c48f81910372154421a81d91db200ac1c9801d0b061d3493c857110be209c3c089411eb227a49b380d311de1bc405e8f19097622da3c0c399072e4cbc50590fb281627a210cc219086a1d262d785bd07260e5cb54440587260e644914219886a00ac00e80d504321014387809f086a00ac2de8395072e543ca5c93250f020e5c4bf89790c56536a202c4350056007406c809f037208642028395072e543c01585bd264a07243a4878196e24e3a3a4c97f12f20e5c1cc841122863e4c25e9138843310d42d785bd0c7a08622c4d0891ded08662c486f9277606e40ec85c10b5e1c649c4922f0e2e1aac295875b04321d2476c8a0919e20cbca7189668e9306e42a8862b22bd16269dd81b9013e25fc2a887490b120e4c1cb8399228a443c21c916e8b1306e404f93bb12fe1544243897d0c560e5c2c491468e9310d43e646f187260e5c1cc9145221e10ec79f4589872a0e5c1cc84112bde25e210cc399072e4cbc2a8855d054e24643ad8219033625440e743718df253121b6c3311c010d1639a8714854f155c2a88a08837307640dc89fb0e96027c4bd8ed9068a06ac9c782a70ada27e41b6893707120a34108969b25850db60d582a70ada27e476c85490b0a217c4138399072e4cbc4f88f591846276a1a2c1b907320e5c04f897b265e10d41a28571297259fa1a2c75b0372027c4bd86f9086a16bc2de83450c7a1c5a1a2c75b0372027c4bd86f9086a16bc2de83450c7a1c4a1a2c43507260e5c38796b2837307640dc874f07320e5c04f897b265e27c401585bd0562244c1c0938e856306442aa836710a506e604f897b07320e5c99789f1086a14ac15888e103720aa448980bd2d62549c4ed42a9871224120dcc02b003a03520cacf511e5e43fc2208f1e813f06e40ca809f27761524469818b2a365ab476c82af05565964295835b19ca49c406089d28373065404f93bb0a920e64709951b2d5a0abc485891d123e4d9c48786451db218ac97f40998056007404c80d91bc9065604f93bb0a920e6470996ad03b23b640ca891d11861d34107858910d61fdc0dc41dd8f0201f20dcc74d1c7256c42954195813e546cb568ed9032a06e40ee89d28373027cb5681d903721d3c4ae9658837338e4295835b013e4eec2a488d303165ab476c8e912cfa23aa0cac09f2776152446981f303e2062ca8d96ad03b227e44e688e10e921d341058f11017a040c1ad88b700e614ac0998f64813f027c3ad934f013e4c143948371032a1bc40ec854906da06e44ea890b2d622724154893106c209543f2834485534c14394890b07120aa43a7835b1d2223620dcc36d013e0dc41cb83990f5243ec0dc89e92d4e10443f5d55b227106e60ec87a907121d3c87d87eb0a92027c394930506e200ac1c9801d072e0aa406992010e1e06e448788c301ca4e5a0dcc1d907121d3c104835b03721fd41c147a986da152404f930506e221c44a088f72d6224cc75188570f5208945be852a90e30db42a4809f260a0dc4438891f2d62525c48748718fd60db42a4809f06e20764112852b04120d6c43896b12d4e21d4a4b89dc90eb1d3c45895fd10ad21c6295835b0e9e06541ca839710e2543ca4b89e890e314acaf888ee8fd70db42a4809f0e524c141b889fb139a244cb5889db1d46215c3d487eb292e24da3f5cb7d07110db62a4809f0e524c141b881d9072a0e5c3a588bb0fd60db431f864508f6276a3f5c1d9072a0e64490436d939a1bc42ba836d00560e4c00e8395072e21d443888770fd622244ed931521f6543c49b80d323f2509a45dc1d90e96152404f8729260a0dc4378857506da0e541cb83991176242c862893910ea21dc3f5890f116257bc48a4939872a) (ReplayFast.packedGroup 6 0x3b641c98397142243cca99898706ce0d8c016c91f12ae15bc04f802c872f0e4c07e83958c721b5a1c9c1bb01fa00ac00e80d5072a1524241807307020e5c04c8073294e3b6401585bd07260a8c13289970f121e344118865280a27e405f839d1f62524a1cbc01d005603543a4439583764eec241801d01fa00ac06a80250b5e16f41c98397073201cc0bd93c7070222bc31e94a701323b64b58899b1efe27e21c0d4a7041a3b644e9906924be50120ddc0250a4203f404c80251db200ac1c9801d072a38ac06895e70ad606ec05d8f1683773b641c98395121602fc78b410ba94e3b64015801d0ea60e0407e820d02164c1406881bb08e21fd43c784d5046a01cc084930723b51356290802488e303f4015801d01a2529c3a980251db216f4abc84d5050609942908e8a83770094b4b8099294e1d4c23885b71122569c31281bb2ae601cc9ab85211bee15acaf345b781ca0094a53820d1db21e3c08480730b6d042e04c94a7041a1d4c76c8393072a1704a02953310ca21ac3c6888d0fee1b343788625284e569c26a856f2d2a02e408580731a75135626a90fb06ce243a378c0fd0daf00ac1c9801d072e263a366ced9294e5014432878d041a54cc07e865d0b5e00ac2de8393003a0e5c06a863d2402474483487a304fa041a2e0c0fd0cba16bc01585bd072600741cb85c113a60354b5445c181fa1974a8d8a09004a0e649e38a01294e0dec04c839513f2121c15990fb267227921c0c389070114ae32392072a5d0e061c088eb012e120eab9809887031974a538ed9042254cc204836306ce0e041508ed9294e1d4c974886b0fee08440128757005616f41328483271e1be426a88f90c8e1a9cb2087a28907529c1088099004a3b641cc8927128e4f1c0a6897d090621cc4bc4381805616f41c088cf117e230a1c4c7ff00490e0687d8099004a3b641cc88dd11d623bc9e395a328d2239446593592659026604c88f301320094155852b1db2025c11a8521138208444dd85af2526241c15784092a6625c41b1819b12961d5c35392450df2491c6d687128133009404c88d50b8214844e083811db20e24295892d055a45a44e14381804a170429089c113763b6446a820f2a660e04039802b003a4a4c1b18359120e252c4b88151042649942b7819b01aa072a2e0c5c11db223541c4852b125a0ab44e191691d35170676c823500e600941c087ff13810e0646a820d1db21d542c6838110ca26e43c690fb0ff224b22dbc5210469135672988f688130d64a9942698eae09a21c0c0e51ba10db63ee87b485531cdc38a42a78ec61d7c1594219a3261fe20ecc693066222aa0dcc4d510761f2a04fc02b0b7a320c98c824104c90096012809987260e54a384025804a0aa404c8907013e0abc4e1409f9db2076415389c1013e26fc42c886b0fee394c495409985520e4c1ca80971a750096154802526ce5aea012c2a9042a0a9c012809f03b23b6401585bd12ea274c0dc89b506ea4e3c0cd8c231056272404c88631086099407691b10a4a273c10c9131077a136a154c36d054e00940ec82a9138226d446a856f12bd0aa610982a7004a027c0ec8ed900560074154897513a603540cd81cb278a054429592f112990aa62db82a7004a027c0ec86250552236446788eb0c724e3c1c088ef27c21b3432f838885530e5c99282a7013e16bc2de8393072a0aa431e83810ade02e469d8073081225ec4c1897f130e152c6374409842616bc37c938f27b6066c01681cf27c2487c6b3872d0e290aa61538025013e18e44ba82a913a63b644cd43818b5e16f41c983970c7a15bc233436d854e00940ec836d123a242c48388c3041e0e043128639123e24e4a0f4381854e247448381d91db25224432878d10c6228c10791db072a0e641c093a726da08d21c0c72d013e240437c81d9054e24743a690c51db217042d7802b0b7a1c4c34686ab0db21b5c71c85fd0a56247c19788fd0546099498c436d854e009404f81d900560e4c00e839707320db44ba89cd13a606e446c80d3265e154c3a681910ae202ec78c9565116d0db6153802b0b7a0db429284090c720e0474444099db208d403982a707260e54b2c840907124c1ca4c88d4881300ac00e8ed901a216f413284059d1654421b6c9af1b3e07640158393003a0e541cb80d108d21c3c1b68d3b1a5a05eca4a9561290a1b440d690d286db26ec46a80bb08090a9eb538025072a0e6439489cf04320a9c4e48409267226d2153c729004a0864b5889d5054e10244da42a783b20e642fe914e843300944e6905d0373009404f8397073225d499789d081331d342c24025804a06e41c98397073243d489c80990966450c89e870f1fea432413c914081330e4c1cb839921ea12e489c4025804a5ab401281b9013215b41b681bb04321c3c20882a712310db62b684352971086610c96b10ada243c0dc81bb0e1e0a9e060840483770e4c1cb9200813328fc10c4025837200942a493bb054d00960dc8435013e076476c839707320db4293932f13061d342c288650f1a1bc470988d312f200941ce843b137e02643b4402587320e5c997809f1c26240410588d303161bdc0ec874d1db2161443088230f420e641cb932f120210d40128393003a4fe4a5c80c11da6113c13981ba8ed34ecc467436d84325ac41b646f1ad6208621b6c1b9086a)))) (q (q (ReplayFast.packedGroup 6 0x1e044b940cd846608c49428409268e260423989850ea206ec3238029019a08847d7866311261fdc42c4473805210240668221046218e47854409846608c4942802908124c144c04409837608cc1189285055e2614155896d0c8e25cc11082110c56397a189d06b20ca3b8a110c4090cba06ec2d885bf046211cc12a82210c7a4e42110c221062600a2239c221005211cc189c0cd062511ce204865d046608c494285b10b7e18f44b9862b04623ffc1359048881308841198231250a1024155882888130abc110431384620c4c54a8ed481df03bc8de422188120d64239840906ba08844a44409846608c4942847312da08842044473855a11ca366c0bf0c5647d2239c029278a1b32204c363128908862048029844208cc1189285005223fc0dd82550fc908861198231250a00a4420883b120500a63c8823304624a140dd82830052006c378822110a623340688f0b04aa0acc768863908e5088611093472a861bc41198231250a16c42df887112da20ec3cc8f0a90e308c47d781bb0b6216fc12a83610f3240e2378c37b05561e441198231250a06ec014801b0de223323c8c79101fa00a400d80d10f251bc606882550de11e461b0823304624a143c84841844a08823e5d3dd242a0a22110c221037600a400d82550f9621c4136826f108203447804841855e08cc118928511fe06ec1198231250a2614323884090e31f2c7eb4859a7ba0aac4b6484185564c744b647cb846608c494281bb04aa1e4647f83671c7225b2366c1bb05060aca110c23304624a1411089810f221b344b64791846608c494281bb0052006c15580d1119a3ebc3c882ad13090886110823106c240c2110c7cb0fca0d6411089028fcb08c41199027045e4064814830f24fa23ea3e5c0290036034436686f11c72240a3c8c6470ea24e7c91646f184620d8476880bb1c722342366c23304624a1441d903088e7030446b437d8fea0df2204c2330de10cfe119822f24f90c460b295c683cb1d443228791276506ee18886cd03760a8414f88d1054623b40f287e5119907963e588db0c8a1d541088573046608bc1ac840926aa397c2a4862503ca232464488e30a02593c47841e583ca0374ac1833d8e5e1cdc38b41e586de08cc117823120be40c40f2901a837706ec18886cd0f960a8c14f89ad13320394322820f01fa00a4118801b067e18943158faf2c9a264c05c856f020e21643c3882706790cfe07286450ea2083c3319371257e2244481882d067b11cc2079325134a152c4cf41bb86221b340dd833d10e2083c3e593550a920cfc06e95830c7e1cbc39b8e5f0c4a1c5a19fc20f0eaa03f49aa93dd2a6613dc19f87f3111a1fd43c78549046250940849363017202ec03989c72a8e3ebc486866107ea26dc2068453264a21042a589de90e30d640dd433d86720dec19e82a3105203943aa82312a2a4c7a36bc4f7030d06ee18886cd03761f941518984867b1f2c15189e683771d5410787cb04660cf49aa93dd2a6613dc19f89770376277c2a793db12190cfe3fa882d0f1e1524b2295772ad64d2c8ef8c95089201cc1dd840b13650cf63e587e512ee08c418993ab04e609e47d94313846209c413b8fb286231b5c36687cb13c60a8c507829f054226a4474831106b21f944c04311841a191411896452a3e397a0f2c33d067e0c4418981e490b308c438d47c78eb21f1a42bc0e52b490b767e18fcd05ba3d5a429c8d1119a0d6c460484191be4d2c4ec483f9082281c41f891a9083210448b854b122121062a7855913dd20fe2a989f4813308343a9809890770d641b388fe90570834a9d4829935a0d644c247eb8802094236bd3510dad1f961198231069a0d3c0f987372b051f76106956a8daf1b3415086cd1e8a0a8c36b47cd8c7a551a3e5c0f90cb2560a3b4c84111611b7e20888288daf16fc2d8863d0462551a366c02900361da447a86d701a2550c36f86cc8f2702ec78046cd846616fca658e3912521b343b4c7930ed216c42df86d7019a1e66157863c8daf1b5c11895150f311ea61088e5e8f331b5c78047938ed21b5c71c82b3118a18e44978f450f0302fc780477baa923c023b4c6d71fae1b5c3b4826f21a91da636b823120611b5e71c892906b21b5c49247498dee1c52394c09d04a11bc60a883028377069c0dd46df926a15742ac892f268e24f236bc23304624a12366c92511ea0d6c9a3935512791706329829c8b7b1d3cad245b7803a086c0a79313281a030c0894219843250122d7c01d1bca03249cd45a189c2382a26ac351069a187c6d54483803a1d7c94b44718dba1b7c3a343998b421e621cbce0b2d050e5635c85f687272d6c45a8b3e8713034c990804728310e0626284af221d0d5626084bf0956444a170cf0121a206bc7bc4235841608241038a50837708cc118870106a9042e00e81f901e603dc0c395cf0305027e6f281ca813332a4a9d402d8bae0e92015c7551c6d009635a877a803b0e2400e810b004a529c04c8ed9073200ac47788eb278e5ac4108875511ca237443982a3118d00ae157802507324f1c9b3810b294e026476c8a1113d20a8450182110eaa21cc4a0401d9db200ac00e80fd0376027c11a8073005a03541708380805b03f476c809f046a01cc0dd810b072a529c1068ed914221d54a9990f3260e0d8c0168986813f06eca53820d0216) (ReplayFast.packedGroup 6 0x1cc66d187310e7234dc1788d0e8e731cc417a82ed1b991cc600787310e711cfe02481568e631cfc0fe8239064e1f2c39883291c460b5c97e87fd05ea33747318d8e8ffb4bf41948e231956398c68347cba30e35cc68382d91a1d1d0e1758cfa8e731ce43fe8ce905da33aa39ccd0b19c20bbc687473185be0b6c69b44498bb60bcc65b935e874f173402183a686531f2c49b800f04724f5c49b800f04721cfc3e5857b0afa112441f83290a921d0c39c87310afe499c669809d0bee149447986330e2d1f2e49e894512822adc49389370f962adc00782390e7e07f41938e29127a08042bf81ef03ee16046ef8da70306021c04e918707b2362c6948df905b60f9467f4927813a249a4a2c7310e7e1ba24a1ccf90bb64cfc9af4941927a11242bd8e028f9725043e581fd03de060a4a0c9370bc2152439c8731026601448d083e11a951f2e3e58936927b24dc4a0893d09561f2c70f4941a8f224f21bfce2906fe003a49fc3bb081524f649b893b9d4a386249cc5cf233124ce0209378924f15ec2bf8c250a1624962818c528f97003c2f094311a4d1ea632487ca895321943c696bc889315240f781f7039e3fb419481d10172505c39c87310e2e189422d863908c211242be85811c0e376470c85290966311c62d93ab14d9112619481f70a9207bc0e887390e621c5c230845b039e3fb42bd857d1c0e376470c852909663162194c7a90af611241948b670a9207dcb49892486530ca42a487390e621c442be857f2ade0ca42bd857d08921ea46208927095224cc7f98d6d1a6609d468149339c1e09ec49c4927865215ec2be84490f5231042c092171c1e24e413c8dbd0a523712254ccdb1956333c137852919610ca622487a9126e12a449293db0af60ca44938ba2865307f439f89330651249e2bd8bc906ba0adc6bb44a9926e15ec22487a909521ce40fb892725520a8c49d8acf06d24bf41a993e1197924ee25482a30a9207bc0fb938f27c20742493c57d0afe396c2a481ef03ee073c2be85811c8615ec22487a9159e0da467589271b7924e668d85291a4924de39c87310a921c5249ac2a314fd1ea64928da3278a12a4224854903ee1cfc2be96930f5224dc2a58be106620cac61c8935173d24de39f857d17ca0cc41958c43174224d6b5c964f126708e400747a996ca152c5b044a9924a24d425484490b0224dc0a889330c4a24e42a58c37185e2d845f0864506c61ea249cc4490afa30cc5b28be506c611242bf857d0a9630ec3038be4926f15ec5f3857b0afa31042bf8c3d02a23fb461a8b67090e0d8c6e249358952152439c87310afa16049178e43125a1c5466192b51c0e38646d98dd8895315240fb81ef0952073449244a9895224ce39c87311263152438b44a98a921ce439884a90e292496224857d124a24be4978559298524be566854b159124b62dd85ad0c7912a62be8581242e11242a487430e7208042bf81ef03ee177431e81cf0b76185c6b48353095233dc0078239053a24b46de8d5f036224ba496c92d0e7207dc1a98449124e14a42a78d65125f2a8412a8a7e925b1ce40fb8353089215f45668bc7162e06c412a8d54924f11242bd857d18822b3c29481b11b8911262248e07086e376449384491c0e10fc93d8ccc88933924224492b802a35fa494c6710ce6377471f8d7c924f1124717843d1c0d11262be8581242e39344938de7089232fa493c443088a336a492c57b0afa249456c8acf0aa22b7a492c57b0afa39442048c3492430dd42bd875b0df217b248fc6590b020de4901491d8ac24bda48dc6b5290d18de33594668c6318c431b85c4923318cc31d88e6922f46dca22491585ee4a9244ac5d70996110c3b9889492270a1c391936092233af477e82e91dc1243e17f8f60921b09d480b490b87c63c9a483c06d1a8924160d38701281e12941a8490381764c7a480c72b277923fe1099269039523f607b802e91f70d9c9aa48f98186032444948f7814e539247ad3032b7a309a2dbc1490b6d181e27c95348c0b181c2ce860480fb00d403e45ed8bda56423b4c7690049007600e962891e70074b3348f1803a580a37dc01d0df523be00e95f491db0074b1248eb803a4e6a474c01d2b51239e00e95ae91cb0074ac248e3803a4cca470c01d2b85237e00e8ae491bb00747bb48db803a36521a1c01d0685236600e8e30858b007416248d7803a541246ac01d1a85234e00e94ce91a30074a7348cf803a328a466c01d2819232e00e9312919300748f548c7803a3d2a462c01d1709230e00e92a29183007493f48bf803a46b245dc01d2451062600e818883ab00740ea48b1803a4812457c01d2321224e00e918e82d300740b4402f803a00ba2e2c01d0b8922262fe941c90ef479496348758a9e2daa15fc5e7057d0e06260838090e7191c838487180de595a42cc74b2ad9214e10896189083173c64040f581ea52d241dc75525d120a634290ae8fcb147c6c047998dee52823c8c5cf10b5020e0b080828f03059cb1340818d6e0202378c01d050606ec94e4103841e040a331c74f23f516fe27f887288e719f46f444098aba3b5a110c5ef255d033607b9340805306ec014825504620884818402983760a0c066840905664f1401444098eb2102401480cd046208847858f450ade1c5c39b87c6881308cc1189285019a233411086391e8a)) (q (ReplayFast.packedGroup 6 0x1b142b64c739faa3efc1758f5498af1464b0641818a3206022e1cc571cb20fcc2e14c6d801e0f62572cfd315ca3dd262bcf0f1e360fb472b4c4797e22f842a68bf2988713344ab4c3b92ae134474e4c338c261bf42e24a73a7061b0c2e249b99372300a485c90b1e1e0fa478d490b87de242a522ca4f14e60cbc5224c2391e6483260dd1670da2458a5e4cf1f0da23c6a5e3c4bb09a23d0a5dfc8c5174704a49284ba19d5e3ae425c8eb497373bd43678ef897173e2c7ca4b859d5e3adc21c8eb096fb4f9c7a64b7389a2133c88a4b71898e1324261911e96d717b41ed46c58d8a1b042e2454591de15125a7c4e725412c5e13385bb05a9187630e856c95cb0b9c82d4ab79e423c4c1f28f36956b1b242b649518c2e1712098c95102612a565c6832d17b929b60f581f912f205fa275c06d09d5290e05680fa947f2ad41b08bbe93ff27fc51f90e90da6438251fc6d10daa439250ac2130395284e36890c09423284485f83e9216928461f183ef218d1a6e85b90d307ca430a0a2c69b0289283e8219046941b1bcc2e24a0b983a306c55e4a0991ce1b8a503c0c1017e286a502c0bb1555280e0b9817904052806a428ef093ff421484186cf20fd0af636885cb057927f6364894693f7047c90049ed93da1cd413449f98152135413049f5816620e24e8c9d11e1127c611c80630e860c744a685c493df029ca5649ed8d4e27ae3ab871293d307cc0f581ce93cf071c0e0820293cb148c36446018b461802035c0a900d64bea4f1c9b31ead01ae05485f9038601ac37049e1842646c24efc84126ee18124eec5e713a9276e449894893b31c2433d49d7809e118406a49d58b9a37d24e9c17502fa080a4e8c6d11e19273e46480d4939b15f412649c98ebe1be431a88e70ada193447449c79bfa1b9c2ee88e6938b3b243688eca938723ac10149c1824600ba4dfc111021a080a4dec893239926ee5218a5f065e292a4dcc32d172526de197808c936b1bec29f49b385e60bdc80049af8bb231d24d6cbd9065e2e6a4d4c0b3015e1f2a4d2c74305a1267e30e8432884b109431149978ce21e720fec99703f9266e13c899984ee3d1a4cbc50b0a062dfa4c9c1a3005d263e4c782f305b63d8a4c7cf6d05ce415a4c4c1a3033f067c01749878dca1adc168497589fe2d1a275c4eb169d1a56026817102ee23244ba80d3037a1a524c2d5572931260e1ac9534919b2334089498183d64cda4bfc37702c6080a4bece11044525ee1bc8165042623948d8817f012223aa4bcc14b02a61bc24bbc3fb0b4125d601488c9009a232c06949738eb615ac2cb4971843e0594a92496f8de20a724b6c28b0c4125ae0358067040525a61f98cfe92cf016c1f6807c92cb00ec0d791a492c749f461384a492c3175c958495f910a25760de820292af255c4ae8fa509963e124aec4b3096a3e324abcfa31f5125560588202885f10bc216861d0a85241e35d85170dd1003e00789068bdb003c2f64637801e18da238c00f08e1254600795b8929f003ca51494d801e59ca29dc00f0a75252e00796529293003cb474947801e5a1a00ec00f0039251600794ee9283003cb24493d801e585a49dc00f2c3d24de00795449253003cada4927801e33ca472c00f11c9232600794fa918b003cadb467b801e19ea45ec00f2b2522ee0078f24914b003cae04885801e36ea3e5c00f23891d1e0078d3c8dd7003c3754743801e4dfa398c00f27d91b8600788c88253003c09446d7801e231234ac00f243517e600788bc8b03003c452457d801e496a2bdc00f1175001e00780068adb003c3a34203801e080a289c56d24d510563ac86a704d21cd435c88e90e250e8647386e486ff11fc5af4329801e241c1ed4201801e08bc38187090c66496c2e240558ec2144c370400f801e345c02a400f8402387c02a800f1c5217340bd86d6840338a402a83ef040234843e58054840301541cd83a1095a24ea02ac00f0652388c6ec804b235601548bf41fd96b614045ab41f789fe315a02acdd90652388ca2f8cc6801f324402a83e1156e003c9fb40558652388c2bd857d03fa15c402a8cd124cd01560078055006e1cc40fb8cf90f721e0c1bf91d704010dfe398805519fe4b44268873119f21ee43c185db006e504c8eb85f883ef003c0fb8055006e1cc46f589290bb208dc3db88870d2a1b4471441fd80aa1cc421a8c991bb22adc00785811c6a015401b87310bb208dc3dc878323ae37ca0f7c00d2331003e933800f0e86331a007c43500aa499c007837f1bb1003e02885e123420f8400740559c5207f40f7817f18e607dc02a83291c464bf465584150e86344c21a8b8b06fe1b4469b47cb8e6233fa3a1c3291c4615ec2be8dec8daf33dc3988d891c323a9471f8e350e86361a2bfc50709fa2dfa1e2cb770a022dca1d0c3a1078a37ac67e84ad1fda39121e2c3a1098a12bc9be8cec84031cc46a68deb0bb6504a0fbc1fd03de07dc099817e83ef342c63f820103fa15ec2bf81ef03ee33a436b8da7110a14941f083c51b2e249c6da800f8e6238a400787cb29550f161948e23082a0f12493cfed1b4a0f8439892d0910b1b2c01b87310652388c71492fd00aa32e49bc841507e6365a36bc1fd03de1b5a3a1c5d70e851ff62da86aa8b0315fc2c0888507f616a46564739806e500490e87388f97476439cc0371a45) (q (ReplayFast.packedGroup 6 0x17b43644ec7803e06a44b5490d9d9624347de4ec59d7a09c47d64eb9954e0b5234ec34703511a5e34e859f0d2d2e6e5cd8efc9d6b0bec83d4eb18bba24b43554eaf81523a9614794f49d4740b4854826f1f9909ce7db82731fb13a7609583529cb32a9c1694d699ad2422a1a7c8cf08f5067e1a7835104b2067a69fcf3707ca3c82666cad917e60d6c5e5499b933630725accccd16e114de836906707ca41ca237c46f08d214dc4cf499b99e22f4a295cb5916a22cfc5748b5d0a562d4a4ccc9991a7e266a726c66d23e253fa6f9cdf31c9a3962204c40915b13a0e7fe8f3704f6458a69fc27d1d0534f669f8d3d04f609f47eb4d139a263f0a74dc7090e0631d2748c49908fd39362228fb49c93505414e4421879610842e2485d83e221726f6c47f2541151e477854699730674b3b4c438e7a32e261dc02f154f049c6f64a3f954e28fa4abcc3b12ae133c6214589a112162472684371ddd2e2e724909a85cf3dcc7e882e720b12e165c28b8b0882111c7c0442b8c3210aa6e1cdc30b763df2745d5130cfe355609581271aaa0b3a744c6190861397e3ab86e2831306243734db58eba36d230ed4cd0cf5186630c861c8867592c2194e5b96ee33c45a24e599e2610fc87a4e578102231c6de4e51805215ea361c6a50af5199e33386c29c6f38dc3104e4da1123bb2724ce4921260f8c84e4e4987d20fbc8434e458eae2822720c7570e2931d61bb8c749c7f434479a81ad1f3538eeb2a856c9c6f4f9c08f4e358d4e1c62718cf991e6606b4867468b8e7a1cdc34588ce9c5f12cc8b54dbd8eae36f2715c8cf090138a639b84809c4b08046f5c5dd0e12253431e449f893e58aa42ec1e9039501ae42e806a840318ec100490386ce240a48ac4bd1229076627e81d8821707ac08548ed805223b2472c21311c92a161b18a8496e713245b948898e962222162c6c705891bf637e8dea9c47013c8ee416782ce4c4270fc1632a3924763ad891c9c330114a004631805218c243bc51110ed03d60b080f486971a1c1a54e0f8a6211442d58431004e16b42534e07812a022c701c029005d380631a862f190b00a42e2457d847215f24d0c38f134101fe642807e9bfb12f49524df986ce3a426fbc5692b15236e01488da926717a449949fb886a27ea666c4bf19992dc66fb8b711f1137de88a9119099e3e1a669c02919a533362628ccc9beb59845f549e393c6508a192d08b1eda13448554323864a0c8c4574ce199c208bc1904df3a27a3cd421d9104988712dc62191128d131a2499a91d4973b495c2a348e38646238a54aca9506562e725d2cdf3174a2cac4db8b40974b37d45d28beb27422b4a6fac331065a2e3a6f9cc4516ce0cc45f34ded8256080a6f5c2c7069d37a62808c34924b249463041a3804e068c7204de78cfe0d4266ac165273a1d043614aa5954a33545a5835f1779335666a836516752a965598cd51549377e88191549bbb5a2c5ee850717a5334e4608cd298773a7461d928f12ad07de2c18c2502d3141428581f680e305a427080709bb304a44a54dd19d2644141f9915c9b9b23246634dc58d7659c2461c6350eb2230c45893829b7f23042b64cfd8eb208e4031822f19f929ce539856c9b7b239c1d087030ad936ee059842c99ef1be467b4db58dee15b26d3c153029600ba6d2c5a9100d23e60bf88f9293d15f6031857c890736fc35284829b4717b4651436197720d845574d9f87da39a26cbc8ef0a81365676382711f71364613b826b1db52ac6558954e9aa751346a945af805216bc0e74d8f86c22a1a6c5c35906ce2a826a8d317270209ac9fe4d099b2235441358d089ae735cc501434b869604ac16a4a8586b20d9c5424d899dd63f2413690289b0f40d4783826d1fb5354e6868cbb04da354a6c0c027107135fe789826d207935f65f09535186931064978c41186a154c567492facf224ba6bbc4070bda53c26b9c8f71bc935b61f78e248d8724a4add85c48bef1b0c2fb4d69aabe42926b2d02b1dda09b47e54d5f8bbe0ed26aac3750405353601488f30e2535066a08d4b84f2350413790369a8b1d64336873729f9350e026888480f300dc03c41818e661d14336406d80da1b840c083de80db01b40b283de98f31cb463c4d41aad23eea69fcf391ffe09dc86a499b9d8a266c7824d3d9d8234de13c8f00922b00d448a4d3385ea33fa40ac81520a134b6824826b21a934a68d98fb29a4b032c017439f8ba6132c1cf4d21a07a3f8c13791089a37224c01780070305345e5b38cf11681344e33990009a1f187c2b64999a1c626648054d0b9df6472475e826f1d9d341e2ad88b49a07086c663928699fb09246764cfb84c609842d994de99ef1d643894cf38d0e0c12676c62f0c6a22c463a4ceb811a5a145aa4ce9979e00ac60749e393c626ce4d982f51f413386362832499bb1b149934cdb80a25632669c6230b8933460588266999f032c06288dc999b2dc47d44cc782a6234a47bc04d11ed330e39e872f0dc9235636388d483f71d040fd84f299731cd465c4cbfa1161b448854cbd8eb232ac2b645f38be61b8c35e824c9973188c3624cb78da23ef2658c8c901b132b631d86330d8932ae2f683dd0d7e230a654c8c524a1329e05d8a929947003c1ee4c91804e03ea644c67b0d5616a436442bf8b920afa63fc57d117531eea3784a098eb) (ReplayFast.packedGroup 6 0x4b345d1840f040a155c1924853974a214a2abcf43145602fc2ab486d813a21b4620412b85a20b3c0959244988309445c1c24105651dee7f58ed50ef52cce5428d8f16651d263ad85610e910a0606b8a8f146e2de45a28ef5040e1d4c1b3828119fe3bfa592c0bf142d0a6e14d949c8a2724b47248b25039201341a295db22464c949c7851324c258449e281bd0386013406a80a512fe0bc43b4c769165b31047178b76964b39246c6892d0a26084c9e2809d18ae278c8e082d127b649441b68e130ed231048c48b2d1f291da61b68ff31f5a2c940158b3b17062dfc3b48b2e964b02347a1832f13062c927f9cb2d1cb5155e2ab92cf0b1939267f98149029e084c4968029278a027415986f1200a4f6c805909f05520744472819904863922805cff306f244747a5840ca00b37ec940816312913fce04e88fe9b2336446c34ff18482309a7f6c4bd21993b5613b826b1da93fae7608fb304e23f5a7f3c24f276934d625c8d349fcb024c75ac089005d37563968dd4975f13e45d74c69841e28ba178ceb52d1a0bc417a8fd695c72b8c2aa8c689fbf54847ee95229d6b5a3475a8fcc9fbb1b4c36a91649433083c50c4fd98da23f72742c5df08192b862ad854d15c132fe619835295bb32fc8834a9b95362b741978aae9d033a047424fd582c6236636288d89fa7101c747d47504a10ebe1d78e8e9fa3081c05e91f48e8b4864950829c83ff07fc3a291bc9f970fb48944fc58796195423d4fbd833202da61ec50709fa30f27dccb670a022d8a7dbd1bd08fa19541ee4e6b9cd6133c25a8f969f6b233c8de45858b0a00ee01d80411d8116167ab803d1d650b862c282e09f633d5c7fb84bd20013ebe735914d097a3e6a7d6cb3316922c9c3b48b469cd73e848a984b722c128465088e6b21753ea647e848099c70dd416646838be21a0a49dc93b039531b66718c6c9f4b1d6c97b4fa39f063e741f98e64970314045c04585836206cc759420b84161632254c4a90b091b663a686d89923472c4428c9102ad38ee3b083a09bdb163c71d4de99bda101a429cb6914662d044298b66925f30e46f48c308aa31c2430e86aa881324bc2a884089f332d145dc835f155d3e565a2925d16ed3e360f981eb03953a56a848e9507de0fd473f4e95a20e0fc474a465b8cb615b247ec0f311f93e2ea1686969f13019c2404f87a2ca442c1f98e9890d3083c4344f859bf60b92633c48101e658b2154c72f05510d16396834489f7142427d8c668bef0f442fb4d81894249446c0946e9b07360cb16465b8afa196a7c0c8b51bb93dfe89f83f31d193dee45887149ee71a1c9f54adf95be155c2a58be48fbb2b6c5578a1f0fba2b527b0ca8f16c215545ba4e9f9d3e3dcc7bd4381a2e63d821aac35507013dee7f28fea9ec3444425a91209d3f4044ad98fe89d0f45dc88d84b922d93a0674f8e81096a3a1a717cb750a9a2d821aac3551c5e132c7b04e2f86aa38bc88c4c419ef62d942a58b66881324bc2048c409eef084c7bb4f7d8e5a3df21c0d0530702447c256917095bf51245f34551988215442ae8ade9efb1cd439e8a729ef7155c2a88b829eef074c9218dfa924b24946124f759c224f3a7b9c4cb096640127b7c823089d3d9605e81049ec700fc7604dd58e6a1cf43a08a729adb37546b68e1a9aab3554168492582d224927b0c4b5221925f64be94569ebb132c8004f598386273a7aac64b2bbd3c7e9ac8024939318bc4e44f1595b202ec5374bc78a4610325d6cf15165a0cc41958bac935b26b46154ba1978e2e8278acb2d17220cb45fb4bc7978e3c5478f4f4b8292053c0df86f11405362e7a58b5a976f362c5db8aac9ea331e498648db8eb2236c3364f4b98560cc45ec4f4789ee00aa7a2ca97065e2b12531ca6301762b3a630cbf317520cbc6304f43937202345a5832f165d2cb60468b45065e2cb2494c16512512fee0568a029763087c8e04baf975e0cac5fd49b993720cac1988bb0972f2e5c5e7832f18253cfe362930c8bab016c2ea4f2f979e302452a8c13181607645a84f2ba07a41148254f1d952a3c724aac0ad12a93c7678e808c94db29b414e4f279baa326468e4f2584de3d7278ecb29065e2cfa78dc019249d3c667bc8fd7216e051c8664f11819e031c4494f0f82e63c2e46492fa9e13048c4934f05940e3caa48ac6d10b962452651c3dd1e0a328a767c4e71d9d3c1600f81a8984702ac726464da2a212ec7cf453b89c614ea325c0290c9619346114a05940a292a781d1bd069e03dc1ee4845908a4cc277dc62108cd33ce6798a769a1f513c6878c8a9df302bc2184dbb93b21c0c2f68e0093ab49147088dba87330e8c1cc89d498e3422c64c8fcc94f33f2464c907681a723240694a75900e00644a54a6b918a12821e2ca6b078a29d427e8a7894ef0c14638830a8aff00541ee43c58a0e13e453b436d811a15fc1e24337866e0db411b4ef59dea030405f8a1e9deb2b2405d8a609ddf072406b4ed3ab7a3b4a771c46301ad199e0b28a730cce1cf4afb955c9dc3039448145f984620134054944f112617e276dc1eb24ed3b666128bc397862f744c18c2a84bb097414e43c5878a023276bc6c5064d3b4e61383d71b2617c4193407b98d601ec3e080bf2295205632c8ed284e709cc40a827904de40ca139c27320153b4e07c829c9da357ac2344ecf8ada)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c1d48a031b96146438c9395060226d494281a8923b08bc027821b1fba333c6d2483fa50a2cca2f1d12d1d2e3ffc81791628aa3412c1379000850f4d24a3085b1199d044e08989ed050d0d2e7eb90d31cee40bc861428781d2043410d834b06ee0a1a1a5c51b06951096a0889ea86970a8415580e9021a13dc10d82510472018c075817312bd03ae128802904363f7466785b5269235547d68fc701d50a1e0b1895f2381044e10d865102e603a402695390a4a0434128823900c6257c46489bf188e001c66388d5049601bc0898301037208e403185e3029a1a8c94288b10b8a109476341b98bc257aa089c30512fa0d2c9d3872d0e2503b641f8d25081103ae5448b3f16b64a4c5aa40e989ee086c157949f02263794910928701d203ac0768133050e22b428f852118da15441188253293a18849ef8cc70b6616ac2dd86fb2bd63b4469d89fb1572302c6098b51160e301c7f38c0d0d26335c2a984870371154610d82870a3e527c4568c6d0a424a1caa38cdb1a76527c943821b022603b407580e9244248446f282ab2a72331c2a88625055e4d4448e9245125a3e142954329805232fa168c9a505a10a1ea4f92870436044c07680eb01d248846f284f70ef65274130862127be16cc2d5861f050e53c402889c106a10a1e129821b022603b406e92212422379415795eb06523b444fd8d3b181e2c1c55c8c091822191c143855925b650ba7f3cc09185e30dc618958918713f865ed95351851264e0b98231000e280c4c989449fbb08e403191c124d222ea6b8cd05238249a4a288d709fb3309cb2785248ffb16a43fe4fb9805222c47204dcf958254d45554a0b9416266a58bc0b1154e0d1c58b4551855e1774911855089eb02c41a38dcf1cb1032e6ea84f4818b031406588929f5b09447058d3a97670d8c1b48aaa97030cac1988bb296632e0404649b7936e2cc27cac165030535c645d8250934b53344d242f785ee35c27bacb4b06ce2a427b9ce0b053a2054a8347738bae1dca636cde5242231b2542ca8516651a761bb897f154e1a726a5ce0b04a11a76058869c92eb25d459f46db8bfa1b6a4c7cffd1a96458a16ec98f05b92b862c18ae09edf3dbc4304ae195c250227b4cf591a2d3b7e1378ede85d70bac1894f599f7202327a7c0d7038e273a597cb2f26522dfa671cec11e760bfc75949a599c626927a5c0d7009a3d62217c42f0a813c365178cf1147535fe6bf8fe29dff48cc76d80b69dab253432d4a3994720232761c8f311ce24f2743c57d049931a66348b4a820308349718100947328ec2808a389b6b3f7c6c4c2f1011935ce14b8a4287030e047434d6583d607e44bc81829a9b3f6c83182db210133b65ac8d6505ca0dd43a14139823212dc09c47958f061e5265cc24f081932de8e5932729d12b7e1bb8ade99573f748ab4b59a7ca278a4eac4f716b125661bc8f4a823f047c4ea40f781ee2562644c0c725e917de32a85f68c370dcc6da425d81e2097214dc61b0535270611989c092a308c44a8406d80da0f6a5cec72d19551bee37d8b9c80e300540384c4782f635ca620c72d19111e9610387a495bf1d6467645af842a16ba4f8c23313e1257e026895e80ff145c03f49c98eae35321cfc443073d10560148414938b2b7c623445786ea2722066ce39013a0334140845b08c2146462040cd819a100412882c705161dea163ce390565033671c80cd00520acc22b828108ce027421a83e1058e027428c82510616090c7f381790846331a163c08d0566094414589c4819b115c14084670c2a0b1c01482b3019a027428f8d88858f0acc1a2921e819b0274109909f196e074412180cd1971067e163819e9b2b190432187b09b130b5c159825105ca0a2c8f08f751b0e3b5474f8ec31b120bd46ca4ed585ae2eb4aa783631b1132de932909f11c9115e1408519013a0acc22b8cb69b2b36547864ecf84a23b16a3a840a9b2b40ec1368fe09b231b543698f4f04ee40526b2c9e325020b921e6c3cd1f5129e68828c991ff527164e28c9914f235926c3cd911b2a361a755c35915453a766c181b303623aaa748c97d0c2e52ba53cca1304ee2f224e2c9c51d8a29e2724c8eb03a138fe122829c953b02ec5484a8586d22a141ae8a9c9c5f489c0fc93e89c2309044b74de9991a09426c7c2d11d3a0b3a170c2e11c7d360e7b49081035e3baa436c12310d936067e0909490db4a047b982cc85030a0404e8185223a1032140c2810a320274185911d029638e44368c4198823602436c92d188209444368fd29b033f4c65bcde904a1284e50990be938b271465b82711fb23f8265bccb71f752e9630b94cb26d121b6145830514ee4a7c7088d8290a7363406b938f05a9155e74888148a271c343838ecf128d0a0671c935b1b020274046886d0a2624b45d29281050248cc92a8b3313fd0a06496886d174a4a046c0808d2a1a027428980d71a0a0f8431284f7223a146442982810d92495c12882b305160a4c1bc9285128e1da437b946f081e155c7618d888aaf3d0c515820f0aad360671c886d125a0b949408ba5813a3102478d3ab16d921b604e81851c7221b404e945124d2260428989e30a32147c27b83e110a60234a86892d1a0a1b243128029056609441458293248a251c3b486f71012360447885df05021894128828b052649144a3876912ae) (ReplayFast.packedGroup 6 0xacc4a7c28b04a1072e0fc84d503360dd41098085039e072c7a78047130117de7c784bd225d135610984d5033615bc0e744d58a46066c1ba80290292053c50186f111fa13542b381c90bee13540e4852303360dd4501802902a2084c9f58e6f10da593c4b588cb015e50440dc870f08d117de0b982131e9a17dc4aa93df0b563b4226ac14f03360dd450181490de2021401488fd02a205cc1099243129e1354033964f10da4a042dd85f688af1d7c1ba845719ee1c1434f86a50dba36fa750c2b5253539ae3a096b9287137b683d90d30da2435a6f2c8ef094d335eb348dbc998b185466b4c3b8466331405a8c3a9b33366436246998ce21a626ecc30b1b9b02147774db38bba28342384da583f23d2c4e78047261d364e4c2918d1d29319e6338e4289db3df42764a0d8c2628326b8c1eb03f2060a52cca5f14b2140452d4d6f8b3605a26aac027002e09644b740d3810a05e40b980d29a871784a30496189a22582695c2f3028d000600087909a4b0fc467f4c818bb200dc6404d0385fe34ba66bc5df08a618f2667c5df286131b60bc8c6c998f1af472f4cbf810a052478d4c6d810a3c3a623c0850565309692691d6984302cc4e94bfb8ada11c49a981d4934f1cb44d34baf8df21c5a2bfc3b1076616a42bf4ba384860aca5afc2b305220942098ca6b02612b8e11f820295c350443884a3f9da635ba4fed1bb056527b62ec82f528ba08da4dad4651a95264e024818292fb596c36a86d3202925269288354857f0afca044925841e462a48ec17111c923e6af483b091ef41e483e90811b6641da46ec19125811b0e72c82d3004e03ea117c23900c608bc361419f848609140cf85c48a6714cc6ec46db8db620aa46cd3191906094c11c8284919b024437848738c5e18d446c41458ce6045c0a246e38dc619b435b86b90c611d1e6148cf117b511be30a968881b711bc23480db0ad91b867548eb704de3a9a364d52910e513ee8c98104852f05a427b859a82d32494612816909f501ae14b806a84cb08c444982648c3f053c0a48231005e23ac5fd45f782e6053c0a482130462099400f80ad11ca264a132c26704ca1bc44a445e394be02ec56245b7a93a46f2275c56f03a513a6a3a8f89049903ee02f80fa89cb17dc461436b86de0dac5c644738eb615ac31d8f7a87530ea4554446da48211b21ecc26504c2187c8f943a98bfa28fa1a5c7251d410d265ec836715810d1e5e983671579027e10a809e867339ac7d742eb87da3c8215fcae115c508fe2728ba2812f17a411f4085812e34ac042421b9196060a0f6d355168106567a18bad06da141c5d74085812e0212089c5a91fb903164968d0513f90216004821b2a7203140a781490b6e2334042816111ee1d1a062c009043623e2041c195170a13441754009812e00240f680970012086c0c3949f0226020c9a494610b620312041c0090226086c0c3949f1db606146a182a101061b840b1920924660abc74a8029018a094445d8d052bc627b461282728227086c00481870542058c76740ed8bda0f72075d4bf1fc503a62d495ea80df0f641eb80152afd002604b800880db58dc8e3400981d20434075944f0012280c036821b021a513c6a182d7000e0134054823105422354a2593e11b562c5c19c81a70c1216ec93080fd04a22694037406d801203a4075944f021a280c150944b034e39846d58609068e0ce410d93e11a860b5c37080fd00da01be2f1834b04f23ff47f78ff7057e3f0a036c06f04a100261d482ab0012148c29080e9021a13dc150897c801303a4075823100da333c71b821b0012513c08684e9061611cc054823111ba0c0c10d817f02be0c2c33f91c105aa0d2499782d7009e0584752944f05424f846d585b30d9215b4089870b01da561c53c44e981d203ac10d9269238204341508dab13f216ec6aa43a982ca4a1a036c4e901d203ac0548ea50462043410d91c102fe333c1d4806c89d30fec48e400981d203aca27810d04360f8427481730dc213aca8580090b5657ac69d44eb843603a4075944f021a13a400380a9009a26d2274c3e101d203ac0548ea50462043410d891d02fe333c69d806d82ca05840af944f0152382c6c984e909d601b41bf85570b6a4904928940f23c637b43ab852480db513c0548dab16be16cc036491d81d203aca3085ab054236aa143cb9f18720cbc5f041139f4a1d6c185814d0e0a15b2075c113050e03aa24fcbd317320cbc610428781d204349a88d2b188d044e075821b055e0a8408993511ae1044e15080eb0226086c0bf816128a24704128830b1f4a1d6c38289cc822703ac290851f0a2a03a410d828723820aac7d68f1d1d4503ae074811324f6043410d82a104a208bc11c806301d6101c7e9891d00de058c6e68d4281d7094411c8063045e0a8415580e90226043427b821b01d625f40268173188e001c4648463005e2694125849f13f71a9c31d8fb8893f149411c8063045e18cc31d8f7d0b8a127c9d3497d81d6086c32886a7061503ae128823900c6086c6a191c102fe0594075483f8b4e20fa0d4c45b29b246f2089c0e9022606a44be8407021a086c48e804d02e6232400389b584a22696117806f005d25f61bc83771fa5247610d91c107530a847e941a984a203a4150891d02e608e4031821b021a257c11788c91a06092c0a58c4708be)) (q (ReplayFast.packedGroup 6 0x370e0a890088697392c2fe834a95d70a7c5754d53840e0824526c085149934c635186a90b89346e03189551a35270e0318213138523363c088cc884310847da48ed842623b21a9c0630e5a1cd439e83531e1133fe2568cfe993b3ddc40f429ba7ce188414d4c3388aa5762265c4cb1f4102c630b8029191a17d445080b10b8a30cc6f34bb3810a3c124becbb3167e0d9c544491d810e05fa39dc0bd0ab63dbc2c346df897a32722aac5550dbd1cce4be900d1f9d07d60438091131106069c6840680c70604031891d288e07d2388c6d11f41018e48e818100c608e439d873304a2012ca21958d0e2134763db88870d3134660d781409a1b02742054cd988a2370a664c087012200ba0fac0851a3106060c0862503ea332265dc085145507d605c8d531a3906060c080b903ea354c69841f584fa09ec68641819a3a07d40c08cbb04f23362664ccc9030207d26a9c2771aa6372275bc67d286d271e2ee89c7118211c2754c29d102a5562753c4e119bd36de3688db69d3b23f423e4b7387ea01f24f7c75109511dce5b88b7313aa13348ba453d832e14f4b259182805b1dcc01649bf93de26fc7a74b7da4821884aff8b7c9a5b34b47ff4e359f3e3c947ab426984d23d5c01a8e68915f030c0de88af137d27ee4fd8e3486ef0ddc36385809d3750c42d4860e9cdf1714458894d0e2d370e7078807002e00646e14795808226bca2087950f7121fe1f1887e80130594464800885fb225c17e423f838e08fc4f34e57810a035a038c01f00e10e2639e838892bf06044af4c6d830231b26b9c5cd21610cfe19f8fd491bb154c46e4c4183023d2a1e6c1512009008e01183cc8bf302142fc469583021a52529c75b14a52e760338d729433021489146538c2e4a9a12ec65304b9257602680d11277070c0c0895c842308440428a1883a324ec0e843998b920e623a0c8cf1e050de61bc8e568c9b1d045ce453b8a7632a2223c4470c9901c6011807087131d04620400980120e221e6c015079939b60c08f0a9b771d646dd49298bba3a6a0fdc64f24ea14641e48afb23ca07ec494863118f139967698d9c94a71bdc52941038172040a724c02904263922723c051232d367e7fe8d9f1fdd360e4ff85e31dd5327ead5954c960f3a746c18ef7035a3dc255ad44d13b219fc3e6c28f174914463ad85111569195604282808b731d5c7618e4485570aac156875d182229541128217181e0a7c78285b9193e2c1a2dcc5b9278a2ae22dcc225181e156460442719d923eec138955089e313c427785f107b516de72e8e6d04da39a22a8c55122cd09a601b80411cc907fe0ff874d0e9e2f620ffcc2b0eaa2f72098c1311ffa17347f141318b9e176c88340ef8caa11ec1ea83d101de16a40ff85f1237a07ac2d985f503f216e476b80f303e602443e685b7005e060c1348e450eae4b3409884708b6f16dc3e6c17b2ce116de2dc85b30b52060c722870508e103be23f85b70f9a19548de80f303f207ac23d83d107aa03bc7e285b91cde3a9c7238ea89d6b50a4b5e4ea98b520edc2344ea78caa11fc07791bd03d63a9c92982b29d4f195423f847b1f8a0f448de80f30f9a16dc31c8e6e9c8f4f444658e469cdf473c292840582d21012735ca3101762a22723c5250305386e6d3830a8f9b1954077847b237a03cc0f581ff08fe16dc7358e470be216cc2d48e1b0f9939ae32a91bd03d64efa723d30527a1386e3b2866d128e1662098c6f9026116de32a85b30c4216da311d23f2cd2188a6dfc047021e576a691c5272b9118361fa860d249a348a6c0c0472bb135b616d907485d739741758f369a1309dca4144e5805213925fec57d09d12d9e8e389f1184d2d6670588152afa3dca0b5c16b0641104e2098d812165104e20990ad09724242209cfc1096a42321bad389067a15ea1b9c72d0e6a1cf45fd418183020214a1c4181817206041b9927b08250dce031823904a20abc1b98e6b06ea0ddc5b3817b16b2391a5b3c3730609261e0e48ee286e70dcc48ec06304721ca21b9c06304720dcc9eb8e1a86e7018c11c825109ee06e448e83770372261c21a944f06e650d408780d702a23c746844987a89e3c9c1bb8373286a2a54684491d89ee35b2377ce13260a2ff20c9c6ef0576064a36bc5c509ab092479f44578a4e088a12fc2130306097c0c2434d842600a450a93f31fca48e20f6c2130052073c0e99239014e065c0238eb4839707b45b341a38346084c0e58183030a48fc9f5825fa012021401480471e22448a12cca6f26aa293a0d1c14f0292072c0cd83750426021401482d1003e097c48e81a30d7a0a9c37441a386ea066c10981cb0292053c168825902a2068a12fc25904260dd40cd81cb0292053c1688151230a068e373923f2476068a12cc21306ea066c0e58149029e0b4412c80a904be4fba168c0290dae237a12cc1510292072c0cd91bb08ae0b441a68c470392053c0a8814903360dd410980290de2096449d88de869b066c436834c88af053c0a481cb03360dd410980850052593c4bf896b0de223f4521923f27d50b463af923f06a2461c4c341cb83360dd401481cb029205440a78a030de223f426a93db0eae4e3c22b861f00ce593c16844d589aa02140e5819b06ea280c0b98f4b20a90a6e23d829b08f9072e042819b06ea084c01481cb13a646ec0e7938f08ae) (q (ReplayFast.packedGroup 6 0x2a0402889ce95df24048e94a81a336201c2ef8718945302745bd49cfa4d207324c9c213030d22d629186e68efb27a41ea4749a7ce0aca274cd3b0906404c1d944839a760eb4a964475810a24aa045c51f0a2a1484042808a81270834aba408984260214b0580890126273c476434d942a06641a644158052053c0b889c28437084c01481f900be03cc10d43d58052024404cc0871385022e6188c0917c230e461b8a610a061b6a040c081010a0acc8dd80988103022c57c8081161602641568b0307aa2c7c23a84f700560cac20a8aee88eb02646e286e716361a9c27f8aef065651b21eac0990a42166a0fdc1650426270c4c9920881171b5c04c40818132148c36b80810e7a1aec35c872909d24a84126808b08150206040808f0131020604c85230376020433486350c5e36f2040c081090502660b583d502d607ec58f895b013107ee591874f02d6021451481fb15021d6423a8b150c7247c448180e5163111d60fd8a810e92341a0fdc099013a2c8c3a78749010a28a4109877d15de2bf427b8501163647b445a83630fea20b40fd8b150a9a4d8c58e80dd033a2d620fdc09902d6021451481fb08162c641dd80e508ea1f1e31f87c695fb1d24015477d81321d240a88f472c411d263a48b1502d60264591895b163e1df45818331065e2bbc57c809d1c3e2a0446bc55b11f51df6156816a8e9305ac04c895b163e05ac1ea8b230e9a05ac04c808514520cc41978aef15f2027470f8a81120602ec43a80dd01ca2c743be8b1882d738e4623409982d62c645858b2301322c7c46b82ad16060214514874d0a160394015933d06620cbc0398aef15f2387c3a448d796462c2c58f850b11ad02660b58b2301322c0c0428a29163203943a793050e93240c54040998132145458d816b16322c2c5919589055a2c8204cc16b16462c645858085244a166c5818099164256241978b1b1cca2be20b5cb0b164605ac27b850b0ee22c7a0b5cb0b164605ac58f874911af38e459085fd010a28a43a6940310d61fdc432888d10c6228c581802b2b36198433183310d1a189457c8aef134e538cad88afc8e9305ac58f82ad160654d45918b0300560cc4197898306ce2bbc57c8afd06e22a021eac2ad160505ae0b58b21055a2c0c32783d5010a4c143e380d71dea3c021eac367260a2a020b5c16b044a2c0a0b5c08514522c2c59181bb06f61b6c198832f043e2bbc57c81631d563bdca8e91c102a6052c47e897f1e06091c0b588d707aa0b04180874919453c0e0a981bb029623f46d380b31f6d3bde591808514522c2c36d833115de0cbc57c8163043e06ec04880871dee05444e188fd26ea1e0277bc085145201cc3a5930715013aae4b88515291a471c0a89531255227fa4cfc3671d5510ae2b686f7085511ae4cf870308d53bbe14982b29daf1b8413a827b1ea538fe2ec81448caf195c1594c73802a3eda487ce6b1c7d0ba66398f6705d2243a71fca31167e2d74b228b528caf195c71f409996062c8458c809914513b56127930c9c5f38bc1594e0da95600dc7064ed181de5194b4c4ecf9c7a51942d980ef0a723b1e23c89d280c710046af400980c60022288c0630a2122be03188ae937f018c4df49c780c6271a11fc063047d3ae60318eb886e7018c1b942d180c60b4266bc06319ad0dd6031837489cb018c27249a980c626a2069c06301a530860318c2092ab018c4aa4da580c636925fdc06317f514ce031853289db018c2764db380c636ca361c0630d8529d60318a7481db018c0764e8980c63b5230fc0630c3d031603180c4962f018c58b44f580c613d2737c0631e9d144e031851283a3018c0e8465b80c6196a648c063192114ee031853a94d7018c5354dbb80c636ea651c0631945279e03189e6939f018c4e7466780c6199a654c063195139660318e589ca3018c7444aa780c62a9a30cc0630c3138960318e508857018c215461d80c618726f5c0631bd5230e03188c294e7018c5394dbd80c636f26d1c0631b4535de0318d769963018c6584a0380c6280a4e9c06313a532f60318cbc96d7018c5b54c7f80c631fa4ecc06313b1278603189e092d7018c4b5420180c60802007c063001d17b603185ec8c6f018c31b447180c611c24a6c0631299252e031894a928f018c4a3494580c625124a0c06312812efe0319382926f018c49b492780c6249a464c0631191231603188c48cf7018c33d48bd80c622f245dc06311752216031888496b3018c8d847cb80c61f2a3a1c0630e8504a603181288b03018c2c0457b80c615ea003c063000d15b6031856c8407018c1014ae380c62efa43ac19110e92a5e0318ae288cb0fec23249cd865e2a5a40fc301103d132e26684ca88db1a4c7d04395991611b2095ca27017629f2047c08f1cbd036e0959284811f018c3528757010a00a4b3885230a36036c14c856d0af61be437a839523760acc5ac8cd1011e274c128429980521a9434f88c7045f02144fe40db80c659c434f86a50eae1b5c04280291c4a08bc39b88e1118e036c14c89cd1256551a117c22f2376091462340db80c61a7c71285230d4a1d5c36b808500521cdc2f788e1118e39bc4e6856f002a007c72791a101b538960318e248daf46ec76380630d7a397c352929b0cfe00a42c086d69d93084c9ba4ec7ac9e379e0428b829b93018c10988c911d9) (ReplayFast.packedGroup 6 0x14363ab9671247e4e2435e81c118fd132e01486a50d4e1d5c36e8bfb0af61c1412585ae814b0944265810f0d3e1a9428680a50ade0cf44f4829d023627f2052c02911e6043c9e291cf014a046c32b450d821e00a42d986f506ea15bc8e78d8104ba334c4fe44cb80521a94a258c8b051602a42d9837504a215bc8e744bb842623441ea8bfb030d12ce93292630ef9125e5d78d0e800300043d544958d461aa446744378096466a20bc0af12fd0f063ab8ae086ff053c4e1436fa382058c0238e6e86032864496885283d327545b8877309963e9a0f1c00102ba0dbc431885f10861de487e891a83b7240c0ef8df8823701a43af80290d3e1a94460866c80d300a4034869f0c5e028e38189c680d319a403482a30ebe0abc2f986e3125501a6a0886370d6e1ae431886e704a201861e391ce800301846f880a300d2387468f8e271b4207a46eb80010236385c259896905da370208dc0691c3a07a46eb81db1d6e3a9c67a8115099a51ca000ce27014601a470e81e91bae0fcc68f85cf1b420dfc0ed811b1c2e138475b8ea7094a33d408a82dd000232648cc80fd086a06ac6ba411b83c633d418082db19f232bc08d43bf85e6046425b944083d30dfc0ed804f01df0fec9b240a39b42323c0348e1d1c4e028c03081db1be2347c1ff817b19ea1e443d9882f14d2385c30784e11d4e38f40968ec701dd028e0ed80a3191e50cc6eb40d5878e03520f1c4bb25120e2a051ce1d00d3389c03480a3098e010c2bb857307de212c49d40a39bae01a41bf81db0aee15cca2f85e1009e388426183c107c2143c424880724f645ec8dc84351c5a105c702406999ea01a40f180a303ce07a410f8dd706fe02ac0ed81b9256a1e6462541e986fe07ac0f4808512b9028e034802906fe013427b80a31126078c6eb84f703b636c40c340a386fe076c05280ab014e25fc5ac9187272a0efca2f80a31bb628a46bd43bf8aea15dc2b985410b2a31920f1c0611be101a60f18cf506fe076c0428029024a50ac0268069077e079c0f481c3086e00bc620837f01561e6221bce4f06fd01a61bf8029024a013403080a5005e01a46f843bf86fe02141df81f1014e25721dfc1db0cfa2d6492b41e39c4e347c1f785770ae6385c2568e191002213428686d51b41018671383bf00c2179c0f1876d10f237bc6d0406180c238721dfc3bf1bad0f1e05280a713a501861df806106fe076c6eb8e17078e16ac2ee8e2d1c4e347c1f281e310161db440d87fb0ed2382470284430fa638821e3c3bf1bae158c2ce8c8f0af21db43fd880b10360dfc0238497092a018470b83bf1bae0eec2bb85730a620f1c60c8c1d09c64a0a1e3c1db0cfa0dfc1e38e2d0e1e38840148437099a381467a80ab107204944678fa8878f076c33e837f0ed20f1a2cec3bf1bae273c408878507ce329224bc5790eda1fec1df8dd70ac6125a2bcc3bf1502375a24bc435077e14c46eb449580c2385c1df8dd707c2125471381e310161db440d87fb092e10d4298449787c2076c29885791c421c3c7168769092e38122bcc09b06fe10dc6c08e048a63382468f449783b619f41bf8d790fa6138c3858618892b0efc9d143c79c0a110c0558e210a621c846bc43bf877e0f060ed85e128c20dfa1dfc37f009e076c2f083e11c4e51ac93d919b22f6202c71684350e4e3812030c3c11c3a0dfc1df804f03b650cc9b28495191e0f8440c91a700c10efe1df8dd687830f0425584b119ea0f1c08d830087830efc6eb83c11066206c24ac1db06fe517c71085e10af249ec8bd84951c590f1e419881b1062469c1df837f03b615e41e3914928be17847168e2122f612568bc8e04878f19d4a358de287830efc0ed85790aea15dcae98497092a00342d183c7101a21341e083e119ea06e433a43c18aee15cc28743bf8af215d42bb859f095a0f8c1df8497092a00144d843bf8af215dc4188835234e20041df83c10b3a20f22cfc59f096612ec57e8af902352bf667a830186fe076c6c28e210602398a2cfc59f0ff61db4540459f8aea15dc57c95d3092e1254002859f074a0f941f38e1d193605ec67a4af99062469c540c1e31c4d26c6006859f13620f02534c4bb2ba5299e2ee87090c6617b42e249e193c2053c47e4a29a346046a4ebc3010cfe327233ac3e91bc512760258184823719d408d849c92770fbc2e683a48e4f206c20b472189c61c2c72840618af215dcae5405f80c2017c49d40a3815602a405141db83b638b468f82791b81028e6ac80a31ba5158e1f28e2683b7076c1bfcccb1b8209dc68f41e387ca51aa0edcd1f03b6358c1358dc083b74f841518e330c4a02e4042856303b602a44eb86171bae4a9c1bf8dbf2bba323c67a84d11a3e389c17f896883b71c9c2bc81db03c61c842b98a6923ea313a2b1d3e1010a02e431287270af215d40ed81e30e4228a4380845b08fe158c53391f5189928a615193e08e034c1472b4563ab561c0404292ed0ac63b8a4e7c5790aee016c1f383c08ed310e420b4731815e308223cc7311cb109961ee847916b1098e131831516f623fa131c9cf145205440a4814f25724ad489b81bf0b5616b44d392612c2209946fd93c50ed21bc413195468ed3269c0a893050426280c4bf8c87079b0b943b44265829e05249ed938f079a02b41324a29ac4258d447f495392a612824e7ca290426)))) (q (q (ReplayFast.packedGroup 6 0xa1410e8aad0446256c0048397012207d405b8acb0d5e021450e820d1572140c6b0868d15920ecc0ec8b8b151605ec1854285816e002410e8aad0446256c55c81f50e9e021450e820d070a1fc4421821f050a2a648e08251062a382c96c4285816e0024565895b1572140c994891b07761214241422383ea087455680b70e9e021450e820d070a1fc4451800915962b4442c8ab90fca027454c822309fa2b22111c009159607d405b874f010a287410683850fe2228c56888591572147c421893f265107d60fa821d155907d605b8909065e0cc454c8a8b02c6088c5678575043e0a14a7182c10e6a49f4123931906a225540fa8da717610a160428a1d15720a9456882a314fe038c1118acf041a02dc3a7837b15422edc1c187ed24261f84188823904aa0a12188c765043e058c0048909261a0c843c087350e7a0ad48f38acd1952094404880870a8e23bc20b802e854b088c567821f010a2874a48816300122b2c05b9589158e0a9453f92270482205407c873506421a7416092410ac251ba152c5fd041a0dec07187c90d9208e46418bb68447021450e837b00122b2c05b850104462b44a9a95a1176e217c641931924260904129922d14fd088e05b8009159614040428a1d041a1d3c1518a7f01c60dec2c6953510be2edc90988d8801308745568311016e088c55c8009159e087498d8aac801308745568009016d088e111821d816e1b2c15240b795a61b5c2b98ad3016e2ab43b1821d053e142427b83eb0abe2ae21f5c09d0e5248cc91f8c7e816f2a642b980b715a2021450e820f15a6158c565815d0d6a13e455c83eb2596571456383bb27ce45a453f44f995a615cc2b18acb06f6594404e85230dce48cc91f918715920d445db8606816f0ab405b8ac715a62424af080a391d218bc31a85b5014639121f5c57315a613fc2b18aca816f2ab4569875f0ae602dc1f58907159613e41578a1d0ae62ab43aa820f0b1a54d442f886524261e349d989a312690fae2b98755055e28741078ab9054629fc2df8311159502de1578a1d0ae62ab43aa91ed0056215c3fa8073105a15ec55c83eb054602da2bdcad309ee39cc54c8aad0ae647b43f887d70ebe241c5658d27062d13e627c8ac88af3239c4a3457395a61ffc56742a58ae60a94567457395a615cc10e809d29a22b2c2808509855a2b440428a1d22d21422152cad3054a15ca2bbc5012b4115d619787e5153115ce55c8225159e021450e874d0a16500c432888d055a2b442fe941b0a130a7c53f431186f6088c55c856315a600241978331159e2a64545850b0d8e538c5db95348447088c2b18ad2844714645568085143a05940048acf04460cbc1988a991516309c36392272aa6538c11c8a7f158e2edc07187a884471d3c0428a1d041a0e143fa886700122b3caa59402801314542cd8008816f4cc453f40098a2a087c0048165121225c4456804906220cbc1988a991516471c613919f049223546ce809d044646344d480f3034a255405b4311915a01cc5688085143a0c44563887715721b6c2848ac88ac7146c6e2455f8a0a2b22188c20d01ca215c8ef85bd0e3e1e1c569882727160c422a6c92f187a30fc27c8c448a831b3c02082ff135e4de43db85a3110e3782298c4b528b5143e95a80510ade207a27dc4fb291114360bb8d1a8887110c7fd44cb8426194225dc82f132d12ae0208d02885b4d3c292437584862392033c17302f223240148c6d12ba019c46540d5808e0352191c0a927a10a56159896f01220942130c25105463a1a10bd1511ffe42a47cf8d2b2211073e1468260833719fc10b86a903360b4c0cb92a9042628540e7856f1b19066e0cd938f042e1aa42d58213254e25fc745423387aa547210bc67f0466085c4609608842f0a543858216863f34e48cc9560863b0ff44a74299a326568214ac8d1014a4f6210bc24d23fa085c382856d278a0acc14a867f014a1aac382856f049a3634495829910a622fc023894e853315bc1198d99063a0c7c12e89e7051a03e42168c42852b093469e42178cfe1cbc10a81c5042e0aca126c7030e1208842b686370bba52f4014870f04262344125824d052a3c444af84b2849b1c2411082130e1e25349f7877a849702149f1422184421c3c46842218cf2177435580a58d4a02943818029044218bc4738636844302143ab86a7014a1c0c14c80290d4a2fec6e2869f0ada1ae4af293252ade22944a88d8f271e24649e2870f260a06ac110927b09661a54125824d06460dd47ed8e751a9a33fc86d4375a31212b4826826b20050c8e85e8fe904d64102126cb2d138a2eec47b832b049a12fc25590b8849b2e7c5d4854d174d092e1258b2d1776436485d90cb0abe4182125d0df200e09ac82742218052427c82a84ba842b00a446041d1abda1d220e2c2830376231a064c28f29b902960d180a50192046e42e8f8d07aa23fa064c0a500521a7c3528757019202140a7811b0e0a15b446388c113f9046e01483751c92021c12582508193029401486a50d4e1cd439e86dd11ce1ae49c486bd038a06fc0a4814f05a2007cb3581d104a209344a79546814b02940e493890236023a052c0a5049e029406493c500521a94353875702360acc777824511622fec0c240c98d3e1a9c10a810d1cb20a8428682a10186032410a86dd09960c8c19e81c10441) (ReplayFast.packedGroup 6 0x4c3493e82510e7a5a040488087137e0a5416189e311da0234163802f05922ccc4e8869b07890b1e0138d5505a50b0e6fd8d5513810a565c1930d0e7a49f40b180291c360c2c161817712aa0a520cfc22101360214014870f198e0a0404fc66915bd026e0428639013600a4656921f058d026e22e8639010a1c3c04d809d033e52cc04f419f810a18e404d809d08ba00a438789471232027e066840c8137026c71c84630ad618e431d8633010a00a438687070e1e39142928a7305660a3c3bd409b9c72118c31c863b0c66021438687070e1e00a4159809b03ce07c40f992330122021c68d877a813700a41d08db50616054c0a58305013635943e5409b8052140c128819f1281007600e845d0136581c387870d003a18cc014863b14120bec2a3809b810a1c3c386801d0c6600a431d8a090ade118c2b582fb09ce1c1c2a486251c72026c27b85250e8e29cc31f907b069233c4b5b8a4a813700a450490a31b063e041a4401d89ce007404d80851e0a154204dc70f064a1b9c17d8654803b1c3c19286e721460bec014801d0502026c206927b226e027a00ed30502d2084c125920902ca021c00e432585f6139c387854909ee0d1c98293c5095e511c4cd8325049512be04282fb0e1e148c1404347868e02142a8434785f6139c386870f068e45f4257870f0e1a0d1c8be8085278a4c1427b82fb09ce1c3c2a482810566511c4cd832592b20c921a3c2fb09ce1c3c1a386cb0a9a148c125944712b214222a6c34709ce02142918f04868f0bec273870f068e12be04283c585023c121a3c70f0a8e157a17dc0290e0e0abc31c8635014618bc31b8dd505f60d1c98283c5095e428a1e2c54d017e0f12257c347278a4c1417d862f0c6a00a438386371baa1b14334870f014618e4157870d0a9213dc2ba8ced1ed202fc786434785f60d1c317863500521c1c31b8dd50d8a1c3c05186390e1a12bc2bd830b060a44dc341840702f6100a2bdc669055e15ec851805519da28e405f8f588af719a4157857b226e472c963817b02e605e42b884071aee57ccb028539040515ee7b689e30ae606b4842907d097a3bd22b9cb25001112be317863500521c1c31b8dd50cd21c3c38688c524ae41ec18584a5055a0a8c5d2883e85f70abc2a884af0c5e18d401487070c6e3754334870f0c72139c386856914d615cc77e8eeb1de63af417d92d104c63bb22bac70f2a6d15ce317863500521c1c31b8dd50e1a19a42b48a6b278a4c1427b870f0c720abc2a480a7130e278c7b5830b1cb512be1a3862f0c6a00a438386371baa1b14334870f014618e4157870d214601542b993c50ad257a4535868327b612bc4c389e31bb20db2257d0a31dfa3bac6e18ef3095e46222b9c34700aa18bc31a80290e0e18dc6ea86c50e1e028c31c82af1dc63bac5cd95e90ae21a0c71c95ff15510d1e317863500521c1c31b8dd501460d1c6b790a28aa33b8c77843478c5e18d401487070c6e3754334870f014618e415784e70e1a511c2a8855f1dc63c141a3455fa60a14921a3cefd1dd63bb477984b90a4a4c1411283468aa323145358d790dfe14922a3c085019914d61088235156514267b690ab2116508c95544e787c2139ca23870d0e0e5254a4585090bda1454a3244e787c2139ca2385098ba2428a273c50907c21c343839447292a522c2f69465231a139c4a3865902d5142628480290e0e18d4317853507c218dc6ea85248a6b18e41f090a3214e0fd41f78e711abe422a284c3e10e1e397ca2394952cea522a217c5a70612023211fc085082d072662d81911bf105166a49258825b3b5c3708f5b04da3d7a088ccc52a0211ea086ce931f96457206cc12d2949029e72b804f2c6a466ca9b80a681873e6c852914d1d26457448a9160814f030c0539349009e515493d85ab0b62395c06c810d02220b940de886d06a622bc033930c82231c6c28f8b2c821b4a9c2fc40d99cae029c93d80c3009e28644f1871b260a2cb2061c0a72692030c28f85708187013c061804f23362e248df91a9010a448c0e489e304d207040e381ab0b8e08fc922830b1cb234b471a8551028a3ec413c8fec818707e44df40a7814e15a472b40a7814e0ecca2a85ad0186105c99240c3833a043408880c3152e366c714842e814f013caa180d701b253846e5810d0222029c2a28d970d0a2a5a0a2cdaf028a41ba1d9c3fb261214241d9915107f60eb2284c3fb09c215fa1d9c3fb26920eb41d885a9076600541ee84e11e6209ec7fb43b5876a16a4a324503852609421b0c99f06c113e638187090cf6299a0fac58903e913a617a8d6c80ab0274742840b081a166c02a93512a010156af19225056601543ad870f0b250156af18cc508fe00a402a828108ba56fa02ac7611c7601544d585ed0c2e1d1226ac09d246511a63878280882f013c61943eb806e3a5a1c2cf1b0f7e25ba188c05903b90a962748d3b09060ecc1d88e0f0a6a00642d6949a850b11a4900800884ab1c242b642238a322792110c0290b5216cc26a421da95e338201fc03f0072011472a41f5960e00220ecd38904420d1205bc18f04aa244a004c21d155a07d405b80091596076456785010055076605b821d155a1d3c0fa80091596021450e820d070a1fc43fa88430f1e088c4ad8ab90a060a1403981d915324cac9948ac707764f9c3fc8a7e83b3)) (q (ReplayFast.packedGroup 6 0x6665a58bbd06ba06620dec071010a0676185819b060506665de8b4b02ba164c3ec87d5108e1f8c26e93ad090a1bba0cac0712c41061e8e082a31fa502b603884b3010a4c140c381a301061b5c05684632b5624b442980a5060e169c5a540ad80e212cc0e080850566068c0388595129e02b44e9825e830f068c04180690546512c2ca418180e259420b9c0a515dd036603881d281074c14038885d1f1a020c1198b4a810701c498281d30ade2f9c0428a51017e01c450a819d03a6084c9828085010615bc131408397e60b5c0cc819d27e63e340e9856f17ce05cc06c853d0d1259b41da89370b7616b435f80830c6e18f20b9c1d30ade0b5c5d0870f033602940b99353086105ce7568b8505c63ba418984391dc90546038926313d20f54b05414f908e1e3c26e81e103ae041a081c0dd02063e320a4c575064d01c69e28071029e052405286e6829f021403880a51cbe139c4d3414982f605cc1a18250815f3774a5440718292053c0a8930504260214014807100e605ec04e808702e2232c20a88e512aa02bc06e88fd271e4c940c08187032a05a48518a2b175a3d0c1968219041e04243c688652912161c2a58bfe832b48f427992610b6a46320c3c1710e5a1cd439e8b6b129613bc0b483892146269c78e8cdb1309060612780851daa49f436086c280e300a4038816304a2091c1bf8085005205240a788fd0de2084c0389185030e5344110815125422e74159938f0eb2027c0ca83c3030106560a48151134e4c9ca608926830f05240a78151260a00a47ec8525048e23ac30f89e1271e23d2038c187032a0944982852502e6019c1a19475037a07cc0df819d03b24e9ca1580710e3106f6a3a8173042600a4501896b1176232c2d485b30b6a02bc065932524c106560c38151260a084c904816921463c746a58e7a830f061c27b930502a2084ca68819504a2090c27b80850566253c7518edb042648cc0a4814f05a209340de81f11f79061e10994d1029205449828085030e05cc1288343056651d414086350c724ae4203428185661d642d18df7059a0a04b1e83cc868700a41ba42818ffa0acc45d8759037e4f0a0c3c251030e090e1518ec4830f084c0c38edb02a2053c04280290566253c1218f1104e63ac40de4243805239e41a181f1998a1032038c2130052053c0f883d50332237c475819d19b605240a8868901b2128c342868100e2138412182810c6e189423382e508fa34ec295428188660aa424041bd810a06f40a882130052257c5018f110dce0a02336c0b90c4a0bc451b8b7911e22dda30cc4f7030916961cf85a5112917ce36890008a9b1d5c2a643c38b5a17ca1afc09d178d0b7e1af83c2812f0b7c04b42018e120802255c4b50955019e04280668437086c76d453382a259420b0c161123913d62e58db687fb021430c43b58e5614ca0e7c3fd076902b605681ce833709340cd432183e613d2011c1f30641008601080228c3b18742e245118a3a144232bc73d196d19363738db48c631cd4326461983d63692299c7370a6518461f08d9288e700a423940d3809a034a27ac1e7162d0c860f384f485830b041904607a912464c49245f999261e422f9c5bb0cfe33722e8c6150052028c2e888390862193c27282510a4a05f42b0936a8ba31cc412845c18cf657922a8cb3f146239f45ad44e9922213a42a88eca8b7f02ec51940c1818215ca2dec0bf0182288a2aac64501ca155438e8fd08b634aec9d945af8dee4d322d1d3db055e066c67b411392b6087c18a81130761167e2be82508447088c2ef82a3100e515400b93df0ef5088e2ef83b10bbe4ae4b10911d010a088ca2396510b39088e11185df1a0a52f471286bb005228346d98cc5125a447463d89e306720c2c5b042238bbe0ec404282231bd60332111c085125a341403182511c722e0c111459d88d24c222cdc0a929f116566968d2904f24f222c9d3851695162606389bd042606f465f82d080bf011c191805f000d15fe4858f168af72e645e9832b16a915d693e86c11bf5157e2af8574865b0cb45238a4101190cb657b8ae7065a2c122bacb95169a0cb4602455f970226da2a8c2df1d7515363528ec28a1f53dc648403d8a1e011401e8f128a1f3d8c7f1403f807e35ac73380331d7d14263ab89190ad9139e01480a313f902ce47e802f016646f2090c7cb082a04840ab44af8d7259c223dc9a91b4d02de90987e1016d02ce0598202836706cc00443c582ba57121e1c18f274909c6aa8827104d609dc76e43a188f63a74091868a83870bcc7eb4007805249b405481bd0386270401789f9051a001a1a9c50f13ad0d1e04e9443068e504402591a10b5616a4ac689c8868f0d1ca21830b13c637b4046434780965634a21834706a605ec4ff86e70742055c0b881770052021c6d389552a8d0e860a58123276d0d4e1a3810f069305dc0b88e6c868f510c0bd815113fe1b9c6c443259a3a26ba04bc7d10f7a0c3c1e1800d012d0bee89b80512292275a163c2f50da24dca161ce390e91080633d820084ab1c0c12a429582c6371a0cfc0290e1e088404f8cc7033e38e404d80851b5a0a5419f861105662e0c14e88cd14d90a5604d819f1c7202143868dad0c7a0acc5c1894d0b8249f40f981eb06a60dbc3bd419f833e026c0b18e39010a0074014870f0b5a177c31a8b830566) (q (ReplayFast.packedGroup 6 0xa04b118c3481170ac461b82e305ce2f843a9808514c2083417e821f260a002477a930705d2394c48181db00e61fd40ef85490f4e06d4adf813301160a1e8e0828685fb1ffc17142e985ce0b8c982951685cf0894171c2b1186e30d41f0808514c2083c1718c39069617f42858e4b2c7619140408c2f053e4f9c1438b831fe20e5c12842e3856230dc61a808514c20b9c5f0829f0ec60204171916885cf30d41bd8563186213fca9a951703460d645e242e389ee13fc37486bb18610ac615889cb01463d52158c2ad17c20abc53089cb18721d3c1588c352636142c1988287280a54d45b0816310d621cc3fb95b12a2e168c5e242b1855a2f8461c874f260a2f841578a611dea545c68882b085a34c2c1be42cf80e2315a132c9e31e31003e0078264859b206cae442b782fa25546644141899a050214dc07124d9097e104854f1aad06f60c880bd284233943cf871d109e14ba089c29b00ae318412f805718c24c1454d8085148a0a1c05e81bd17ee081c10f895b093e0a8c04080e3020e1e1c41380d702262dec15b8bed2b9a5214387936a856f423c9988bef077614542bf425f84be2eaa14dc05726a231820dec05718c24c1410f8085037a4efc06b41bd810a291402b8c61260a2a6c1b3879280af0214522829b00e6021c04881bd00ae1d549838a9b00e223b202bc085148a0a6c04e807300ae2eac5fb8ddd0c0e0ac61518080837b0214522829b013a01cc05c81bd17ee377427d429b80ae2eac0428a45041e0ac45fb874d04a20a8c0409475053602e49b7878d10ca163427b8d0d1bb90a6e0428a4500ae2eac151808104a208e4107811305362a6c05d936f0f0e484c3e3889a8537015c5d582a30536044a158c0571756021452281bd054602e405d811315360a6e03884ea8207152408141bd80ae2eac3aa8085148a083c5d682a301024dbc688878d06ce219454d858b0a922342089c2870226021405f8a448227044c54d807111fd044e0428a45050e044c630820f0102156c9b788fb0f1a2fdc432963e82270a1c0428a45260a22b454d80bd04be2eac4ad8251093e382c08985c280af02145228029037a097c6308281153601c4109816100ae13dc6b8962103f605a202bc057010a29140de825f18c20a0454d8bad2b4221943c688d1020a15bc05f828680af021452281bd04be31841408a9b00e200a45d680732a3a061493484f72b42218443288230f1a223447f80ad01723c442a496bd050e015c3158661089e4ebc1c542818ea6083405d8e5306ce4c1c48187f52a6a01cc0ef87a709ee09be0da81330309097e0de8085148a2eb416b9305043e2a6c12f82479ca61fcc44687ef0f8a1fd4412878f06ce02ecb2287530c560ac4b239363258a3d94330864101be25a4a558817089506f60428a4517ee1d2c0de9305048e2a6c040820701c64d4432386cd050d06f60428a4518c2083c5fb874b17222eb40de8a9b01760a6c13783e105020a1c315855b257a31bc36a85fb09521cec02b8003275e0e9214dc08528f906f60de8bac8503083c1408bed03ca02ec557856f11a107969d981e50f1a1b5443295a085031ac4ace93e717de0eec28083c484df0214522824718c2083c5fb874b093e3774a348e4b0bfa566c42f886110ca1c8c32186410c8a1a3442787a10f1a22345f686610c4a18ac143963d153602ec75a84fb03be037c02b800304de149414085650dee107c29f84e123850a06314899d2a9e2fc496f8f2d0a5a124c17e426f97ee377405d84fb00e609bc0f38b3d030a553c0998f2c84df37745fb81ab01763ad427d81df00e619449198133167a553c45b4247a6b6087c123862b04bf4efc143424797ee127c2fe8085148a4c1454d80bb040e2e44330888b1122210c3c78105020e01cc07288ad17da2fbca7595ad2651090e2d585bb0c2a0d3a0b5c24327ce05ac69d824f0536091caa38243130a097c1f085d12d31097e57a824384be0a8c04289851a76090c014817502fa024404389451312290c4e9425f82d634ec1278d3904860a0c12389851a760a34a4a825f026200f411b87b30f7a09bc895901f1bfe08ec186830f0a6e0c844e9425f930a097c69d426f80ba40841f2901c84db091c55b42439a72091c12142638c8a1d449e6425f85e605ecab04247a92a34ec4c2808502f60f1c02380d1035600a4043802f022a34e4098956105e60c7a121ca0f1afe09b469f41f983f2459a10cc2830376346c14e41f9921a09ec76f4129840604a46f241f194ee0b3a03fc07f03e107d6149947483e3145c37341d783a607d20abc12300e2055a0e0c757014a4a520ccc4211c55057e28a877082231c4c00e871482171a9c45a40f78ae603042df40f3886a035c6f940afa8e2177c662847f08fa044407983ab005211f40f580f7049602bc200898111a6391c1d040af88fa07e40f5818302160e82056c07126b9020e98281991696057c0148083008e021c47596930106057c0e09305013a510c5ec80ad015e2fcc042856f17b22f9c06a94ba83834c140cc95371695066603889e3033206fe042819a83334c140af809d17b2020c0568c0300e24f6c1278bbd24fa2e4c4dc82b705ce0ba47df85fd049a300457282a304de512c812415fa60a02b41098071238206f47a18b4b18062e4c358818524b213dc0af816517f206649ed951313c5) (ReplayFast.packedGroup 6 0x43b40b582c7221509c6135903d0c2e08c4138854d221509c6135903d05160a0c84586530c2e441c7f1868d0dce09c4ad58cd1007a21043d987bd13a60c82138cfe30d1a02143ab90b70e2a068c771826f84ee3c4a135d0b704d63f8a133c11b1525097e1e393d083ef0b541814063a7c23bea00dd5bd04a10056031801503ee46ac00d83ae83ef005403183b3014e088c7498e5d087e3a3471b85b6802b447400a801b1ffa40047fb8fcd122a3d5a00ac01500c6029c2ef8807002e09446468270818709547ce4015802a006c01b911d07664c241f0808504be19740fb801b00c644744f180c326e61b2c17441f793c644bc89281f71a5d097e01b85cf13c621543da887b1a2a181484b86d1225d006e12f85df100e006c00c87590c5e19a453a8ca90dee29ca12fd3090bbe201c00c826e802b018c88e83b3014e177c128825f100e4c2400a801904ce09be496851924a1099e2ef866b054619a467e8a750dee3a1a12fc5cf04be099c4d98c810da21ee43db87b50f36221c43d853109ea3e4479184cf1a31099e01b8f6d135e12ac3dc90990f0631f212fd0ab1f42173c4d983bf2266091e1f68e0c847b00a424a84f9058507de2fb912483d302146158ac514be2f741408c2c834b021c0bd8085049e1b9c15987710c9a02140bd804902ee05c40388e6d0052369c4bc895504323aa439e939d0809062e3738fdf276d04a64dd80bd1e8a2aaa092c757031502ce03880b3024a04a439f40b3812201c440f817b1c7205c40bb8087005202cc0d28d1b12aa07cc6d3925526a6099a059c09100e205c40bb817b013a021c0428029247a13c4059872d0e6a1cf49a9888514e603e4afd82b2834b01c4042817702e239b404e817b080902ce0bb81710052052c0bd923d09e21cf4059412982ee05c40428029010e369c4aa809108f605ec71c867d24c2495c09481a501e207a435486f7259a199c38785b319a60aca0f4c0851c721d6415941c9a72a129418241c18d564d4c33e84ec836b1bdcb0741359f92250c83b40ff92920d5409281e881fb03fc0b980fd0a662dda07ec0fd179604d462c80ff014a015c8dd8bf314de08341ab92e70fda1f849d68cc7175104d60e080ff95b2015c8dd80fd179603fc5bb8bf325d61fc43eb86d717520caca79856318a5042e15a929b175103fe8dd8bf300ae03f45e58a6f15b24bac3f687e10fea1e9c0c78ccd0ea6083478a8df9036a152409986a71c820c1c376934281fb03f40858057237629bc0d18ad917e61d4c98380fd14de46ec02b813503be2fcc10681a315b22ddc1b292e70fea1e9c291807301fe09ba09acbf3026a015a07eca6f01fa0204071805723762fcc09ac7531206068c56c40fd983a015c53791bb17e61d4c10689f313ee0a0c0e48b7706c64b9c3f887f510861f5c3d381a32b462b6478a8ba9260e240c1958073000601d40ef81e101be06d40998135030a1dbc27b851b233a314c18b80fd0479072653791bb17e60b5c02b875303462b640ed82470a92022c4fd86b9011d05868e581608317330c37289ab0a122f0202bc0570ffe062a02bc08514e2317c02b8adb017638e45fa875506ce55e43fa878f2766312443a8c5b0dee219c0c587570052158c0e48c5511c21a7c352825f08e215b44738c1f09aa12bc21486fb2ca1072662f8e3917ea1d5402b8adb06ce021453895790fea219c0c5856318aa097c45a8c1e8317318c02b8adb010a29c405d8207005238e45fa83670e9e55e43fa88670f4e1e3c0e48c5f03ee4ecc62d8c490dee0d042a4855b01162cf4213818b034233240da813324d10d0662f808514e2015c56d82070b1507269e0805715b6021453885490ac2072212fc4ff280507de62f886700ae097c56d405783ee307c042930502e6317c631850b00ae0d745fa405798c60dec015805706620d045bc41f7810a084c038930518be0df41ae8bf503ee00aca9a835903022f3402b938f255a058c8e08955235d0d36038834c86fb15bc1bac07109650d7614f824a83ef13dc014807106ba021c04e8d7103f605cc0fb435d80e218621a0ce3917ea1b5c631874f010a29c40b182b31706487c93e896305821cf415a8bcd06b256c43f687e123ce316c7098adb06ba0d046fc82530a924d149f4435d8316063ca3d8bcc869f01c492c434b8e3a1c8c332434388b6035a12acffd22ca453c255915c83ab075412a432d80e2391a057c3c9015d0c9e12680d6845b089c1168fc28643441c80e8c6b1cfd0c7e98b8d0927010c4e508918d1ce90bf628f805485d311742ce42e780ca03b2171c6f915090ac66a884610ef505ce0b980a504cb50447204173856205cc98280a50ade15a4a23819f00e2068c08d8c972b5636344fe892d08fe0b54253830704ca19b47d8826b1e55046e038811a856302942124173805205cc32582b082e700a405181728563582431a862f0af103f635985eb09bd022e042808b01fa035c77a8ef081174c149e28be101fa022c6048c35005613dc0ca428782ca264a07ec0fd1c722f8207ec0fd010a298207ec37b01fa0ac461b828700123bd4a8b820d06f6022c604895b186a35f43aa93dd09ee240c3fa962103be1e9c09981b4850f0dec14342b186f60ac400482878116302404e818100e2084c14342b18ea608340458c091ca602ec48183670fea077c3d381b50266))))) (q (q (q (ReplayFast.packedGroup 6 0x1d6413040ff8cd236ec3ac81e30c720abc950825100ca073c1ef85b50be2251c21580ff03a9078e04f8029079e19a446141d581e6022a04fc639013e382c0ea8d5f04a1075604f8e0b03aa19ac3348251136a3b4417385b50be236fc91f89471b7603fc14b8ddf0115027e31a809f04a2019415182af0c72078c3bd81fb8052035c1fe81fa83c719a40148617246a33ec6ea86ea813f0a8c01485f5013e51d20eace3d04a1072610d81fa837b0a8ca3a40a185263a2202ac5df26a21d6c0de8055297a24b431e8d05080244743098511014227c412841bda6a24c220c0c4712bcd05de66d80fd810a0284086945300fe0c247e385df005203f40bb845d0c6639142c2808d140239ac0bc85fd1ffa45748b290731f3a133c0d78e3e82f3329c51e417781424c22086c639261103f605080e9a8a6046a066c6450cbd028604280e9014201fc00a80290bbe18cc72280cc81d301fc1848639002a062a050c07f0612062a03fc0850052177c181824d2ba21dec30b87cd03a9014618193090052514c2ef863303aa1f343bd404b810a03f2018c03102f2012c0dc86e6809700c40bb8179042607ac0258051065a4f1c8e592b50bc200a420584af07be1a7c0cc4051806207ac014804b0bc24ad4350819902ee052c0bc805100de3434128923f134a4a842139261278d012e01881790dcd00c601896510096014401881810a461b9c3538884809700c4291809d1db500c603f929b00de4b8404280a1002e00640188051009e012c0c2898102fe13dc28d8d4901d20724a0883090b4e352c240810d16aa28c45ab8b5d16b62ca45a98a890672081ca3480e504c624dc20781e2821b06f403786cb021a367c2ec82370f6e221c298952d060e397a0e4c185130203a428d8cdf039207366a584808393061423895f924d201bc404846a81d31cf404740a180de56349b283c080ff028403f805100e2207c45a40a184d601fe07480a100de01fc66783c080ff0284291806f005205fc934807f039a3c44b48407f9302470403780a10a361294934822d00fe03a436589e3039101fe55380e900de4b84014840900fe2464047422d8a86503c3438eb883933e6c8b08ffb229a176419240e9814219fca19817f0d4e0a52050c6e7030a012cb28936480ff567c8e0929e80df01bc29186e72cd2517c2f080a100a20a0489b83b9013a343476d91bd013a148c0148251254221c414581650c4601fa050d65100df01bc37381b90bc20edc0c2406f8a3601bc0e480a1130208b4074848108a20eca116d20d2bf24d942288c72839350cc906822c814357ac18a81b90b521144906956680df511c7118e831c460e6ca2382710b0a146c03786cb03923ffc7f78ec10b9222e40508e688393173c28d806f1c460e6c36582710b0a07247789097014222e473841c99c460e6c13885850b9e146c03786cb059a3acc79082f311724dcc72e943303910b36711839b04e216142e7851b00de511c36580a104f60b32050d43301410b3689688b91d2d072628d920d03920f8411680e908a233641d9848281d346f4ab380e9130108b6b1a943108a255c20e4c3e1288e146c711839b0d9601bc13889e30b0a0724b1a943108a2171c0508eb31e6e3ce47608f211e763ca44d78dfd0bce089c1c6860b0f663cc43d884a50ce63b9a050d4310b5a171cb1a8451086a388c1cd944704e216144f1851b00de1b2c18e8ffd1eae3ffc7f790011fea179c6fe838d0142182c7fb84a5094208b46898527059a21ba18ed4310b5a171cb1a8e230736511c138858513c6146c365827b1f3e459c6fe91510aca12820e4c51b07c201bca238e2303924c8a18bc1690a4a428a183c72d09c632a217dcf8709a23e8a171c2e313d50ba61b18f7485ab1a6441b849a854f57e400a42038de223ac101428180a20d4a0fbc08500be09c413b871900a207dc11842778066177c13292b90c7244dc1a280851cbe01c471c809d019a0acc2058fdf09aa2aa418e924484cb4ad417d802904ca1ca2019c029068e09dc01992b505f60944132c201049a18cc2f782931a62195a019c277006644dc132403384ee0d1c73b927b1e0200cc92585df2572434c86b85cb1bda44dc868807124d622e486183fb219e1354260879918b909de03885951a7a02a404292fa84e309ac02f426f80e231b2135c26b226e07dc18a426b99b606e438c42318b2a448c69e41f788be34f20e4cd9f04f60baa0dece99225e4004123916482af10440de41318b923ffa064c05102ad02c60e4832c80bf42dc7f1801f04f2442200fc05f003e2b74135903d010a3f8c85b824d064609ba031c70f00c5017e135903d04a2422c06481310f721e0c73f801f15ba177402f80b121da05ac8eb401f9fc642dc137801f04d640f43298085046202a49f0894f008e276c191405f84d640f40428fe3006e010402f4131a20e3f8c845826b207a0214098885b046e52ac02fcf83007a017c73f40c983ee3f8a00fc271220e3f8c845826b207a194c30b95ab26d2490406494151142334401e894f237a407400f81f785da42da00fc027003e0234a9583e102d60f6c76987cb0b6a07da138c26b207a09dc1388703282109de39e8ea50cd23abc9068deb016a1c3c2334271a20e3f8c845826b207a194c30b8085046209c415393e127be18842b6803d003e46f447396650bba) (ReplayFast.packedGroup 6 0x4c32041c02d2b99000600080851e3a020c7a280710339020e04180851376000405180cb000206ac042856b172e04a406b83671e01032e04180cb1e3a23440428b97025200047a280d706ce3c1a065d35100023c744688f45010602144dd80a383fe076a041c0011e3a152404188d11e89020e0518083172d028e2ae811281074d4408689ac800303fc57f808513760a8c5ed800101064c1403882130966046c2a480b918de01cc328400181fe2bfc1518bdb010a2aac0a28b970252000405195bf135a156c06b8f34800313dc0428145172e04a455589bb00d203fc57f8b8d131626341b580cb17b2087c3ad851502262f542ae815d029a000406e80e5026e2f447b286590f161e2457188430f424b540128bb517ae1be40d385610a8505360c8818f17ae2ed42b08904826f077c06f80e10006077409b848b036e0c6c48d40cb89ee2f744c5898d010a26ec3a6855b09f64f4c0ef80df01c2000c06594d6828b2aac04289bb00d203fc57f8bdd171a262c4c68a0505462f6c051814d17a24f044d681bd09ee522427d814510c221943d0878d020e077c06f80030622044c09b81c0837b02144dd80ff15fe0a8c5ed80a300d228149e089ad15562f740de948909f6218443280730f421e340c281070266044c0ef81c18ab206da0dec0ff15fe0a8c5ed80a3278237744d6414d97b62f745c686b1010a26ec0f280e517b2041c10f89730f161e1c08984f70a2a210c4138bd52602057401284dd081e2f5c2428db8828b2aac03486b113162634a4484fb10c6218443287d70f421e3408381df03c2037c07080030632077415c8117176a06dc97792f88147051405189ac828b03fc57f808513761d6c2b5856102262e5c0948bd7043e2aac32e80850c56035c2aa8bd10cb203e448f814502ca22b428a80870122093c10c4145818a2f542438f40814702145ee89bb0146152455592b710c221943d0878d1e5a02144dd8c6f131626340898ddd13de04ee09d813701be03840ee410d8ab2044a07fc0ff17b600b446d8f1c81ff0a0c32e824b010a26ec07180690c8e2f743a586cd172e4d444d68ddd22d1032e0ee81370225028e50280bb1399027e07f809f0146021431980290e061c2401682c3019604342dc89190cb60942086c0cb0c6600a43878709085a1c0c539802d1c723bbc12840cb805a18cc01487030e1e1c240ba8e39056616e42168a73019619f40e240ff813e028ca38802d010a0b0c31987030e1250c42cf80290e1200b42e2861d0a06276204fc0a31a1a1c3cadf863300520934384802d0c4a335c04f80ff158603545608ac5157a2aec28386450f4608141c3821081ff05acac69443002e37a4158409f8e1e027c0b5945303720b8204fc0290c661c0c3848cd70e1e56fc71c80ff125229cc04f8317093e26b42ac915481ff1c3cadf8029049a00b407f814d2c2a34c207fc029038225f40b490ce81ab00b4063c0850585028e014824d0e1e00b40458009014656fcaf480c7048618f2063c223005a18940b58c070556304460786451aa6156495f40a3849a002411187030e1e1c24346802d09ee05aca5e8d051bd611c435680a318260aac2168d53179e2d9c5cb8d608147088ca38409f99aa05a204cc071028901a6103820d155500b631c866b013201a401696990c9e319c01693e70052090c32786350dee31d45fe409980d200b49f392350c7201a43bd864f055e03fc128406980d200a4051406980d202640ea802d055e00a431c862f049a035c3348929013e0434782805f1de23ccc7908f371d8238e454a86d51941027e04c80690c72177401695e880d3026401686350c7257a4034809f008e0abc31c912301ae4e3c33580991c2a4f1449586e71fbe07540fd8ed8813f02643738fdf03aa00b4157809f080600f452f8639182602fc07d409f813e18e4111409f805a02642ef843511f10266034817b00d2333c063803d0132017c0ea802d055e197438789e3013e10d406a80fb2ac603da07dcef11e423cdc76082c71e75035608d80c7813201a4157846301a9026603482af037a026406a80d90379026603482a301b20abc0148047018e03ec0ba8098837b01a4157825f0379075e1e380d0837b01a4156866b0cd218e466784f703aa06f46f981d70011027e64c809f1ff9075e04e934f179e303c1b3953483ab01a401681d5199e05aa0eac02d130a177c1f083b700d301a401683e1021a34ea034c63900d219a4335911d030a005433d82511c021c0c2be41bd93ea390c41c8809004e14ea034c639005a101c15781bd00d2035c0e7d30500e2132a0dec02d080e017c157865d007e044408d8f0482233c8472e8f37184a35ca04fcc9913ba3fba016c09f0c9e00b41288cfd037900b604f864f0eb218d4016802900ca0ffc3188cbd0146251c63b84e50859027e016863907661d641578029013e094403283ff01aa028c0bd863116d6351c7698e3d055a1c1c381842b09c2075c4ab8112813f00b431a8b4f18ee18da016c1e30cd200b404f92a104a201941ef85f1128e054204fc02d0cd218d404f8639055e00a49e583cb15be22c40ea834d01ff57548d7402d813e18e415780d70cd2078c1f080290c6a1d640518dbb01fe4f2c1e58e0115be22c433788c50e8604440ea81cf060a0b9404680f713fe1ccc5e48f3d008a00b46c88f4883ab)) (q (ReplayFast.packedGroup 6 0x13847668097002b1294773400d9e76002c1cd8f311246516a005c0591d660054799800b1e763b044d78ce309921edc4438ef10da61a5a005cec100b23acc79b807900760034005403b9d82016475982f91e01002e05b8f391e260164759803b002a3ccc42a80ff0f661ee425884c323721e0ca2193652bf23cc479a8e5d003210d422883f500fa59b4794800b1a4502de02c8eb3002a3ccc78994471de23cd417984c3001a03fa03ccec11e6e173c78985e100b23acc01d80151e660f8469e802d01fa021477886d505e60cdc9bc8933001a0dec2f28ecd01fe12c45c18e911e610166789827104ee34f200ac01500b23c4c140827107f63cdc79084011cba3c047738ef105b2091c76040599e263acc00a94331e6e397476085cf00b23c84175805b1a9e3bc202ccef11d66005478980ef00323a9c7988119076610d41fd80c91e723cdc76085cf2866397401d82f30f220efca3980790f661ee479a800b00b246e43c180b71d9a3ca4ade860b0831032675980151e6e3b042e78f132866397477882f3001a091c8cc8f2105c20feca2340159d823c4c79b80fb002a0b5c0648ce2802b3cdc79d80f1002a3c4a07dcf3b01e23c4c2748015802a3acc138840107f639741238f2081e30f841388eb3135e3c4c01d87b90f360bfc36f8f3101e203ec27082eb1a6e333c79c40fb894a330477340f187c209c47598f13099e3cd4a238d371e71005679d8f130a823ccc07d84bd099e3cc479a80f11e72117400a40fb807603ec79d85411e663c4c01d88550f721e6c2e786df1e623a6c3ca8e5c81e33c4c01d88550f66173c11384cf1e6a3364794838f0c16040479089771d9a17a40788932820321543d985cf044e179c9b980f18d1e1ec203ccef11e2603fc2f0803b10aa1ecc2e78073044e353c49c807907c20bac9b283b100323a9c7988391096e1dac79a80df031a117479c82790f49003601d800d023203c479881011cba040c79984e11e6e0baca638ef08207397479b885523b22dca080cf1328665664a218f331e420f8479b93730daa3bc207fd4410b9e3cda078c1150232337c79840b799b2114479895f9086e12c41f08e5d1e66475c1d98f208147021405b8b5d014630a41b293550ab2015a05bc029016e30440738ac306ce30a41bd8fe126aa13dc2a486a70249039e0428172816f30a404288d7014705cc561400f801e235c614400f86ce53b40428a5d017a344498f8b1101ca30542c1837b001e005c011400f810a2974a76800f03be015c2ae8df8801f021452e80bd27ce0404039800f115a382a007c47f043e10d440a85572482069c490800e80d3005c0368c46802f00041208251050606ec05b80010376020401182410f02058c90f821f0e7a01a400b89551c2101a6120878119920942011cd8b260a25f40008ff1043e4c140b080a3048249f4252921f0e7a021403680e701e2008c9f480dd03e601a419880ff182d01a65258aab140a2f4c03481070f12584c3d0923117ad008e000927d00460a344bf40ff8662297c61685e32c8903c607c8815004625fa073d305010a01b49f3890e810306ec03680010b0607fc04082411fe203c4042927d056a039c4be81e901fe205412981032a6a0cc40fe41039496540c5ed8aab140a4b7c3f493fb0a92156c5da8bd725de2f3a07fc90f0662292c5ed8a0503ca2f42073c0f10002160c90f86c1048249f40b18ff100e2084c073818308f20b2427b80dd178603fca9a835906622cd207fc085021a292a078c0010482487c39e8583016e253c53640b7800209040b182c10f02039c54f921f0e7a0a840488cc90de238441c2825d19a20adc3e580b71c62373a073c34f07aa03c466440b780023fc40b440818b0607fc0008aff16260cc457480b72a6a141c04040b7810a289c0b180b700e20d3c1ea88d100e6040a05bcaff06ce29f2036c00100da02dc0738129026e0a8c57f8b1306622ba4151814515fe083c0b182af107654d443280ff0f1a01cc084810501ba08cc0954145961a2c4a09bc129016e0a8c587412981ce02dc0ff800102c601b401482af01c604341068903025201cc043809123161e34432813700e2372429289bc826f2b1455f8ac10a0220ea094c0e7016e07fc07182af00da00040b1810d12060d3c5628abf15820cc42808a8901fe54d2086c1ff17ba2f545ec8501041e1634432878d0212041c039834f140903fe0b1834f2a3251ec54f40e7816e01b415780011496296c52f8a59066228c4a9a898306ce29241b88a1a816f00040b1802d055e4c14ae682a301fe04345258a5f1436295c3a7833104120d9c073864914620e0c3f69213016e0a24524823905810436982810d26a22eca086d305005a573403480e3020e1e1c909810d04723d42086c0e3051236a438f8bd112062aea07fca2715fe2c4c53e8b0902561d3c1b3900e80db000461382490d8e3fc415780ff03fe01b45ee8aff17b204341578a4b1fe22bfc07186c7184e092407f8bd901962aac09493d30ab6153c5e785af17ad04a61578a04821b292c613823917a239946d484f70f9e219ca4440ff805a5734a5b406d8002032c613824901fe05bc26b802d055e1d64b04837723e23b4c51f806d043a0cf42e3856501ae2ecc7908e5d1e6e3b0448b8331048d03feb1880008197309c0b780711d91028e70583dd0be2) (q (ReplayFast.packedGroup 6 0x21610680d080f302949a94029805201e2033c08500cd001e0428006851302141a14179810a05e2140c02919b9072601481c8847b021411e42038052080a118c08504610626014818884f700a46644271810a0c9a136c0290b81098e0428e6a84c300a469840f3810a03ca12fc0850aa10976014858884b300a42844253810a143a121c02908f508ee04285bc818302140604239810a166a11bc0850a6903de04280f6846b02141c24233805213e2116c08508d100be042802e844702141b7421d810a3bba10dc02914cd08660428300842f02147174209810a3bd20ccc029033107fe014837283f7021412c41f3810a261a0f7c0291c3507a60148cd683cb02145af41e38052369a0eec0291419075e0148e4483ab02145d1406b810a01aa0e3c0851e1907060428c68837b00a42a241bb810a1f720dbc0291ba9069e0428a06833b021478d419b810a298a0c7c0851e5d06360148f10830f00a43a04183810a393a0b9c02906f105c60148a7282df00a44bd4169810a08d20a6c02911cd051e01488e0828b0214ac041378052233a098c029116104ae0428a36825302145164125810a28ba08ac085146104460428a3a821f0214512410d810a2952081c085143d04060428a4e81ff021453240fd810a28d207dc085147903c60428a5e81d7021451940d7810a285a068c085144103261528829090502de315808a8157127440340a385de04f46e74097833e1c1c00e80ed02d6000203ec08503ad01e63818ab514cd01b600a800f801e1ffc71c800f01462f6a007c057185a01b45618e3917b6003c61485072525003e0368ac31c722f6c0079351182101b66168057260a30a4283806d278a30a40158bda80db4f140009305042601c40b1818326ea3f62033d3db03361c62031c04719610176042802d1c720acc141808080b7043c12f404d810a0a6a003c04d000d010e0148171008501660169608808b00b448040438092143200bd67b097213447cb4015802a00b47418015005a0a8c63c8017131d00f622a805e802b0a8c00a802d0b2900be0388348802b00b463c8015002f16046d54015802a00bc13d800c802b005c00a8f57005a0abc14d8594802b0114099801500be117ca2f80a700b1005602d80150cba010c02e843500790176023802d055e08c202dc02d00b6017c02e8063086a03ac3b38c2280b70114099845f00b5018e00a8133005a3f3402282af0736017421a80eb01ae02ac72681c70ebe061c036405d8cba00540998269073200ba01ec24f00790116022805f008600bc2218015005e19741cc40459ff6011401685e100ba19f410a960880bb3fec01782af082e3fd421e860b002a00b401d865d1fee18b44408883105e21ec300879c808b0054017802d00760abc32e900100ba017c20b8ff50c1610f4022862d1fee12ec440405da00204cc02189e30b490116305843d073e18b402f888310f63454a1d86051fde3eac36789771ff10056017802d00762404157865d07c2011400a8e6927020fcc1fa841704e23fe47fa8f570766388c6a1860b086a3fec800862d110220bc4cb8ff709c251842d68c7a802b0f8400a804480b30c2c326404587c202e4016890104da367c7f783e91ff2029ca198e23299100be0168fff002e00b40178d4500bd00be2e7802d055e1974022801700ba00bc8ac83ef2cde1b547cf8605009a21f440183a3086a08c2017c05d00c6005c1578029005a0164128804700ca0f1c017817b01a204547cf81ab05e624e202cc02d00b20fcc1278e9680b301740318045005a197402c91671836277a031c02d225a179c1cd8fff002e02e4136804500760abc32e85f913ba3e7c21a804d2246165202cc02d002e017402c83ff00c6019c7cf4063805a3a5c7ff8017073600ec157813305e6353c10b81ef1d4e06ac78d405d805a42a202dc0a70309016601682ad2b7a5784036403dacba3eaa01dc5cf026100560168014801b003400bc02d1a790056b319608801b3bc40058ec10bb60e6c01e80171e760bd411b87b510f61edc3ef80151e6e2804677943d066a3ccc790830d1d1e3bc47608f371402003200bcd3d002a002c1cd85dd0ef6018c6d6401580160e6c01e8ec1002a3ccc01d8f2107c6016475984c71c3220143c2801723ae397202cc00b00763c8476085db073600f402d8e5d1e6e134c02c405b8506005401d8f21049e3ccc766800b07c63b0402e880f0f82135c26c88031e6238649ca84c51e7500ee00a8f3300163b042ed839b007a3bc400b8e5d07e259bc759803b098a12fc2568f3b1e6a3cc46ad847f1e6e103430695bd1d9900ee778800b1e663b0472e83f12cde3acc69287391a660b6c7668f3b1dce09048c340179de200547998f37002e093c766401780163b0436a83ef073600f4a9582ed1e01005600b86cb0506002c76085db073600f400a8f211e6e50f445c88791cba1ef4127805d1d99005e00b8015850600544a7877a802b002c76085db049e05ec7788f371d9a3acc179885b0bd2051c3d98f310f7a138411d830f0029005e141800b07360a7c01d816b1de2005c040802280b3002c1cd816b1e6e3c8476085db007a397408888b923ae016c1238785111e0b5c40284350c56386479c86931d623cea01dc00b073651c2006c00b1e76175c02282f5108232843d987b71e42221c1ff800d0b42) (ReplayFast.packedGroup 6 0xf6003863b0c6600f40eb40298a4a001c00c807d0c7618cc21a802d0a8e003c0cc8065005219ec33f9237050207d471c81448033001c0028061000e026c319863b000a01fc042833f1c720064b10809d04ee103200cc0850032010c18b8185022639841358354810b00b42a3852480ff1a9c0eb40618e06021202ec16900b9006600c800700c21bdc03f8051000a003c20f8b3d0e2a36e40d08cde80ff1bdc0168085068a0aa4720861b0a8e1bdc042802d188e13543cc84531972359403f40858c7610d4351821b013d01fe154829d120a327a030ce39005a010c00381b504a2079470581d5043a120410081ef000901761088085046d00662b28006801f00b438487570a8d001603082f1000a001c9828e5701550016030805d013618ec1a280050de604c437c81f100320b4a002c06105e2014401686251c821c54046875b0eba151c002800f003605ac1cd95eb28a603a400582e102f22a3454380cd1521018602e867f0e0601fc030843500c901fe10d806080bb01fc9e080b300fe01442c7821f260a145402e81770142058404b40b3844a01fa050c07f0a420142048cb5500ae04ac5b69577168901fe02e817700be3f1c021800f00363402007c05109ee00b4312800f022a2d6c4348b5280bb0144291805d00fe0144016854680ff018401687030bba01440ff87090142080202ec05d04a20144030843507fe01962ee809e80c31774028802d03fe37aa02ec3e100a201741728061086a001c28e9305011a395c07b8a0080c3017c1728c7119323f0c8008fab057a3ff202ec7eb00a30144030818a80a338e4013c061004e017404e805080bb099403f4051881a009e38780272b7e0192013c02d00c2009c3818709049a177431981e900a22a140488c47004628442f682330cb20c4a011c02d188e017401140918e0609340308051150a41ea028c633250a532c1a881e712e6010c4a740278372014200cc019004e0924471406180c20244a89864c812b010c12840918246049c04881852c36010a048c1232c4101860308091013a47a2048c061005a379c04e962124664c340b182211d0a0524360895106510186030875b0122067c2cb4091843e0186021802d04a247a46f34043800e18ec002802d1c7218cc6238173049e010c03080b30349018631d84351ae21dec14e8ea9013e5362021c02d1c720244043824f188e001c319809b0c76001421a92a700860a3c259823500c200a404f407d805a07ac07c9253188d0186326830b0486563a00fc5fd27fd005e89a95a0800b001c04d8ccf010e02440be8005049a01f4233877b000e18cc01492a718762df2002c09102f6001c04d8005096601f2002c0070c6618ec0eb817b0136333c21a846701b21cc413d802d003e00144f1800d025e0c0c217826302f206bc14b85fd128613448b2400780ca001c030800d0236001c03280c3012a05ec667801f005a34145d9820902d6183c00b4095805a0252061c09d000f00b400380958bba36b40634007800e01942918094815703dc0064095800e00b432a400780ca0254055802d1cae4f1462380e7035609c423a82a7003e001c4f181e504a2023410e8de7035e0a5c67c87b90f3605bcaeb8141018a4582055c0711cad0256006809500ca0a9c01684f704a202ac06182ab19d22ecc6f380e70001030e00f948b27023e8c22482fb099a1c3c6e840ab84a20a9c00f8445087602ac0b58dd11efe56f4705870f0e0e1c340cf8477177e45f428940ab803e111405580c301e200040738bb281e309440168de681874f140d34095801a0194153801f012a01c45d9839d041102ae00e90a4812b00b403282a704a21dec18f828b0556311a032c02d1a0a04e405580c3012a16ac0c4800d1fbe050c078816b0c223a54a328065039208ec00480bb01fd050e04a809d1d09025606186e7027202ac016863d0c2a030c0068143045a34140ee8dad081a3f7c2018065012a06f46c380d9057d050e016863d0c2a52f46828fdf01e2184423f91bd188e07ac92940f1982602fc0784139818604e4003ce57278a11d4016830b060a055400381f304320aa40ec82168273030c32640ab81860e6c0fb85df0155030e09c8271261204e4126870f029600340a18bb301860824282819a829700346ef90cf036645520a1c1392cd200b4682846f04e209346e2800d2612559c1eb816b176504e601685dd1b5a11bc387892d0e0609c412681391b8a51bc2048d86827300b4138846f0bba36b47589621013a38e40a9814b04a23bfc0ea8e02818f09c43bd40c39cae35a4016800d01e608ec2378caa80b722dc0ef93d2808315ec505403d805a1a7c381821b018d001600280c3035e04e414d40058672278c00280411ff640047fb8ffd0b961a641c886710232225c44e889905aa1e6c401887b0a4e14a44b28ff5001a325c7ff824f1f5608a42f485ff0f62189c30483a7007a47da020c00504aa173c00280410672278c42a87b90f3608fc8a9805b0286456a11fc0411f162152002c33913c63e847cd8f9d1f2e3d5c2e58531112e227c41787bb10aa339c002858500be126c11f85291f250a5e14d8f9c835f0a5c7fe41399fbe278c06185cf00b61b4485084ab2149016e8a99161027206ac0d7805b00190a6e3888f6c852f17cc7e64295a40235e445942938c8a54f2068c56b0e01)))) (q (q (ReplayFast.packedGroup 6 0x2a1a037c015011e4f9a01ecb43007a2cfc04c8b3f002e00549f3806f007f00fc0484099811a00545a6812515ce038c323957b11221e3c00b8a87040e392c0838b4b017a02469a88b40807b00f45a140598cb203e412093e908fe051405a81671c0e253a01ec017150e01149ad8015169a00f49f3403f886a005c01f8a86802f4c1400b403f967e2d0409280bd168a0e740054017802e2cfc0ca8b4b002e2cfc291808d0e9a13dc0e0858d10c6210c28c8b470d5e2d140388213013a05fc8e08159164e137401284851c262d2200bcb4b0122005c109807100e64704593817f02ca2d1c35a805903821634431884302b2137c1f3891b007e0f841d6805e81230f84038821309ee3e544ba403f969601641f08071042607040c2817f09ee05940c6858d015e026442f81a30a92159ca474017802a049400b80e51686038c573865901ba07045a58b4d09020eec1fc804a802f2d2c0928015169a005c27b850b007e0232047cb4d035601bc59f803d83560eec54381c11696001c09280bb011e2d0c1e48b47010e023401382e3007a1c62047c5b11929021e28086af2b8a0784014406f950e0eec5a58b4d0ea204940e0800f011a142c2fe858d2b36218c40983f700de15645a2406f96961d4409281c10b1a21943c688610f423cb42688b4480b31d34025c00f011900fe01386e6807b152496f403982222d2c3a981da801f009c0078424804f01640138735011d009e01392e1000e1d5c38b4027804e01bc1af402780961c142a4869f0d4e02943ab80270ada11c435d806f0072472c92b80ed219e017c861803d219900e63ff91bb1ef20614b3a8a1104be070c83d40278d3e1a940e2813700961c143878549004e1a9c0528757237601bc3ff8563117a41ec02f90d50ba600e47bc869b098e028c12f4039a186017c36591cb015600fc73b80391172434a025c69f0d4a012c0e28215045d0176929922d03ce4ec2025d1bb0d4a1c143ab856d029a229434f86a7014a2a1406d825b008b00546234027814a46ec02e802706c60da45574027804e01143ab804b0ada1a9c8dd8471114a029435d907b00de021c8e580912c0e15ea048c3e10121021e0c29651010e15ec048c0ed1421009e022875700961a9c8dd8471004e1c5a025c6a70d4a1a7c09b8005008a1d5c49891bb0d3e1a9410a8057012202cc3ff804b25be07ea059c09123761a7c352821500ae04dc0528103155e2b540dd820d1cfa1d4c1c196452aee2b643fa8abd105a47bc96b84410115024602e91bb014a02441b18aae81230da402ed1bb0d4e02945478b4506ce46ec3538b45025601143ab805d000e2ddc4988e7c80b31a7c352821500b10176353805d16ea1584970405da3761a9c5a2812b014a2a3c293805d26a2020c0458f6102ae2db202ec6a7014a2a3c0c891bb168a04ac02b87531bf201148dd86a70a92565c0488147030101163538705008a01749708b7680bb46ec3538045168a029454786f916720d6c37b8b750256153c73e40458df246ec35380a5008a030c7cc4045a3760294060805d01661f843f687e710ce1bdc022805700964b9c0808ab1256d030638292e081671bdc37c870523761a9c05280b325c20312059c6f70df21bb435380a501663e645dc8bf10182479c7508b90818b31645e58aa5275a042c8f340c386ae0d9455140c185be4eb456b40b38e6a1d5c37484f70d4e02941bd8a852a6902be10993050ca102ae0f582528143175c69a409f819e097204dc07103d9025e239800680ab0154003409585fa001a044c225000d021603880d280ff0184b1e407d80e22852033c06123f901960308066805b00b46824061a60a001a024c3e10191010e6e68222808301c4044403f8092048201ec4ad10fd008e21a80c08043084c07a8202803306344f3400f8ffe001a005c00b2692017a003c02d001e00640038e390df218cc31d8023058a06dc623803d19e5003e01180070c66006431d81b7005a38e4623803d00820084007923d24ea0192010c0610086010403e82510eae008c0038633003218ec0db802d1c72311c01e8245052201fc0d480070e5e00b471c8c4705220064319863b036e1d5c122807f09023214337802305161bf401e8305024657ac02182c501360b5c21a803f0042269464480851d020e042098e9f00020fcc1d490c1142627b2042c11306c204d2010c023000e18ecaf58043004101feade93a702d901f601180070c66006431d81b7005a38e4623803d012a0914032d4af0609018601180070c66006431d81b7005a38e4623803d0615010601680071c7218cc31d801902e20104021821d04a1010671c8023000e00b4623863b0c6600640db803d058a026c16b843507c2075c020806100be31c453c8c991eba044a030c39b03ed010600c85192c4100f63848703127a0982011c019000e18ec002805307a204c402884e1005a38e46238659046611fc22d8453007a0964021809b0082104c18f80228083001c00c8e39005a311c00280f900a60f4c028863b07a204c432c825902de11fc229803d1fe24bcc02184f700822eb4a45405381aa001201ec005086a00b41e48065015d00a614c96bc8043054c02940198032001c04d802d00fa00f40148051047a0aa40309621004246f421181e280c30064003807d005a00f40148051047a026c15480430399) (q (ReplayFast.packedGroup 6 0xc45b793e72b3a00541dd836d165d00c608880770e963b84548402d804e003c046802d0062428c038826f01663bc2018c4f7241607f2016c11100e22a44103813300ee005c3a9882b0fea1e9c17480b32566240a013c00f013a2d6c03b808d0bfa429a012c29f15e500261b38008801738d469084cd0e3500069a887710eb64d3c963815f006600940139305006e00041cd81a7001500063ad92c7260a0004012803302be4d3c01885611cae00b40559200806f0e7402483b300bd00ce380930504120032016c8b3240216440168295126e16ec77c402d9742111c02f4025a60a395c10f875b0b3215840138025260a1ffc0af92c7006200cc1d683b312a654b40164033811600cc01b805916a211b4609403785f6017a019c0092ade00b498b8fa3035a0032016c08b00b2303460584871f2d009e012875b260a1ffc10f815f269e1dc49638b7b1d9e05d40b58063004e08940c740278eb64b1c5bd934f0ac200c43ff8001004a4804b178067093200f2000c08900aa0094028875b043e057c9a792c700621c1c000816b1b463b3c9344025800a4d443ad92c700620c2c71c875b258e057c3ff9351260a395c9e08549005a1a8c35480270e0a57e49008033050a00940b58d5300d2016a019c5ed030e22f2016c75b2c0100769d4844c803701842ca8cb300ca4902002c095000a1dc4003400580aa00140038225008a4f9c00d816b001e0184003822505ae01a483d8c71003a2a7c21a811f01e5006e0298005800e089402280610eb6001423f84770512003400d802d04da025c17880f6805b001c11280050036011423f861504c2025c018830a803717d44908086800b001400d918d2ab205ec01682330615004693d80b52866350c00880b104d200cc01b82791cd100de93d80b52866029c02780ef1a860f8400882690bc2115421a845f006e3fd47fe8fef007601342f388790c061b2c2ca8d6718da02a41ec806b27ad02c61f58ffe802302d4a19927b002202c474b82791ced02c600880b1016a350c1f0804f01de50cc93d80b71f3e458c89690d505f2091a05bc0b71ef2430c2ea907a802302c405a8ffd014e46d422a8ff50c16013c0778fef286639a422f8ffb1eae350c1f084351fae06c47e682ef12ce00d43bf8011022e04648dc841b1f86115c7fb40b1816a350c02780ef2866029c22a843508be49ec01980b71fea39a47fe8fef1aba01367fd876d2372511426b80b11fee14a4a31804d1f6502de13c91631d2e44b485482ed048d02d6053845f24f61c6201ac035027e1e5c8eb40b3953a0442057c0b700ad000604a801d001e067c00040ab80ce116405540678e16009c0338e5701571c3c69e407d9c72011202cc009011604f45a8402780b215c40388059004e15c40df8302804f009c9a9853923ee016403e857080b31c3c2b0856b09320344aa34015802a016202ac01500a9029600a826680af005402b40a3802a157a04cc0150495024600a8de6811f00545984087802a0512042c0151525020e00a80fa80ef00545c3406f802a2da202dc009176604341b382d0807f08e4139403d9a1607e417b812c80631dc40428315006222b4982800d1f5a2eca018c17b0ee100960189305001200f45f1803f17d61abc526808b26b613f45e780bb004a0a8c0418b0117be038c1de8844804b00c49828009149a02ec01e8be301164d6c5e78d53007e2fac4c8899517d217f403788890d1a009408387870f1e213c44886610696189446e8a5317c900965f4803d17c600c4045935b179e00fc5f58a4d132a264498280091aa602ec03788890bfa13f435781df03c200943c587890f1e210c3d0889109ba198425e84b52515009652680df01c2077c01f8beb0062022c5f4803d17c64d6c5e7899513224c140048d53017601bc44486910d1e1a3442c805b0bfa13f4357810500ee01d4448953d0cc20d2c32086431b2a18943d787db14a6004c1998be50916154c428802480eb02ec3d3814f097a12d4796406f8bfa13f435788a9114e1e3c0a7888d020a041c24584892a7a198403a807701be1dd432086430c521eb202dc0bb0d2604f41b4888911521e9c3c791fe807b00c428a803c807f1ffc018403d8ee200c600a803f00de148c5f58031013a2fa45268be7010e002401e80bb09f500fe037809d17ce016c0c28071007d016e5f38a4d00de2fa43a8820f00621634432878d10c21e8404e8a4d030a04cc0388f2d001100c66fa84f700de0274018403d80e62f9c5f48751149a01bc1f08991132a00f45f58087001202ec04596610ab200a409d805a810f01bc5f38a4d059e084c0388be32cbe47042bb86af171e218c0ae884309ba12147098be5004a022a01ec03d00df003c5268be7179e2fac285948910ca2234107808f00e600545f4806f1c960a4c580863f17be03e40e883bb012200340438e5708ea05bc5f140918176073c004408f949a2f9c5e78beb0a165224432878d041e04240718b01054629345f38bcf0a165224432878d041e04240718b010e9a4cf45ef8be92b5a0fe201fc03f001101be1418c4680635944018840c807f1564045403d804e22d200bc03d024a00545a68017150e2d1401f8b4b0ab2039405d806e807f4d6c59f8b45002e2a1c01e8015169a003c04685fd007e32d45a5406f8ea24f4a01ecb43007a1ffc022806f002e) (ReplayFast.packedGroup 5 0x54007808d0a1617f4003856f03b2019403881d3067a04a44c18d41002e1d7424b4009802a003c046850b0bfa000c31580072b36568434688630e32269c71c88a30a92005c02288fb0cc6487c541807f1655000e00f80030a92002427b809b002a003c0468507000e4e24095836d151e2bec05d88f0803f000c2a480070e321a349c4833d002a003c00f8e39002e0114015921f1975007e007808d0a92083ca4491690f46218c435872511461fdc36c801f053e4f1430d8a7b0a9e2bc200fc00f011a005c022832f1ca6487c1ba8a828013000c2a48015000e003c38c808d0d1a002408a820f003e52248b487a310c62ba439288a3053e020436c401f811a005400ec50719d50026007808d0bfa142c330889110ce51a441d820524a6005a001c00f0006005400e820f0ea24adc9bd808d003e2ba414f80810725000e00a801d256e083c3a8937b0006008c007808d00662bac00b81cb1a2e0024197811b06ea2cac10980428067005400e92b7041e1d449bd96b70c8a00cc576829f002e23ec1be8a8c8067005400e820f0ea24adc9bd8023257a001c8af915900fa027474b93e708fe0fec22c805f001a551c03d896d2045008e0258015003a4af400386d52151007600a800f011a00c400a800f011a001c97f863f0c8a191c07e810f053e03e40e3915f237a02ac60d4003800602e408d802280070054001800f011a00c400a800325fe50bc322864710c203f408788230039007e285801e8027006c99240038ea2083c95b96b7257a02fc8ca886310be2184435937b0e4a1c8c32286430c824f4c3f0884f0f8a208c0ef81e101be0384001844d089e0e3c1f985cd006e00d4296841d134220843bb80330f5a0aec0c980130ced00d61c78035083a26848dc87770ff61eb424883a4806f089c115827e806b124c3fd83a5091e123490740138b9a0fcc1c780350f7600cca55827f04560cec0098037083a20748dc88870ff602844b0811c806f14b42498897014100d6410889f083a028429640338f861eec12b94ab04fd00c6283812a805b156402b4025850e07f200ac015004a011403b8007001e3d0c048927d243e269c9c481bf0a9200e45484025804a04449e28a91040e02cc03b936f26761e1c59d92130df20172013c88f00bd005603b8111002a2bcc32380e31c72005c3a9820d27aa4b2413a8092802b0a7c0888077002e20ac3fa878f0fe2210c0138015030a13dc7b68e71001e023436d8b5b0a322dfc5bb86af115612f403a84dd09b6056c01a401580ee0444038800f152202343a58e39002e005457980e31205005608880771c72005c41587f11086003c0468071005a))) (q (ReplayFast.packedGroup 4 0x12c10980710d96001c432886b0f1a1fdc08291ed00e647040514009842601c400b809d059e470404780a30055001e3a6820f0b1652242a484f702a1000e007808d00060054005800709ee004427d800b002a001c27b8003002200a407080090c5618a4447800709ee000c00a800d002309f4a9a801e801b001c006801100bd001e009800b0012003c04680030c5618a400a80070036007427d802901c2266401f8026803b02e44cc401b801e0db400e801b2b3a01f200ec015001e0074046401b802a003c04685070026002c3a88a8f16da0394481801e80270054005820f0012003c04680030c56084c04c801b16a2004c5b2802109ee1464ad08b63015e218c2438c510d5e210c48d8b3709ba2cac9c793db02b20b2c14684788043000c315801b00122d440098b650016003c00a809b008215240b28163256e02bc5b18f591e3e2caa00dc0710012003c04680150ade498c032801b166a008427b877d004900864c1801e803715bc056819700e213ac06792630132001c00d809b08ca0082005c009000618ac003811501d6008c06b807f0ade0194038809b09d600440958079072a002a011c00f011a005401887510045007e71c80168013003c04680150ea2142c004801f01ae008e105886b0fee38e47298016803f000c315800901d6) (q (ReplayFast.packedGroup 2 0x141ba859504620a3400c400b800a34f2004c251000f38e4003400186060b740004007808a0a2c00285948007278c1858001800238e400b8003002a001c042802d11f5001e00180071c72005c00a81ab001e0234004806d0a1600ac05280a3013e032c29240079c72005c0018083002a01bc05f88d7010a) (ReplayFast.packedGroup 1 0x91c7201140058047000a00bc00080030cfe011c003819d030608d439e8737261a22fa002ce39008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34413 : (runProg 6 (evenMask 217) (s34413,get4 s34413 0) p34413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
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
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h40 h76 h82 h84 h86 h88 h92 h94 h104 h106 h116 h126
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34413 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,(R (R (R Z7277 u40 40) u82 82) u104 104),(R u1 Z3 1)⟩,⟨(R u79 Z755 79),Z4680,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1859,Z5747,Z1859,Z1859⟩,⟨(R Z2670 u20 20),Z6598,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R (R Z167 u12 12) u20 20),Z3810,(R (R Z7639 u92 92) u94 94),(R (R Z167 u12 12) u20 20)⟩,⟨(R (R u22 Z1102 22) u24 24),(R Z5095 u106 106),(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨(R Z2028 u104 104),Z5990,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),Z6842,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z374 u24 24),Z4144,(R (R Z7748 u40 40) u104 104),(R Z374 u24 24)⟩,⟨Z1324,Z5455,Z1324,Z1324⟩,⟨Z2248,(R Z6174 u82 82),Z2248,Z2248⟩,⟨(R u127 Z3166 127),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u76 Z613 76),Z4498,(R u76 Z613 76),(R u76 Z613 76)⟩,⟨Z1629,Z5574,Z1629,Z1629⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6416,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3352,Z7129,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R (R (R Z7380 u40 40) u104 104) u116 116),(R u65 Z25 65)⟩,⟨(R u79 Z792 79),Z4764,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1900,(R Z5772 u106 106),Z1900,Z1900⟩,⟨(R u113 Z2745 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3854,(R (R (R Z7667 u40 40) u92 92) u104 104),(R u1 Z201 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z5129,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2130 u106 106),Z6026,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2995,(R Z6875 u116 116),Z2995,Z2995⟩⟩,⟨⟨(R u65 Z437 65),Z4184,(R Z7767 u116 116),(R u65 Z437 65)⟩,⟨(R Z1388 u92 92),(R Z5491 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u76 Z2287 76),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u63 Z3235 63),(R (R Z7002 u40 40) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4528 u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1734,Z5620,Z1734,Z1734⟩,⟨(R u49 Z2514 49),(R (R (R Z6467 u40 40) u92 92) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3452,(R (R Z7157 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3718,Z7449,(R u1 Z43 1)⟩,⟨(R u84 Z948 84),Z4827,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1934,Z5807,Z1934,Z1934⟩,⟨(R u63 Z2808 63),Z6668,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z267 22),Z3978,(R Z7696 u94 94),(R u22 Z267 22)⟩,⟨Z1262,Z5153,Z1262,Z1262⟩,⟨Z2148,Z6066,Z2148,Z2148⟩,⟨(R u127 Z3057 127),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z482 u12 12),Z4360,(R (R Z7801 u40 40) u104 104),(R Z482 u12 12)⟩,⟨Z1468,Z5533,Z1468,Z1468⟩,⟨Z2343,(R (R Z6266 u40 40) u104 104),Z2343,Z2343⟩,⟨(R u127 Z3259 127),Z7025,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z706,Z4576,Z706,Z706⟩,⟨Z1787,Z5661,Z1787,Z1787⟩,⟨(R u113 Z2537 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,(R (R Z7216 u82 82) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3759,(R Z7583 u94 94),(R u65 Z116 65)⟩,⟨(R Z1070 u86 86),(R Z4869 u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1969,(R Z5848 u106 106),Z1969,Z1969⟩,⟨(R (R Z2882 u24 24) u40 40),Z6729,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4024 u106 106),(R (R Z7724 u94 94) u116 116),(R u15 Z305 15)⟩,⟨Z1293,Z5185,Z1293,Z1293⟩,⟨Z2217,(R Z6104 u82 82),Z2217,Z2217⟩,⟨(R Z3118 u116 116),(R Z6959 u92 92),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4436,(R (R Z7829 u40 40) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u22 Z1508 22),(R Z5552 u106 106),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u126 Z2377 126),(R (R Z6322 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u127 Z3296 127),(R Z7095 u92 92),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4632,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1818,(R Z5718 u106 106),Z1818,Z1818⟩,⟨(R u113 Z2575 113),(R Z6558 u116 116),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3589,(R (R Z7247 u82 82) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,(R (R Z7284 u82 82) u116 116),(R u1 Z7 1)⟩,⟨(R u15 Z761 15),Z4696,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1868 u116 116),(R Z5754 u106 106),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2700,Z6608,Z2700,Z2700⟩⟩,⟨⟨(R u76 Z176 76),Z3826,(R Z7644 u92 92),(R u76 Z176 76)⟩,⟨(R Z1154 u24 24),Z5105,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2086,Z5998,Z2086,Z2086⟩,⟨(R u113 Z2958 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4154,(R (R Z7752 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5465,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2256,(R (R Z6186 u82 82) u92 92),Z2256,Z2256⟩,⟨(R u126 Z3214 126),(R (R Z6989 u94 94) u116 116),(R u126 Z3214 126),(R u126 Z3214 126)⟩⟩,⟨⟨(R (R u76 Z617 76) u92 92),Z4508,(R (R u76 Z617 76) u92 92),(R (R u76 Z617 76) u92 92)⟩,⟨Z1659,Z5582,Z1659,Z1659⟩,⟨Z2477,Z6426,Z2477,Z2477⟩,⟨Z3393,Z7133,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3682,(R (R Z7423 u92 92) u94 94),(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4806 u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,Z5783,Z1911,Z1911⟩,⟨(R u22 Z2766 22),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u65 Z226 65),Z3863,(R (R (R Z7671 u40 40) u92 92) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1218 88),Z5136,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2135,(R Z6034 u82 82),Z2135,Z2135⟩,⟨(R u126 Z3009 126),Z6886,(R u126 Z3009 126),(R u126 Z3009 126)⟩⟩,⟨⟨(R u65 Z447 65),Z4326,(R (R Z7778 u40 40) u104 104),(R u65 Z447 65)⟩,⟨Z1393,Z5511,Z1393,Z1393⟩,⟨Z2300,(R Z6216 u82 82),Z2300,Z2300⟩,⟨(R u63 Z3247 63),(R (R Z7009 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,Z4538,Z669,Z669⟩,⟨Z1750,(R Z5634 u106 106),Z1750,Z1750⟩,⟨(R u113 Z2525 113),(R Z6476 u92 92),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3458,Z7169,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,(R (R Z7472 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z4839,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1944,(R Z5820 u106 106),Z1944,Z1944⟩,⟨(R u63 Z2826 63),Z6686,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z284,Z3998,(R (R (R Z7705 u40 40) u94 94) u104 104),Z284⟩,⟨Z1273,(R Z5158 u106 106),Z1273,Z1273⟩,⟨Z2152,(R (R Z6074 u40 40) u104 104),Z2152,Z2152⟩,⟨Z3068,(R (R Z6914 u82 82) u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u76 Z486 76),Z4378,(R Z7815 u116 116),(R u76 Z486 76)⟩,⟨Z1491,Z5537,Z1491,Z1491⟩,⟨Z2348,Z6280,Z2348,Z2348⟩,⟨Z3264,Z7030,Z3264,Z3264⟩⟩,⟨⟨Z715,Z4592,Z715,Z715⟩,⟨Z1796,Z5676,Z1796,Z1796⟩,⟨(R u49 Z2542 49),(R Z6526 u94 94),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,(R (R (R Z7227 u82 82) u92 92) u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7592,(R u65 Z127 65)⟩,⟨Z1075,Z4879,Z1075,Z1075⟩,⟨(R Z1973 u104 104),Z5864,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u88 Z2889 88),(R (R (R Z6757 u40 40) u82 82) u104 104),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z328 79),Z4034,(R (R Z7731 u94 94) u116 116),(R u79 Z328 79)⟩,⟨Z1297,Z5421,Z1297,Z1297⟩,⟨Z2224,(R Z6124 u92 92),Z2224,Z2224⟩,⟨(R (R Z3122 u92 92) u116 116),Z6969,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z551 79),Z4456,Z7833,(R u79 Z551 79)⟩,⟨(R u22 Z1517 22),Z5556,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u126 Z2384 126),(R Z6338 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u127 Z3300 127),(R (R Z7107 u92 92) u94 94),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4640,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1826,Z5722,Z1826,Z1826⟩,⟨(R u49 Z2598 49),Z6566,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,(R Z7253 u82 82),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7289 u82 82),(R u1 Z12 1)⟩,⟨(R u15 Z768 15),Z4712,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1873,Z5758,Z1873,Z1873⟩,⟨(R u113 Z2727 113),Z6626,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),Z3831,(R Z7648 u92 92),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u88 Z1161 88),Z5111,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2093,(R (R Z6004 u40 40) u104 104),Z2093,Z2093⟩,⟨Z2979,(R (R Z6864 u40 40) u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u88 Z393 88),(R Z4162 u106 106),(R Z7756 u116 116),(R u88 Z393 88)⟩,⟨Z1355,Z5470,Z1355,Z1355⟩,⟨Z2273,(R Z6194 u82 82),Z2273,Z2273⟩,⟨(R u126 Z3224 126),Z6993,(R u126 Z3224 126),(R u126 Z3224 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4517,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5601 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2493,(R (R Z6450 u92 92) u94 94),Z2493,Z2493⟩,⟨Z3399,Z7139,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z35,Z3699,(R (R (R Z7437 u40 40) u94 94) u104 104),Z35⟩,⟨(R u113 (R u65 Z856 65) 113),Z4816,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z5796 u106 106),Z1922,Z1922⟩,⟨Z2782,(R (R Z6650 u40 40) u104 104),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R (R Z7679 u92 92) u116 116),(R u65 Z237 65)⟩,⟨(R u88 Z1228 88),Z5143,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2140,Z6044,Z2140,Z2140⟩,⟨(R u63 Z3025 63),Z6893,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z455,Z4336,Z7783,Z455⟩,⟨Z1407,Z5518,Z1407,Z1407⟩,⟨Z2326,(R Z6226 u82 82),Z2326,Z2326⟩,⟨(R u127 Z3251 127),(R (R Z7016 u40 40) u104 104),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z690,Z4548,Z690,Z690⟩,⟨(R Z1759 u106 106),Z5648,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2529 113),(R Z6488 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3467,(R Z7192 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7481,(R u65 Z70 65)⟩,⟨(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),Z4855,(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u82 82) 84) u92 92) u116 116)⟩,⟨Z1955,(R Z5838 u106 106),Z1955,Z1955⟩,⟨(R u127 Z2846 127),Z6710,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4006,(R (R (R Z7714 u40 40) u94 94) u104 104),(R Z294 u86 86)⟩,⟨Z1285,Z5162,Z1285,Z1285⟩,⟨Z2156,Z6084,Z2156,Z2156⟩,⟨Z3086,(R Z6935 u94 94),Z3086,Z3086⟩⟩,⟨⟨(R u76 Z497 76),(R Z4396 u106 106),(R (R Z7821 u40 40) u104 104),(R u76 Z497 76)⟩,⟨(R Z1496 u94 94),Z5542,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2353,(R Z6302 u92 92),Z2353,Z2353⟩,⟨(R u63 Z3272 63),Z7036,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4604,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1808,Z5709,Z1808,Z1808⟩,⟨(R u49 Z2546 49),Z6536,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3553,(R (R (R Z7235 u82 82) u92 92) u116 116),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z139,Z3769,(R (R Z7613 u40 40) u104 104),Z139⟩,⟨(R u22 Z1084 22),(R Z4886 u106 106),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z1977,(R Z5962 u82 82),Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R (R (R Z6822 u40 40) u92 92) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4042,Z7736,(R u79 Z340 79)⟩,⟨Z1301,Z5426,Z1301,Z1301⟩,⟨Z2238,Z6136,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R (R (R Z6975 u40 40) u92 92) u104 104),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u76 Z593 76),Z4476,Z7839,(R u76 Z593 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5564,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2396 u106 106),(R Z6402 u92 92),(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3320,(R Z7114 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z747 79),(R Z4656 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1833,(R Z5733 u106 106),Z1833,Z1833⟩,⟨(R u113 Z2634 113),(R (R Z6575 u40 40) u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7260 u82 82),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3663,(R Z7296 u94 94),(R u65 Z21 65)⟩,⟨(R u79 Z788 79),Z4757,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1894,(R Z5768 u106 106),Z1894,Z1894⟩,⟨(R u113 Z2738 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3843,(R Z7654 u92 92),(R u76 Z185 76)⟩,⟨Z1168,Z5118,Z1168,Z1168⟩,⟨Z2107,(R Z6018 u116 116),Z2107,Z2107⟩,⟨Z2989,(R (R Z6868 u40 40) u104 104),Z2989,Z2989⟩⟩,⟨⟨(R u1 Z415 1),Z4172,Z7762,(R u1 Z415 1)⟩,⟨Z1367,(R Z5481 u106 106),Z1367,Z1367⟩,⟨(R u76 Z2277 76),(R Z6202 u82 82),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u126 (R Z3228 u94 94) 126),Z6997,(R u126 (R Z3228 u94 94) 126),(R u126 (R Z3228 u94 94) 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4522,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5610 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2504 u104 104),(R Z6458 u92 92),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3417,(R (R Z7153 u40 40) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R Z7442 u94 94),(R u1 Z39 1)⟩,⟨Z917,Z4820,Z917,Z917⟩,⟨Z1930,(R Z5800 u106 106),Z1930,Z1930⟩,⟨(R u126 Z2793 126),Z6656,(R u126 Z2793 126),(R u126 Z2793 126)⟩⟩,⟨⟨Z247,Z3883,(R Z7691 u94 94),Z247⟩,⟨Z1247,Z5148,Z1247,Z1247⟩,⟨Z2144,(R Z6056 u92 92),Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6900,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z469,Z4348,(R (R Z7797 u40 40) u104 104),Z469⟩,⟨Z1447,(R Z5525 u106 106),Z1447,Z1447⟩,⟨Z2330,Z6244,Z2330,Z2330⟩,⟨(R u127 Z3255 127),(R (R Z7020 u40 40) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z694,Z4560,Z694,Z694⟩,⟨(R Z1763 u106 106),(R Z5656 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2533 113),(R Z6498 u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R Z7198 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3745,(R (R Z7575 u92 92) u116 116),(R u1 Z91 1)⟩,⟨Z1063,Z4862,Z1063,Z1063⟩,⟨Z1959,(R Z5843 u106 106),Z1959,Z1959⟩,⟨(R u127 Z2852 127),Z6722,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z298 u86 86),Z4016,(R Z7718 u94 94),(R Z298 u86 86)⟩,⟨Z1289,(R Z5174 u106 106),Z1289,Z1289⟩,⟨Z2191,Z6094,Z2191,Z2191⟩,⟨Z3094,Z6941,Z3094,Z3094⟩⟩,⟨⟨Z512,Z4414,(R (R Z7825 u40 40) u104 104),Z512⟩,⟨(R u22 Z1502 22),Z5546,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨Z2361,Z6311,Z2361,Z2361⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7048 u82 82),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4622 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,Z5713,Z1813,Z1813⟩,⟨(R u49 Z2550 49),(R (R Z6544 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3578,(R (R Z7243 u82 82) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3793,(R (R Z7635 u92 92) u94 94),(R (R Z162 u12 12) u20 20)⟩,⟨(R u22 Z1094 22),Z4899,(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨Z2016,Z5978,Z2016,Z2016⟩,⟨(R u113 Z2940 113),(R Z6834 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4136,Z7743,(R u79 Z346 79)⟩,⟨Z1305,(R Z5436 u106 106),Z1305,Z1305⟩,⟨Z2243,(R Z6158 u116 116),Z2243,Z2243⟩,⟨(R u127 (R u126 Z3154 126) 127),(R (R Z6979 u92 92) u116 116),(R u127 (R u126 Z3154 126) 127),(R u127 (R u126 Z3154 126) 127)⟩⟩,⟨⟨(R u76 Z604 76),Z4484,(R Z7852 u116 116),(R u76 Z604 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5569 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6410,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3327,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4660 u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1843 u40 40),Z5739,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2655,Z6584,Z2655,Z2655⟩,⟨Z3620,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,(R Z7279 u82 82),(R u1 Z4 1)⟩,⟨(R u79 Z757 79),Z4684,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5748,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z2671 u20 20),Z6600,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u76 Z172 76),Z3811,(R (R (R Z7640 u92 92) u94 94) u116 116),(R u76 Z172 76)⟩,⟨Z1129,Z5102,Z1129,Z1129⟩,⟨Z2029,Z5992,Z2029,Z2029⟩,⟨(R u113 Z2953 113),Z6843,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z375 u40 40),Z4146,(R (R Z7749 u40 40) u104 104),(R Z375 u40 40)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),(R Z5457 u106 106),(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨Z2250,(R Z6176 u82 82),Z2250,Z2250⟩,⟨(R u126 Z3208 126),(R Z6986 u94 94),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),Z4500,(R (R u76 Z614 76) u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨(R Z1630 u24 24),Z5577,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2454,(R (R Z6422 u40 40) u104 104),Z2454,Z2454⟩,⟨Z3357,(R (R Z7130 u40 40) u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3672,(R (R Z7381 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u79 Z793 79),Z4766,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1901,Z5774,Z1901,Z1901⟩,⟨Z2750,(R (R Z6640 u40 40) u104 104),Z2750,Z2750⟩⟩,⟨⟨(R u1 Z213 1),Z3860,(R (R (R Z7668 u40 40) u92 92) u104 104),(R u1 Z213 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5131 u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R Z2131 u106 106),Z6028,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 Z2998 126),Z6880,(R u126 Z2998 126),(R u126 Z2998 126)⟩⟩,⟨⟨(R u65 Z440 65),Z4320,Z7768,(R u65 Z440 65)⟩,⟨(R Z1389 u92 92),(R Z5492 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u76 Z2288 76),(R Z6210 u82 82),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u63 Z3238 63),Z7003,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4532,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1735,Z5621,Z1735,Z1735⟩,⟨(R u49 Z2515 49),(R (R (R Z6468 u40 40) u92 92) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3454,Z7159,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R (R Z7454 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u84 Z949 84),Z4828,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z1941,Z5809,Z1941,Z1941⟩,⟨(R u63 Z2811 63),Z6670,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z275,Z3980,(R (R (R Z7698 u40 40) u94 94) u104 104),Z275⟩,⟨Z1264,Z5154,Z1264,Z1264⟩,⟨Z2149,Z6068,Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R Z6911 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z483 u12 12),Z4364,(R (R Z7802 u40 40) u104 104),(R Z483 u12 12)⟩,⟨Z1470,Z5534,Z1470,Z1470⟩,⟨Z2344,(R (R Z6268 u40 40) u104 104),Z2344,Z2344⟩,⟨(R u127 Z3260 127),Z7026,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,Z4580,Z708,Z708⟩,⟨Z1788,Z5670,Z1788,Z1788⟩,⟨(R u113 Z2538 113),(R (R (R Z6508 u40 40) u94 94) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3525,(R (R (R Z7220 u40 40) u82 82) u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3760,(R Z7584 u94 94),(R u65 Z117 65)⟩,⟨(R Z1071 u86 86),Z4872,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1970,(R Z5850 u106 106),Z1970,Z1970⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6731 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z4026,(R Z7725 u94 94),(R u15 Z308 15)⟩,⟨Z1294,Z5188,Z1294,Z1294⟩,⟨Z2218,Z6108,Z2218,Z2218⟩,⟨(R (R Z3119 u92 92) u116 116),Z6961,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4440,(R (R (R Z7830 u40 40) u104 104) u116 116),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u22 Z1511 22),Z5553,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨Z2378,(R (R Z6323 u40 40) u104 104),Z2378,Z2378⟩,⟨(R u127 Z3297 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4634,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1820,Z5719,Z1820,Z1820⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6559 u116 116),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3591,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,(R Z7285 u82 82),(R u1 Z8 1)⟩,⟨(R u15 Z762 15),Z4700,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5755,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2706 49),(R Z6618 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u84 Z177 84),Z3828,(R (R (R Z7645 u40 40) u92 92) u104 104),(R u84 Z177 84)⟩,⟨(R u88 Z1156 88),Z5106,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2087,Z6000,Z2087,Z2087⟩,⟨Z2961,Z6851,Z2961,Z2961⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4156,(R (R Z7753 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),(R Z5466 u106 106),(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨Z2259,(R (R Z6188 u82 82) u92 92),Z2259,Z2259⟩,⟨(R u126 Z3215 126),(R Z6990 u94 94),(R u126 Z3215 126),(R u126 Z3215 126)⟩⟩,⟨⟨Z618,Z4513,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5584,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2478 u40 40),Z6432,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3394,Z7135,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3684,(R Z7424 u92 92),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4813,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1918,Z5784,Z1918,Z1918⟩,⟨(R u22 Z2769 22),(R (R Z6646 u40 40) u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z227 65),Z3864,(R (R (R Z7672 u40 40) u92 92) u104 104),(R u65 Z227 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5138,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2137,(R Z6036 u82 82),Z2137,Z2137⟩,⟨(R Z3015 u106 106),(R Z6889 u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z449 65),Z4328,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u65 Z449 65)⟩,⟨Z1395,Z5512,Z1395,Z1395⟩,⟨Z2312,(R Z6218 u82 82),Z2312,Z2312⟩,⟨(R u127 Z3248 127),Z7012,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,Z4540,Z671,Z671⟩,⟨Z1751,(R Z5635 u106 106),Z1751,Z1751⟩,⟨(R u113 Z2526 113),(R Z6480 u92 92),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3460,(R (R (R Z7181 u40 40) u82 82) u104 104),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R (R Z7473 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u84 Z953 84),Z4849,(R u84 Z953 84),(R u84 Z953 84)⟩,⟨(R Z1947 u40 40),Z5828,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u127 Z2834 127),Z6688,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z286,Z4000,(R Z7707 u94 94),Z286⟩,⟨Z1274,Z5159,Z1274,Z1274⟩,⟨Z2153,(R (R Z6075 u40 40) u104 104),Z2153,Z2153⟩,⟨Z3071,(R Z6916 u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u76 Z488 76),Z4384,Z7817,(R u76 Z488 76)⟩,⟨Z1492,Z5538,Z1492,Z1492⟩,⟨Z2349,Z6288,Z2349,Z2349⟩,⟨(R u63 Z3269 63),Z7032,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4594 u106 106),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1797,(R Z5689 u106 106),Z1797,Z1797⟩,⟨(R u49 Z2543 49),(R Z6528 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3538,(R (R Z7228 u82 82) u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7595,(R u65 Z128 65)⟩,⟨(R u22 Z1081 22),(R Z4883 u106 106),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z1974 u104 104),Z5954,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u88 Z2900 88),(R Z6759 u82 82),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z331 79),Z4036,Z7733,(R u79 Z331 79)⟩,⟨Z1298,Z5422,Z1298,Z1298⟩,⟨Z2235,(R Z6128 u94 94),Z2235,Z2235⟩,⟨(R (R Z3123 u92 92) u116 116),(R (R Z6971 u92 92) u94 94),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z555 79),Z4460,Z7836,(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5557,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u126 Z2388 126),Z6342,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3317,(R Z7108 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4644,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1827,Z5723,Z1827,Z1827⟩,⟨(R u49 Z2610 49),Z6568,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3613,(R Z7256 u82 82),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3654,(R (R Z7290 u82 82) u116 116),(R u1 Z18 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4716,(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1874,Z5759,Z1874,Z1874⟩,⟨(R u113 Z2731 113),Z6628,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3832,(R (R Z7649 u92 92) u116 116),(R u76 Z182 76)⟩,⟨(R u88 Z1162 88),Z5112,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2102,Z6006,Z2102,Z2102⟩,⟨Z2981,(R (R Z6865 u40 40) u104 104),Z2981,Z2981⟩⟩,⟨⟨(R Z401 u104 104),(R Z4164 u106 106),Z7758,(R Z401 u104 104)⟩,⟨Z1356,Z5471,Z1356,Z1356⟩,⟨Z2274,(R Z6196 u82 82),Z2274,Z2274⟩,⟨(R u126 (R Z3225 u94 94) 126),(R (R Z6994 u40 40) u104 104),(R u126 (R Z3225 u94 94) 126),(R u126 (R Z3225 u94 94) 126)⟩⟩,⟨⟨(R u15 Z630 15),Z4518,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5604,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2501 u104 104),(R (R Z6452 u92 92) u94 94),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3410,(R (R Z7145 u40 40) u104 104),Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3701,(R Z7439 u94 94),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4817,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z5797 u106 106),Z1923,Z1923⟩,⟨(R u126 Z2787 126),(R (R Z6651 u40 40) u104 104),(R u126 Z2787 126),(R u126 Z2787 126)⟩⟩,⟨⟨(R u65 Z238 65),Z3880,(R Z7684 u92 92),(R u65 Z238 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5144,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2141,Z6050,Z2141,Z2141⟩,⟨(R u63 Z3035 63),(R (R Z6894 u40 40) u104 104),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z459,Z4340,Z7786,Z459⟩,⟨(R (R Z1415 u12 12) u20 20),Z5521,(R (R Z1415 u12 12) u20 20),(R (R Z1415 u12 12) u20 20)⟩,⟨Z2327,(R Z6228 u82 82),Z2327,Z2327⟩,⟨(R u127 Z3252 127),(R (R Z7017 u40 40) u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z691,Z4554,Z691,Z691⟩,⟨(R Z1760 u106 106),Z5650,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2530 113),(R Z6490 u92 92),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3488,(R (R (R Z7195 u40 40) u82 82) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3738,Z7484,(R Z87 u82 82)⟩,⟨Z1023,Z4857,Z1023,Z1023⟩,⟨Z1956,(R Z5839 u106 106),Z1956,Z1956⟩,⟨(R u127 Z2847 127),Z6713,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z295,Z4008,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),Z295⟩,⟨Z1286,Z5163,Z1286,Z1286⟩,⟨Z2157,Z6088,Z2157,Z2157⟩,⟨Z3087,Z6936,Z3087,Z3087⟩⟩,⟨⟨(R u76 Z499 76),Z4401,(R (R Z7822 u40 40) u104 104),(R u76 Z499 76)⟩,⟨(R Z1497 u94 94),Z5543,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2355,(R Z6306 u94 94),Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R Z7038 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4608,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1809,(R Z5710 u106 106),Z1809,Z1809⟩,⟨(R u49 Z2547 49),Z6539,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3561,(R (R Z7236 u82 82) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z141,Z3771,(R (R (R Z7615 u40 40) u104 104) u116 116),Z141⟩,⟨(R u22 Z1085 22),(R Z4887 u106 106),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R Z2001 u40 40),(R Z5964 u82 82),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R Z6824 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4044,Z7737,(R u79 Z341 79)⟩,⟨Z1302,Z5427,Z1302,Z1302⟩,⟨Z2240,(R (R Z6142 u40 40) u104 104),Z2240,Z2240⟩,⟨(R u127 (R u126 Z3151 126) 127),(R Z6976 u92 92),(R u127 (R u126 Z3151 126) 127),(R u127 (R u126 Z3151 126) 127)⟩⟩,⟨⟨(R u76 Z595 76),Z4478,(R Z7841 u116 116),(R u76 Z595 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5566 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6404 u92 92),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3324,(R (R Z7115 u92 92) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),(R Z4657 u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,(R Z5734 u106 106),Z1834,Z1834⟩,⟨(R u113 Z2635 113),(R (R Z6576 u40 40) u104 104),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3617,(R Z7263 u82 82),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3665,(R (R (R Z7346 u40 40) u94 94) u104 104),(R u65 Z22 65)⟩,⟨(R u79 (R u76 Z789 76) 79),Z4758,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1896,(R Z5769 u106 106),Z1896,Z1896⟩,⟨(R u113 Z2739 113),(R (R Z6634 u40 40) u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u84 Z186 84),Z3847,(R Z7655 u92 92),(R u84 Z186 84)⟩,⟨Z1171,(R Z5120 u106 106),Z1171,Z1171⟩,⟨Z2108,(R Z6019 u116 116),Z2108,Z2108⟩,⟨(R Z2990 u62 62),Z6869,(R Z2990 u62 62),(R Z2990 u62 62)⟩⟩,⟨⟨(R u1 Z426 1),Z4174,(R Z7763 u116 116),(R u1 Z426 1)⟩,⟨Z1381,(R Z5488 u106 106),Z1381,Z1381⟩,⟨(R u76 Z2278 76),(R Z6204 u82 82),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u126 (R Z3229 u94 94) 126),(R Z6998 u116 116),(R u126 (R Z3229 u94 94) 126),(R u126 (R Z3229 u94 94) 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4524,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1712,Z5613,Z1712,Z1712⟩,⟨(R Z2505 u104 104),(R Z6460 u92 92),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3418,(R (R Z7154 u40 40) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R Z7443 u94 94),(R u1 Z40 1)⟩,⟨(R Z939 u20 20),Z4822,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1931,Z5802,Z1931,Z1931⟩,⟨(R u126 Z2796 126),Z6660,(R u126 Z2796 126),(R u126 Z2796 126)⟩⟩,⟨⟨(R u22 Z261 22),Z3884,(R Z7692 u94 94),(R u22 Z261 22)⟩,⟨Z1254,Z5149,Z1254,Z1254⟩,⟨Z2145,(R Z6058 u94 94),Z2145,Z2145⟩,⟨(R u127 Z3050 127),(R Z6904 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z477,Z4352,(R (R Z7798 u40 40) u104 104),Z477⟩,⟨Z1452,Z5528,Z1452,Z1452⟩,⟨Z2338,(R Z6248 u92 92),Z2338,Z2338⟩,⟨(R u127 Z3256 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z695,(R Z4564 u106 106),Z695,Z695⟩,⟨Z1765,Z5658,Z1765,Z1765⟩,⟨(R u113 Z2534 113),(R Z6500 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R (R Z7199 u82 82) u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3746,(R Z7576 u92 92),(R u1 Z92 1)⟩,⟨Z1064,Z4864,Z1064,Z1064⟩,⟨Z1960,(R Z5844 u106 106),Z1960,Z1960⟩,⟨Z2855,Z6723,Z2855,Z2855⟩⟩,⟨⟨(R Z299 u86 86),Z4018,(R Z7719 u94 94),(R Z299 u86 86)⟩,⟨Z1290,(R Z5175 u106 106),Z1290,Z1290⟩,⟨Z2210,Z6096,Z2210,Z2210⟩,⟨Z3096,Z6942,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z525 15),Z4416,(R (R Z7826 u40 40) u104 104),(R u15 Z525 15)⟩,⟨Z1503,Z5547,Z1503,Z1503⟩,⟨Z2363,Z6314,Z2363,Z2363⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7051 u82 82),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4624 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,Z5714,Z1814,Z1814⟩,⟨(R u49 Z2551 49),Z6547,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3581,(R (R Z7244 u82 82) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3794,(R (R (R (R Z7636 u40 40) u92 92) u94 94) u104 104),(R Z164 u20 20)⟩,⟨(R u22 Z1095 22),Z5088,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2024 u104 104),Z5980,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6836 u94 94) u116 116),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,Z4138,Z7744,Z349⟩,⟨Z1306,Z5441,Z1306,Z1306⟩,⟨Z2244,Z6162,Z2244,Z2244⟩,⟨(R u127 Z3162 127),(R Z6980 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z606 76),(R Z4488 u106 106),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1606,(R Z5570 u106 106),Z1606,Z1606⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6411,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3335,(R Z7123 u94 94),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z752 79),(R Z4664 u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1846,Z5741,Z1846,Z1846⟩,⟨Z2658,Z6588,Z2658,Z2658⟩,⟨Z3632,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,(R Z7282 u82 82),(R u1 Z5 1)⟩,⟨Z758,Z4688,Z758,Z758⟩,⟨(R Z1866 u104 104),Z5750,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2672 u20 20),(R (R Z6603 u40 40) u104 104),(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨(R u84 Z173 84),Z3813,(R (R Z7642 u92 92) u94 94),(R u84 Z173 84)⟩,⟨(R Z1150 u24 24),Z5103,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2083,Z5994,Z2083,Z2083⟩,⟨(R u113 Z2955 113),Z6844,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4148,(R (R Z7750 u40 40) u104 104),(R (R Z376 u24 24) u40 40)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5462,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨Z2253,(R Z6182 u82 82),Z2253,Z2253⟩,⟨(R u126 Z3209 126),(R Z6987 u94 94),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4502,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R Z1631 u24 24),Z5579,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R Z2475 u40 40),(R (R Z6423 u40 40) u104 104),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3359,Z7131,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,(R Z7411 u92 92),(R u65 Z27 65)⟩,⟨(R u79 Z794 79),Z4799,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1905,Z5775,Z1905,Z1905⟩,⟨Z2753,(R (R (R Z6642 u40 40) u104 104) u116 116),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z221 65),Z3861,(R (R (R Z7669 u40 40) u92 92) u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1216 88),Z5134,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2133 u106 106),Z6030,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u126 Z3002 126),(R Z6881 u116 116),(R u126 Z3002 126),(R u126 Z3002 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4322,(R (R Z7776 u40 40) u104 104),(R u65 Z441 65)⟩,⟨(R Z1390 u92 92),Z5509,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2289 u106 106),(R Z6212 u82 82),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u63 Z3241 63),Z7004,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4534,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1736,Z5623,Z1736,Z1736⟩,⟨(R u49 Z2518 49),(R Z6472 u92 92),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,Z7162,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3721,(R (R Z7468 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u84 Z950 84),(R Z4831 u106 106),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1942,Z5812,Z1942,Z1942⟩,⟨(R u63 Z2814 63),Z6672,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z277,Z3990,(R Z7700 u94 94),Z277⟩,⟨Z1265,Z5155,Z1265,Z1265⟩,⟨Z2150,Z6070,Z2150,Z2150⟩,⟨(R u127 Z3062 127),(R Z6912 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z484,Z4374,Z7804,Z484⟩,⟨Z1471,(R Z5535 u106 106),Z1471,Z1471⟩,⟨Z2345,Z6272,Z2345,Z2345⟩,⟨(R u127 Z3261 127),(R Z7028 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z710,Z4584,Z710,Z710⟩,⟨Z1789,(R Z5673 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2540 113),(R Z6512 u94 94),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,(R Z7222 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3761,(R Z7587 u94 94),(R u65 Z118 65)⟩,⟨(R Z1072 u86 86),Z4874,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z1971 u104 104),Z5853,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6741 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z4028,(R Z7726 u94 94),(R u15 Z309 15)⟩,⟨Z1295,Z5418,Z1295,Z1295⟩,⟨Z2219,Z6110,Z2219,Z2219⟩,⟨(R Z3120 u92 92),Z6963,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4444 u106 106),(R (R (R Z7831 u40 40) u104 104) u116 116),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1512,Z5554,Z1512,Z1512⟩,⟨(R u126 Z2382 126),Z6328,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u127 Z3298 127),Z7102,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4636,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1821,Z5720,Z1821,Z1821⟩,⟨Z2594,Z6562,Z2594,Z2594⟩,⟨Z3594,(R Z7251 u82 82),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7286 u82 82),(R u1 Z9 1)⟩,⟨(R u15 Z766 15),Z4704,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5756,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u49 Z2707 49),Z6622,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u76 Z178 76),Z3829,(R Z7646 u92 92),(R u76 Z178 76)⟩,⟨(R u88 Z1158 88),Z5107,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2089,(R (R Z6002 u40 40) u104 104),Z2089,Z2089⟩,⟨Z2965,(R (R Z6856 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),Z4158,Z7754,(R u88 Z382 88)⟩,⟨Z1341,Z5467,Z1341,Z1341⟩,⟨Z2263,(R (R Z6190 u82 82) u94 94),Z2263,Z2263⟩,⟨(R u126 Z3217 126),(R Z6991 u94 94),(R u126 Z3217 126),(R u126 Z3217 126)⟩⟩,⟨⟨(R u15 Z620 15),Z4515,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5598,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2479 u40 40),Z6442,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3395,Z7136,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,(R (R (R Z7427 u40 40) u92 92) u104 104),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4814,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1919,Z5786,Z1919,Z1919⟩,⟨(R Z2774 u62 62),(R (R Z6647 u40 40) u104 104),(R Z2774 u62 62),(R Z2774 u62 62)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R Z7674 u92 92),(R u65 Z232 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),Z5139,(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2138,Z6040,Z2138,Z2138⟩,⟨Z3018,(R Z6890 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z450 65),Z4332,(R (R Z7780 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1398,(R Z5514 u106 106),Z1398,Z1398⟩,⟨Z2318,(R Z6220 u82 82),Z2318,Z2318⟩,⟨(R u127 Z3249 127),Z7014,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z688,Z4542,Z688,Z688⟩,⟨Z1754,(R Z5636 u106 106),Z1754,Z1754⟩,⟨(R u113 Z2527 113),(R (R Z6482 u92 92) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,(R (R Z7190 u82 82) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,Z7475,(R u65 Z66 65)⟩,⟨Z969,Z4850,Z969,Z969⟩,⟨(R Z1948 u40 40),Z5829,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2837 127),(R Z6702 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z288,Z4002,(R (R (R Z7712 u40 40) u94 94) u104 104),Z288⟩,⟨Z1282,Z5160,Z1282,Z1282⟩,⟨Z2154,(R (R Z6076 u40 40) u104 104),Z2154,Z2154⟩,⟨Z3080,(R (R Z6925 u40 40) u104 104),Z3080,Z3080⟩⟩,⟨⟨Z491,Z4388,(R (R Z7819 u40 40) u104 104),Z491⟩,⟨(R Z1494 u94 94),Z5539,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2350,Z6292,Z2350,Z2350⟩,⟨(R u63 Z3270 63),(R Z7034 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z719,(R Z4596 u106 106),Z719,Z719⟩,⟨Z1798,(R Z5690 u106 106),Z1798,Z1798⟩,⟨(R u49 Z2544 49),(R Z6532 u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3540,(R (R (R (R Z7231 u40 40) u82 82) u92 92) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R (R Z7598 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u22 Z1082 22),(R Z4884 u106 106),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z1975,Z5956,Z1975,Z1975⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6786 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4038,(R (R Z7734 u40 40) u104 104),(R u79 Z334 79)⟩,⟨Z1299,Z5423,Z1299,Z1299⟩,⟨Z2236,Z6132,Z2236,Z2236⟩,⟨Z3124,(R Z6972 u92 92),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4470,(R Z7837 u116 116),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5559 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u126 Z2390 126),Z6344,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3318,(R (R (R Z7111 u40 40) u92 92) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R Z4652 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1828,(R Z5725 u106 106),Z1828,Z1828⟩,⟨(R u113 Z2632 113),Z6572,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3614,(R Z7257 u82 82),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3656,(R (R Z7291 u82 82) u116 116),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),Z4724,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1887,Z5765,Z1887,Z1887⟩,⟨(R u113 Z2732 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u84 Z183 84),Z3837,(R Z7651 u92 92),(R u84 Z183 84)⟩,⟨(R u88 Z1165 88),Z5113,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2104,Z6008,Z2104,Z2104⟩,⟨(R Z2987 u62 62),(R (R (R Z6866 u40 40) u104 104) u116 116),(R Z2987 u62 62),(R Z2987 u62 62)⟩⟩,⟨⟨Z406,Z4168,Z7759,Z406⟩,⟨Z1364,(R Z5474 u106 106),Z1364,Z1364⟩,⟨(R u76 Z2275 76),(R Z6198 u82 82),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R u126 (R Z3226 u94 94) 126),Z6995,(R u126 (R Z3226 u94 94) 126),(R u126 (R Z3226 u94 94) 126)⟩⟩,⟨⟨(R u15 Z634 15),Z4519,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5605,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2502 u104 104),(R Z6454 u92 92),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3412,Z7150,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3703,(R Z7440 u94 94),(R u1 Z37 1)⟩,⟨(R u22 Z882 22),Z4818,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1924,(R Z5798 u106 106),Z1924,Z1924⟩,⟨(R u126 Z2790 126),(R (R Z6652 u40 40) u104 104),(R u126 Z2790 126),(R u126 Z2790 126)⟩⟩,⟨⟨(R u65 Z239 65),Z3881,(R Z7688 u94 94),(R u65 Z239 65)⟩,⟨Z1235,Z5145,Z1235,Z1235⟩,⟨Z2142,Z6052,Z2142,Z2142⟩,⟨(R u63 Z3037 63),Z6895,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z465,(R Z4342 u106 106),(R Z7788 u116 116),Z465⟩,⟨(R (R Z1418 u12 12) u20 20),Z5522,(R (R Z1418 u12 12) u20 20),(R (R Z1418 u12 12) u20 20)⟩,⟨Z2328,(R Z6230 u82 82),Z2328,Z2328⟩,⟨(R u127 Z3253 127),(R (R Z7018 u40 40) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z692,Z4556,Z692,Z692⟩,⟨Z1761,Z5653,Z1761,Z1761⟩,⟨(R u113 Z2531 113),(R Z6492 u92 92),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3489,(R Z7196 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3739,(R (R Z7567 u92 92) u94 94),Z88⟩,⟨(R u22 Z1025 22),Z4859,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1957,(R Z5840 u106 106),Z1957,Z1957⟩,⟨(R u127 Z2849 127),(R Z6714 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z296 u86 86),Z4012,(R (R (R Z7716 u40 40) u94 94) u104 104),(R Z296 u86 86)⟩,⟨Z1287,(R Z5165 u106 106),Z1287,Z1287⟩,⟨Z2159,(R Z6090 u116 116),Z2159,Z2159⟩,⟨Z3091,(R (R Z6939 u40 40) u104 104),Z3091,Z3091⟩⟩,⟨⟨Z502,Z4404,(R (R Z7823 u40 40) u104 104),Z502⟩,⟨Z1499,(R Z5544 u106 106),Z1499,Z1499⟩,⟨Z2357,(R Z6308 u94 94),Z2357,Z2357⟩,⟨(R u63 Z3274 63),(R (R Z7041 u82 82) u92 92),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4612,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1810,Z5711,Z1810,Z1810⟩,⟨(R u49 Z2548 49),(R (R Z6542 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3574,(R (R Z7237 u82 82) u92 92),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z148,Z3773,(R (R Z7617 u40 40) u104 104),Z148⟩,⟨(R u22 Z1086 22),Z4890,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2002 u40 40),Z5968,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2932 49),(R Z6829 u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),Z4130,(R (R Z7741 u40 40) u104 104),(R u79 Z343 79)⟩,⟨Z1303,Z5429,Z1303,Z1303⟩,⟨Z2241,(R (R Z6143 u40 40) u104 104),Z2241,Z2241⟩,⟨(R u127 (R u126 Z3152 126) 127),(R Z6977 u92 92),(R u127 (R u126 Z3152 126) 127),(R u127 (R u126 Z3152 126) 127)⟩⟩,⟨⟨(R u76 Z600 76),Z4480,Z7845,(R u76 Z600 76)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5567 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6406 u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3325,(R Z7116 u92 92),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4658 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1838,(R Z5735 u106 106),Z1838,Z1838⟩,⟨(R u113 Z2636 113),Z6578,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3618,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R (R Z7355 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4759,(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1897,(R Z5770 u106 106),Z1897,Z1897⟩,⟨(R u113 Z2743 113),(R (R Z6635 u40 40) u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),Z3848,(R (R Z7657 u92 92) u116 116),(R u84 (R u76 Z187 76) 84)⟩,⟨Z1181,Z5127,Z1181,Z1181⟩,⟨Z2109,Z6022,Z2109,Z2109⟩,⟨(R Z2991 u62 62),Z6870,(R Z2991 u62 62),(R Z2991 u62 62)⟩⟩,⟨⟨Z429,Z4176,Z7764,Z429⟩,⟨Z1382,(R Z5489 u106 106),Z1382,Z1382⟩,⟨Z2285,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2285,Z2285⟩,⟨(R u63 Z3232 63),Z6999,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4525 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1723,Z5615,Z1723,Z1723⟩,⟨(R u49 Z2509 49),(R Z6464 u92 92),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R (R (R Z7155 u40 40) u104 104) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3713,(R (R Z7446 u40 40) u104 104),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z4823,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1932,Z5803,Z1932,Z1932⟩,⟨(R Z2802 u86 86),(R Z6662 u116 116),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z262,Z3885,(R Z7693 u94 94),Z262⟩,⟨Z1259,(R Z5150 u106 106),Z1259,Z1259⟩,⟨Z2146,(R Z6060 u94 94),Z2146,Z2146⟩,⟨(R u127 Z3051 127),(R (R Z6905 u82 82) u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z478,Z4354,(R (R Z7799 u40 40) u104 104),Z478⟩,⟨Z1464,Z5530,Z1464,Z1464⟩,⟨Z2339,Z6256,Z2339,Z2339⟩,⟨(R u127 Z3257 127),Z7022,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z702,Z4568,Z702,Z702⟩,⟨Z1770,Z5659,Z1770,Z1770⟩,⟨(R u113 Z2535 113),(R Z6504 u94 94),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7201 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3756,(R Z7577 u92 92),(R u1 Z104 1)⟩,⟨Z1065,Z4865,Z1065,Z1065⟩,⟨Z1967,(R Z5845 u106 106),Z1967,Z1967⟩,⟨Z2859,(R (R Z6724 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z300,Z4020,(R Z7722 u94 94),Z300⟩,⟨Z1291,(R Z5176 u106 106),Z1291,Z1291⟩,⟨Z2212,Z6100,Z2212,Z2212⟩,⟨Z3100,(R Z6943 u116 116),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z531 15),Z4428,(R (R (R Z7827 u40 40) u104 104) u116 116),(R u15 Z531 15)⟩,⟨(R u22 Z1505 22),Z5548,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2366,Z6318,Z2366,Z2366⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7075 u40 40) u104 104),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4628,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,Z5715,Z1815,Z1815⟩,⟨(R u113 Z2572 113),Z6548,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3582,(R (R (R Z7245 u82 82) u94 94) u116 116),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3799,(R (R Z7637 u92 92) u94 94),(R (R Z165 u12 12) u20 20)⟩,⟨(R u22 Z1096 22),Z5092,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2025 u104 104),(R Z5982 u92 92),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),Z6839,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,Z4140,Z7746,Z353⟩,⟨Z1307,(R Z5447 u106 106),Z1307,Z1307⟩,⟨Z2245,Z6168,Z2245,Z2245⟩,⟨(R u127 Z3163 127),(R Z6981 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4492,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1627 u24 24),Z5572,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6412,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3341,(R Z7127 u94 94),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z753 79),(R Z4668 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1848,Z5743,Z1848,Z1848⟩,⟨Z2664,(R Z6590 u116 116),Z2664,Z2664⟩,⟨Z3633,(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z7283 u82 82),(R u1 Z6 1)⟩,⟨(R u15 Z760 15),Z4694,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5753,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2673 u20 20),(R (R Z6604 u40 40) u104 104),(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u84 (R u76 Z175 76) 84),Z3823,(R Z7643 u92 92),(R u84 (R u76 Z175 76) 84)⟩,⟨(R Z1153 u24 24),Z5104,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2084,Z5996,Z2084,Z2084⟩,⟨(R u113 Z2956 113),Z6847,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4152,(R (R (R Z7751 u40 40) u104 104) u116 116),(R (R Z377 u24 24) u40 40)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5464,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2254,(R Z6184 u82 82),Z2254,Z2254⟩,⟨(R u126 Z3211 126),(R Z6988 u94 94),(R u126 Z3211 126),(R u126 Z3211 126)⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),Z4504,(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R (R Z1655 u92 92) u94 94),Z5581,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨(R Z2476 u40 40),(R (R Z6424 u40 40) u104 104),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3392,Z7132,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3680,(R Z7412 u94 94),(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4803,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1906,Z5777,Z1906,Z1906⟩,⟨Z2756,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z225 65),Z3862,(R (R (R (R Z7670 u40 40) u92 92) u104 104) u116 116),(R u65 Z225 65)⟩,⟨(R u88 Z1217 88),Z5135,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2134 u106 106),Z6032,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u126 Z3004 126),(R Z6884 u82 82),(R u126 Z3004 126),(R u126 Z3004 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4324,(R (R Z7777 u40 40) u104 104),(R u65 Z446 65)⟩,⟨(R Z1392 u92 92),Z5510,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2295,(R Z6214 u82 82),Z2295,Z2295⟩,⟨(R u63 Z3244 63),(R Z7006 u116 116),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4536,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1737,(R Z5633 u106 106),Z1737,Z1737⟩,⟨(R u49 Z2524 49),(R Z6474 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z7163,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,(R (R (R Z7471 u40 40) u104 104) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z951 84),Z4836,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1943,(R Z5818 u106 106),Z1943,Z1943⟩,⟨(R u63 Z2815 63),(R Z6678 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z282,Z3992,(R (R Z7702 u94 94) u116 116),Z282⟩,⟨Z1268,Z5157,Z1268,Z1268⟩,⟨Z2151,Z6072,Z2151,Z2151⟩,⟨(R u127 Z3063 127),(R Z6913 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z485 u12 12),Z4376,Z7813,(R Z485 u12 12)⟩,⟨Z1490,Z5536,Z1490,Z1490⟩,⟨Z2347,Z6276,Z2347,Z2347⟩,⟨(R u127 Z3263 127),Z7029,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,Z4590,Z712,Z712⟩,⟨Z1791,Z5675,Z1791,Z1791⟩,⟨Z2541,(R Z6520 u94 94),Z2541,Z2541⟩,⟨Z3531,(R Z7226 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R (R Z7590 u40 40) u104 104),(R u65 Z126 65)⟩,⟨(R Z1074 u86 86),Z4878,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z1972 u104 104),Z5858,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6754 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z320 15),Z4032,(R Z7728 u94 94),(R u15 Z320 15)⟩,⟨Z1296,Z5420,Z1296,Z1296⟩,⟨Z2223,Z6118,Z2223,Z2223⟩,⟨(R (R Z3121 u92 92) u116 116),(R (R Z6964 u40 40) u104 104),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4452,(R (R Z7832 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R u22 Z1514 22),Z5555,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨Z2383,Z6334,Z2383,Z2383⟩,⟨(R u127 Z3299 127),Z7106,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4638,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1822,Z5721,Z1822,Z1822⟩,⟨(R u49 Z2597 49),Z6564,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,(R Z7252 u82 82),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3649,(R Z7288 u82 82),(R u1 Z10 1)⟩,⟨(R u15 Z767 15),Z4710,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,Z5757,Z1871,Z1871⟩,⟨(R u49 Z2719 49),Z6624,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u84 Z179 84),Z3830,(R Z7647 u92 92),(R u84 Z179 84)⟩,⟨(R u88 Z1159 88),(R Z5108 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2090,(R (R Z6003 u40 40) u104 104),Z2090,Z2090⟩,⟨Z2968,(R (R Z6863 u40 40) u104 104),Z2968,Z2968⟩⟩,⟨⟨(R u88 Z391 88),Z4160,Z7755,(R u88 Z391 88)⟩,⟨Z1343,Z5469,Z1343,Z1343⟩,⟨(R Z2264 u12 12),(R (R Z6192 u82 82) u94 94),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u126 Z3220 126),Z6992,(R u126 Z3220 126),(R u126 Z3220 126)⟩⟩,⟨⟨(R u15 Z621 15),Z4516,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5599,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2492,Z6448,Z2492,Z2492⟩,⟨Z3397,(R (R Z7138 u40 40) u104 104),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R Z7432 u92 92),(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4815,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,(R Z5789 u106 106),Z1920,Z1920⟩,⟨(R u126 Z2781 126),(R (R Z6648 u40 40) u104 104),(R u126 Z2781 126),(R u126 Z2781 126)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R Z7677 u92 92),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5141 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2139,Z6042,Z2139,Z2139⟩,⟨(R u63 Z3024 63),Z6891,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4334,(R (R Z7781 u40 40) u104 104),(R u65 Z452 65)⟩,⟨Z1401,Z5517,Z1401,Z1401⟩,⟨Z2319,(R (R Z6222 u82 82) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3250 127),Z7015,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z689,Z4544,Z689,Z689⟩,⟨Z1757,Z5641,Z1757,Z1757⟩,⟨(R u113 Z2528 113),(R Z6486 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R (R Z7191 u82 82) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7479,(R u65 Z68 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z4852 u106 106),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z1950 u40 40),Z5832,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z2840 127),(R Z6706 u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z291,Z4004,(R (R (R Z7713 u40 40) u94 94) u104 104),Z291⟩,⟨Z1283,Z5161,Z1283,Z1283⟩,⟨Z2155,Z6080,Z2155,Z2155⟩,⟨Z3085,(R Z6934 u92 92),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z496 76),Z4392,(R (R (R Z7820 u40 40) u104 104) u116 116),(R u76 Z496 76)⟩,⟨(R Z1495 u94 94),Z5540,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2352,Z6298,Z2352,Z2352⟩,⟨(R u63 Z3271 63),(R Z7035 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4600,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1799,Z5708,Z1799,Z1799⟩,⟨(R u49 Z2545 49),Z6534,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3542,(R (R Z7233 u82 82) u92 92),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R (R Z7612 u40 40) u104 104),(R u65 Z130 65)⟩,⟨(R u22 Z1083 22),(R Z4885 u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R Z1976 u104 104),Z5958,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2912,Z6813,Z2912,Z2912⟩⟩,⟨⟨(R u79 Z335 79),Z4040,Z7735,(R u79 Z335 79)⟩,⟨Z1300,(R Z5424 u106 106),Z1300,Z1300⟩,⟨Z2237,Z6134,Z2237,Z2237⟩,⟨(R u63 Z3137 63),(R Z6974 u92 92),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4472,Z7838,(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5562,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u126 Z2394 126),Z6346,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,(R Z7112 u92 92),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z746 79),(R Z4654 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1832,(R Z5732 u106 106),Z1832,Z1832⟩,⟨(R u113 Z2633 113),(R (R Z6574 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3615,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3661,(R Z7292 u82 82),(R u65 Z20 65)⟩,⟨(R u79 Z787 79),Z4754,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1892,Z5766,Z1892,Z1892⟩,⟨(R u113 Z2733 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),Z3842,(R (R (R Z7653 u40 40) u92 92) u104 104),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1167,Z5117,Z1167,Z1167⟩,⟨Z2105,Z6010,Z2105,Z2105⟩,⟨(R Z2988 u62 62),(R (R Z6867 u40 40) u104 104),(R Z2988 u62 62),(R Z2988 u62 62)⟩⟩,⟨⟨(R u1 Z414 1),Z4170,(R Z7760 u116 116),(R u1 Z414 1)⟩,⟨Z1366,Z5476,Z1366,Z1366⟩,⟨Z2276,(R Z6200 u82 82),Z2276,Z2276⟩,⟨(R u126 (R Z3227 u94 94) 126),Z6996,(R u126 (R Z3227 u94 94) 126),(R u126 (R Z3227 u94 94) 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4520,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5608,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2503,(R Z6456 u92 92),Z2503,Z2503⟩,⟨Z3413,(R (R Z7152 u40 40) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3704,(R (R Z7441 u94 94) u116 116),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R Z4819 u106 106),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1929,(R Z5799 u106 106),Z1929,Z1929⟩,⟨Z2791,Z6654,Z2791,Z2791⟩⟩,⟨⟨Z244,Z3882,(R (R (R Z7690 u40 40) u94 94) u104 104),Z244⟩,⟨Z1236,Z5146,Z1236,Z1236⟩,⟨Z2143,(R Z6054 u92 92),Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6899,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z466,(R Z4344 u106 106),(R Z7794 u116 116),Z466⟩,⟨(R (R Z1420 u12 12) u20 20),Z5523,(R (R Z1420 u12 12) u20 20),(R (R Z1420 u12 12) u20 20)⟩,⟨Z2329,(R Z6232 u82 82),Z2329,Z2329⟩,⟨(R u127 Z3254 127),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z693,Z4558,Z693,Z693⟩,⟨(R Z1762 u106 106),Z5654,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2532 113),(R Z6494 u94 94),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R Z7197 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3741,(R (R (R Z7571 u40 40) u92 92) u104 104),(R u1 Z89 1)⟩,⟨Z1049,Z4860,Z1049,Z1049⟩,⟨Z1958,(R Z5841 u106 106),Z1958,Z1958⟩,⟨(R u127 Z2850 127),Z6721,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z297 u86 86),Z4014,(R (R (R Z7717 u40 40) u94 94) u104 104),(R Z297 u86 86)⟩,⟨Z1288,(R Z5173 u106 106),Z1288,Z1288⟩,⟨Z2189,(R Z6092 u116 116),Z2189,Z2189⟩,⟨Z3092,Z6940,Z3092,Z3092⟩⟩,⟨⟨(R Z510 u106 106),Z4412,(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z510 u106 106)⟩,⟨Z1501,Z5545,Z1501,Z1501⟩,⟨Z2359,Z6310,Z2359,Z2359⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4616,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,Z5712,Z1812,Z1812⟩,⟨(R u49 Z2549 49),(R (R Z6543 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3575,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z154,Z3774,(R (R Z7633 u92 92) u94 94),Z154⟩,⟨(R u22 Z1093 22),Z4892,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2015,Z5970,Z2015,Z2015⟩,⟨Z2935,(R (R (R Z6832 u40 40) u94 94) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u79 Z344 79),Z4132,Z7742,(R u79 Z344 79)⟩,⟨Z1304,Z5432,Z1304,Z1304⟩,⟨Z2242,(R (R Z6144 u40 40) u104 104),Z2242,Z2242⟩,⟨(R u127 (R u126 Z3153 126) 127),(R Z6978 u92 92),(R u127 (R u126 Z3153 126) 127),(R u127 (R u126 Z3153 126) 127)⟩⟩,⟨⟨(R u76 Z602 76),Z4482,(R Z7850 u116 116),(R u76 Z602 76)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5568 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6408 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3326,(R Z7117 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),(R Z4659 u106 106),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1839 u40 40),(R Z5736 u106 106),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R Z2645 u116 116),Z6580,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3619,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R (R Z7363 u40 40) u104 104),(R u65 Z24 65)⟩,⟨(R u79 (R u76 Z791 76) 79),(R Z4761 u106 106),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1899,(R Z5771 u106 106),Z1899,Z1899⟩,⟨(R u113 Z2744 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3849,(R Z7663 u92 92),(R u1 Z200 1)⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5128,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2121,Z6024,Z2121,Z2121⟩,⟨(R u126 Z2992 126),Z6873,(R u126 Z2992 126),(R u126 Z2992 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4180,Z7765,(R u65 Z434 65)⟩,⟨Z1383,(R Z5490 u106 106),Z1383,Z1383⟩,⟨(R u76 Z2286 76),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u63 Z3234 63),Z7000,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4526 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1733,(R Z5618 u106 106),Z1733,Z1733⟩,⟨(R u49 Z2511 49),(R (R (R Z6466 u40 40) u92 92) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3451,(R (R Z7156 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7448,(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4824,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1933,Z5805,Z1933,Z1933⟩,⟨Z2806,Z6666,Z2806,Z2806⟩⟩,⟨⟨(R u22 Z263 22),Z3930,(R (R Z7694 u94 94) u116 116),(R u22 Z263 22)⟩,⟨Z1260,Z5151,Z1260,Z1260⟩,⟨Z2147,Z6064,Z2147,Z2147⟩,⟨(R u127 Z3056 127),(R Z6907 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z480 u12 12),Z4356,(R (R (R Z7800 u40 40) u104 104) u116 116),(R Z480 u12 12)⟩,⟨Z1465,Z5532,Z1465,Z1465⟩,⟨Z2342,Z6264,Z2342,Z2342⟩,⟨(R u127 Z3258 127),Z7023,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z704,Z4572,Z704,Z704⟩,⟨Z1786,Z5660,Z1786,Z1786⟩,⟨(R u113 Z2536 113),(R (R (R Z6506 u40 40) u94 94) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R (R Z7215 u82 82) u92 92),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3758,(R (R (R Z7581 u40 40) u94 94) u104 104),(R u65 Z115 65)⟩,⟨Z1069,Z4866,Z1069,Z1069⟩,⟨Z1968,(R Z5847 u106 106),Z1968,Z1968⟩,⟨(R Z2880 u40 40),(R Z6728 u116 116),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4022 u106 106),(R Z7723 u94 94),(R u15 Z302 15)⟩,⟨Z1292,Z5183,Z1292,Z1292⟩,⟨Z2214,(R Z6102 u82 82),Z2214,Z2214⟩,⟨Z3109,Z6945,Z3109,Z3109⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4432,(R (R Z7828 u40 40) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1506,Z5549,Z1506,Z1506⟩,⟨(R Z2373 u62 62),Z6320,(R Z2373 u62 62),(R Z2373 u62 62)⟩,⟨(R u127 Z3295 127),Z7080,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4630,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,Z5717,Z1817,Z1817⟩,⟨(R u113 Z2573 113),Z6552,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3585,(R (R Z7246 u82 82) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3800,(R (R Z7638 u92 92) u94 94),(R (R Z166 u12 12) u20 20)⟩,⟨(R (R u22 Z1099 22) u24 24),Z5093,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R Z2027 u104 104),(R Z5984 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z354,Z4142,Z7747,Z354⟩,⟨Z1308,Z5454,Z1308,Z1308⟩,⟨Z2247,(R Z6172 u82 82),Z2247,Z2247⟩,⟨(R u127 Z3164 127),(R Z6982 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R (R u76 Z612 76) u92 92),Z4496,(R (R u76 Z612 76) u92 92),(R (R u76 Z612 76) u92 92)⟩,⟨(R Z1628 u24 24),Z5573,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6414,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3351,Z7128,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),Z4676,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1853,Z5745,Z1853,Z1853⟩,⟨(R Z2669 u20 20),Z6596,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3635,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34413 ok34413)
