import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s36833 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359035) (lf 5460866824533992112136) (lf 57349)) (node (lf 1319055) (lf 1008908582051905594) (lf 7453313359374526644262) (lf 1319055)) (node (lf 15369576645) (lf 810733703155580956) (lf 15369576645) (lf 15369576645)) (node (lf 16577781927) (lf 123152819290188) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499207) (lf 3473761) (lf 8560181037701221892104) (lf 110510650499207)) (node (lf 10920940896786378424328) (lf 136352529088632) (lf 9003056040948131495986) (lf 10920940896786378424328)) (node (lf 51132458688525) (lf 98964368425000) (lf 51132458688525) (lf 51132458688525)) (node (lf 7718199347) (lf 1099000913752653832) (lf 7718199347) (lf 7718199347))) (node (node (lf 1224996691971784712) (lf 89619861962768) (lf 1062960572129689612) (lf 1224996691971784712)) (node (lf 33538930286613) (lf 981870490875019292) (lf 1099008064604766276) (lf 33538930286613)) (node (lf 65426915254295) (lf 9150485876150976970798) (lf 65426915254295) (lf 65426915254295)) (node (lf 1153058410315284712) (lf 15838470180) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 101715094462613) (lf 107214597963816) (lf 1044928579017981988) (lf 101715094462613)) (node (lf 1531963) (lf 105563317731392) (lf 1531963) (lf 1531963)) (node (lf 778319) (lf 9150449853951027707962) (lf 778319) (lf 778319)) (node (lf 3293443) (lf 15839518780) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3293509) (lf 9002677715489687502856) (lf 1335435)) (node (lf 6509830161) (lf 1008911880586788928) (lf 1062960573874520102) (lf 6509830161)) (node (lf 118211393151111) (lf 864776897878818844) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117020816129425608) (lf 9150566962934502342742) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 11476770955) (lf 3482023) (lf 1062930885315297292) (lf 11476770955)) (node (lf 4093943821) (lf 83572548403216) (lf 1062960575082479672) (lf 4093943821)) (node (lf 8781650092016033906830) (lf 102262903357480) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66528306044981) (lf 129751768096780) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 5570453523) (lf 95668451606574) (lf 129752304484372) (lf 5570453523)) (node (lf 1098979476296319124) (lf 10201464872) (lf 1099008065007419466) (lf 1098979476296319124)) (node (lf 12691900407449987498056) (lf 8265006135112823734324) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1130536563082215610) (lf 129753512927270) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 6107144219) (lf 837765199141748782) (lf 945857082320945188) (lf 6107144219)) (node (lf 68723839311931) (lf 136349643374668) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 105561438388288) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 1004413780866187334) (lf 3522833) (lf 3522833)))) (node (node (node (lf 9463472261) (lf 3359055) (lf 747672310840082440) (lf 9463472261)) (node (lf 1368227) (lf 117660831105100) (lf 129753781076010) (lf 1368227)) (node (lf 57730333745161) (lf 1116978477548535836) (lf 57730333745161) (lf 57730333745161)) (node (lf 16846250187) (lf 122608700391487) (lf 16846250187) (lf 16846250187))) (node (node (lf 81000833945388945089052676) (lf 3219847) (lf 7231871351402665394188) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 7600869285471334072336) (lf 1098986069003108412) (lf 12953444497)) (node (lf 12470404365078690807826) (lf 113254932774952) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16712130803) (lf 909808494965243924) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182836931262867980292) (lf 123156242301024) (lf 945837291111677972) (lf 10182836931262867980292)) (node (lf 7010591510958326464662) (lf 98966247669812) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733373595) (lf 98964368621620) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138689183988937637950) (lf 97862910935090) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129237020685) (lf 878304193998700596) (lf 107758045659172) (lf 51129237020685)) (node (lf 8389107741) (lf 123155503775840) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 1117002666804346952) (lf 1892515) (lf 1892515)) (node (lf 3490079) (lf 129755928674367) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 8560117987306438590472) (lf 13355835527)) (node (lf 819750800901554310) (lf 981902379597906006) (lf 1098976173398392882) (lf 819750800901554310)) (node (lf 50032947060747) (lf 85770229383196) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943823) (lf 122604673794056) (lf 16040943823) (lf 16040943823))) (node (node (lf 5301985295) (lf 83572547674128) (lf 1062950676524892172) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 1008885487811264528) (lf 1098999263142838332) (lf 6863008549520194945170)) (node (lf 16443482309) (lf 1008926169741606952) (lf 16443482309) (lf 16443482309)) (node (lf 66528305946681) (lf 14965768228) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12147925125) (lf 900827138327379996) (lf 9003056024455457079316) (lf 12147925125)) (node (lf 106115288719541) (lf 1116992773347541046) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725987057741) (lf 1008905280899776564) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658067553) (lf 1004423675531460664) (lf 8658067553) (lf 8658067553))) (node (node (lf 990879889489084564) (lf 927848737836482614) (lf 134148203937828) (lf 990879889489084564)) (node (lf 1153027620231119008) (lf 1008892084880736284) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638241477) (lf 9150593976835685220424) (lf 15638241477) (lf 15638241477)) (node (lf 3391789) (lf 127550328864831) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 155655) (lf 3350935) (lf 6789032397843495747592) (lf 155655)) (node (lf 1269903) (lf 1116999922454822970) (lf 8560118003799113007142) (lf 1269903)) (node (lf 47834058006599) (lf 7084387479601361141788) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642341) (lf 8322416716) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 110511187435657) (lf 3162467) (lf 1062964969907830792) (lf 110511187435657)) (node (lf 102816082649227) (lf 810731505474502672) (lf 1044936275599523896) (lf 102816082649227)) (node (lf 1495245658989821964) (lf 1008906378532012072) (lf 1495245658989821964) (lf 1495245658989821964)) (node (lf 16443662547) (lf 1004396184787566604) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187983) (lf 963877532305375248) (lf 1062970467734487052) (lf 1187983)) (node (lf 64325255864341) (lf 85772108529692) (lf 129755660353606) (lf 64325255864341)) (node (lf 118211661586583) (lf 819754093328646196) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410180968632) (lf 1004400584578973734) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 101715094446217) (lf 109962102112296) (lf 882803388063301668) (lf 101715094446217)) (node (lf 102816351084699) (lf 927851484602286152) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 102262903504954) (lf 1827023) (lf 1827023)) (node (lf 3178761) (lf 909834883244310596) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 828737101985251336) (lf 7158066364012550996100)) (node (lf 12953329821) (lf 105564056027200) (lf 129753512869926) (lf 12953329821)) (node (lf 8486466154191170060422) (lf 7600959364060951412764) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136355080093896) (lf 1008923972597448790) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 11476885643) (lf 3178869) (lf 76969840771084) (lf 11476885643)) (node (lf 1433647) (lf 8264843985735028801552) (lf 1044936275599753272) (lf 1433647)) (node (lf 15101141137) (lf 1008911876090232872) (lf 15101141137) (lf 15101141137)) (node (lf 13724936101522781798452) (lf 122605478903828) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12013707411) (lf 107214598766646) (lf 1062942980480253972) (lf 12013707411)) (node (lf 31339772796967) (lf 95667712786478) (lf 1062977069501972562) (lf 31339772796967)) (node (lf 1549304248956297288) (lf 7896107282434980642868) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 14020102025499227619420) (lf 1004410480452206634) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537361547) (lf 900827139535339566) (lf 129754720567332) (lf 10537361547)) (node (lf 4094124061) (lf 113259899125838) (lf 4094124061) (lf 4094124061)) (node (lf 942187) (lf 8265105220901695832128) (lf 942187) (lf 942187)) (node (lf 3195157) (lf 122608834773062) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221601413) (lf 3539279) (lf 765686707470549000) (lf 13221601413)) (node (lf 6778331173) (lf 13087146060) (lf 129753781305386) (lf 6778331173)) (node (lf 110514274869385) (lf 9150512887853136592924) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906717924) (lf 1004379691844468744) (lf 15906717924) (lf 15906717924))) (node (node (lf 702640716170477700) (lf 3416479) (lf 7748398199865981878284) (lf 702640716170477700)) (node (lf 12886327440) (lf 810727105280507920) (lf 1044943972181000252) (lf 12886327440)) (node (lf 16309215443) (lf 7516815400) (lf 16309215443) (lf 16309215443)) (node (lf 16577880279) (lf 81370236518420) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268876947) (lf 13087473788) (lf 129752304680980) (lf 10268876947)) (node (lf 9076653868811560468630) (lf 1008905282778824756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675210) (lf 927840486801653812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105567) (lf 129757338812466) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 963877534721294388) (lf 909835981346619428) (lf 85837127663781805736280076)) (node (lf 516143) (lf 10201563248) (lf 516143) (lf 516143)) (node (lf 1990851) (lf 927851481917931592) (lf 1990851) (lf 1990851)) (node (lf 3260709) (lf 115455096979538) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3342681) (lf 891787497708158984) (lf 7305658333200028598407)) (node (lf 8486322024707295297670) (lf 117660831416406) (lf 891810588660383794) (lf 8486322024707295297670)) (node (lf 99740291233316286277107722) (lf 927837185984806952) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040714415) (lf 1004411577682149384) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892722831) (lf 734172510832263184) (lf 990868890009960460) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 7896134284241535614992) (lf 891820484265033796) (lf 8929061901273685835922)) (node (lf 134155184259268) (lf 123152819290152) (lf 134155184259268) (lf 134155184259268)) (node (lf 113643749955258445950943288) (lf 122608834625572) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5838921751) (lf 107212853313564) (lf 828753594659684388) (lf 5838921751)) (node (lf 136902151184567) (lf 102264782553146) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492374438441861196) (lf 9150449851752004452406) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8658034753) (lf 1099000916973879352) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 1008913531129298998) (lf 129757942186020) (lf 270363)) (node (lf 614467) (lf 7379481341585722294300) (lf 614467) (lf 614467)) (node (lf 1099008067021611204) (lf 1117002667073142856) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408175) (lf 15839256664) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204357) (lf 3473729) (lf 630578720528236552) (lf 1204357)) (node (lf 1564823) (lf 105564055633984) (lf 891803990382575654) (lf 1564823)) (node (lf 98531217785703672605851654) (lf 837755300114546716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642281) (lf 963883577471844430) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 900803497552822404) (lf 3211625) (lf 1098953083654438920) (lf 900803497552822404)) (node (lf 837765199679471754) (lf 900803498022076432) (lf 882806687940509752) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 864793387331960872) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315731) (lf 1004410478438940684) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187981) (lf 89619862257680) (lf 801722100888141844) (lf 1187981)) (node (lf 64324987297813) (lf 102264782405672) (lf 1062977068696666182) (lf 64324987297813)) (node (lf 999917328870719638) (lf 9150404814656219037748) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255332411) (lf 1004410480183771174) (lf 8255332411) (lf 8255332411))) (node (node (lf 828750302635278484) (lf 119857706909736) (lf 97862440861732) (lf 828750302635278484)) (node (lf 855786745484361882) (lf 109961364242504) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 12987084341976450695256) (lf 7896107289032050409536) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293449) (lf 107758515585092) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3457353) (lf 74772696563720) (lf 2483101701)) (node (lf 15100813465) (lf 963880284506996808) (lf 9003056034351061729318) (lf 15100813465)) (node (lf 57729259987013) (lf 900805694897848348) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255266891) (lf 1008926171620704346) (lf 8255266891) (lf 8255266891))) (node (node (lf 1155085) (lf 3342709) (lf 76971719819276) (lf 1155085)) (node (lf 11745452175) (lf 79169937801232) (lf 1062977067757142072) (lf 11745452175)) (node (lf 15034073232) (lf 109956263641128) (lf 15034073232) (lf 15034073232)) (node (lf 16712114405) (lf 1004400583371014164) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013756563) (lf 109961363914787) (lf 801722103438393364) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1008901984243941422) (lf 129757942186072) (lf 93696104730989123407757334)) (node (lf 51133398212635) (lf 9150485879449511854132) (lf 51133398212635) (lf 51133398212635)) (node (lf 14020102025498824769596) (lf 1099000916034355242) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 14698111123) (lf 1008913530592428078) (lf 115454224334884) (lf 14698111123)) (node (lf 35738221977629) (lf 1008923974476496982) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 1116998268758130752) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 129757338976326) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 7305712368694143107080) (lf 2617319431)) (node (lf 30239321546759) (lf 13087244364) (lf 828760193877082162) (lf 30239321546759)) (node (lf 15638012101) (lf 963856089681149980) (lf 15638012101) (lf 15638012101)) (node (lf 15906717924) (lf 122604673597448) (lf 15906717924) (lf 15906717924))) (node (node (lf 85771571798148) (lf 3539325) (lf 801717703512834060) (lf 85771571798148)) (node (lf 30240126951443) (lf 9150404794865009737744) (lf 1098989367538040892) (lf 30240126951443)) (node (lf 133605361344659) (lf 1008919572671741992) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577650871) (lf 1044916484390510612) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516339658901) (lf 878297595318222876) (lf 1062960572666560532) (lf 99516339658901)) (node (lf 66524279136309) (lf 864791194214334518) (lf 66524279136309) (lf 66524279136309)) (node (lf 9224371956382669815962) (lf 963869283820683316) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 882806688410271800) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230805) (lf 1116991671687872547) (lf 129755660206116) (lf 121506572230805)) (node (lf 1564847) (lf 819740897712603164) (lf 1564847) (lf 1564847)) (node (lf 7852597349) (lf 963880278936961096) (lf 7852597349) (lf 7852597349)) (node (lf 3211559) (lf 1044950569250971730) (lf 3211559) (lf 3211559)))) (node (node (node (lf 40133315338245) (lf 3490139) (lf 129751499374600) (lf 40133315338245)) (node (lf 31338833174537) (lf 119859854671962) (lf 945853784188928050) (lf 31338833174537)) (node (lf 129206509461643) (lf 900818886352863272) (lf 129206509461643) (lf 129206509461643)) (node (lf 202317723713640) (lf 1004418174752014344) (lf 202317723713640) (lf 202317723713640))) (node (node (lf 13892706439) (lf 878297594512916496) (lf 7305793435686459179020) (lf 13892706439)) (node (lf 64325255864371) (lf 783712107270357020) (lf 1062964973934362692) (lf 64325255864371)) (node (lf 1098999269451923604) (lf 8322416680) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 113643749955257345633878072) (lf 122609640030244) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14429659287) (lf 1008913529384468508) (lf 990883183660941348) (lf 14429659287)) (node (lf 136901614280857) (lf 1116994972370796602) (lf 136901614280857) (lf 136901614280857)) (node (lf 123709890977949) (lf 9150566945342316298294) (lf 123709890977949) (lf 123709890977949)) (node (lf 17249018081) (lf 122609103093820) (lf 17249018081) (lf 17249018081))) (node (node (lf 778273) (lf 100066497888310) (lf 8560054953404329705510) (lf 778273)) (node (lf 1663171) (lf 7379508363183486566428) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 981902372551442508) (lf 6912794663) (lf 6912794663)) (node (lf 3162419) (lf 1044957723861254236) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 6567707497755597504520) (lf 1204359)) (node (lf 2214830097) (lf 963877535526600768) (lf 1098969576328626214) (lf 2214830097)) (node (lf 127007486189767) (lf 864776895462899740) (lf 127007486189767) (lf 127007486189767)) (node (lf 108807456308923179341512744) (lf 9150593980134220103758) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033271307) (lf 3375473) (lf 9003056017858387312648) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 981868291314892816) (lf 891813887195267128) (lf 8633913991695749628042)) (node (lf 13893197967) (lf 981886979388424232) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159669) (lf 105012756414476) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 3422724115) (lf 107212048400400) (lf 891794094777729044) (lf 3422724115)) (node (lf 134702322573461) (lf 113259898847272) (lf 1044946171204403274) (lf 134702322573461)) (node (lf 53332287348809) (lf 837768495059386420) (lf 53332287348809) (lf 53332287348809)) (node (lf 16846315707) (lf 91265841168422) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 10939760680) (lf 1098976173398310948) (lf 1269787)) (node (lf 9224227823600260169882) (lf 117657945423948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821469) (lf 963875879145537600) (lf 17248821469) (lf 17248821469)) (node (lf 3375377) (lf 1044957722250641476) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 1098953083654012936) (lf 4630618117)) (node (lf 303139) (lf 1117002671837872200) (lf 1062950678538158122) (lf 303139)) (node (lf 57729259986953) (lf 963856087936237596) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 123153624727648) (lf 15906726091) (lf 15906726091))) (node (node (lf 42333143965709) (lf 3473785) (lf 1098955282677268492) (lf 42333143965709)) (node (lf 16040452239) (lf 1116971880478474256) (lf 945863679390810172) (lf 16040452239)) (node (lf 63228026216531) (lf 1008916274136809512) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 882786897200971796) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 113262785134670) (lf 828743701202665492) (lf 1220629)) (node (lf 101717107859607) (lf 819754098428919860) (lf 9003056064037875679324) (lf 101717107859607)) (node (lf 121510733439179) (lf 981883680853688372) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007735) (lf 1004410480989077554) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 95668451377198) (lf 15838183460) (lf 8043618171440365453450)) (node (lf 68723839311901) (lf 1008926173499752538) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 963880277192048712) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 122609103208522) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 9002812823478508863496) (lf 10134560903)) (node (lf 88859811120682653817520134) (lf 113262784806990) (lf 97862440943666) (lf 88859811120682653817520134)) (node (lf 1663051) (lf 981870488995971100) (lf 1663051) (lf 1663051)) (node (lf 7584211047) (lf 801715506838388744) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154255887) (lf 3441023) (lf 7748461250260765179916) (lf 3154255887)) (node (lf 102816619602099) (lf 900799097828081680) (lf 15838412860) (lf 102816619602099)) (node (lf 14832787605) (lf 1008923970718318632) (lf 14832787605) (lf 14832787605)) (node (lf 66528440295513) (lf 1099000914557960212) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12147957909) (lf 837759151358033948) (lf 1098959680724205588) (lf 12147957909)) (node (lf 35737953542185) (lf 963870386016665654) (lf 35737953542185) (lf 35737953542185)) (node (lf 53332555816989) (lf 9150566944242804670516) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445859000902036996286) (lf 1004418177973239864) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 121506840682637) (lf 837769597188259894) (lf 129756465610788) (lf 121506840682637)) (node (lf 11806492703664705601568) (lf 85767007567900) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564517) (lf 981894677446475848) (lf 7852564517) (lf 7852564517)) (node (lf 3424553) (lf 1098993765584617535) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9740205152082650513412) (lf 3318163) (lf 8560172030501967134728) (lf 9740205152082650513412)) (node (lf 57728185999397) (lf 123158389555296) (lf 8560280139982768406578) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 981883680853491752) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1990771) (lf 1004423672310235144) (lf 1990771) (lf 1990771))) (node (node (lf 9346855575561) (lf 878304191582781456) (lf 1062957273594757132) (lf 9346855575561)) (node (lf 29140480991253) (lf 900805697582202908) (lf 1098986069003272260) (lf 29140480991253)) (node (lf 65426915254355) (lf 7896017207143898185774) (lf 65426915254355) (lf 65426915254355)) (node (lf 141303956283625) (lf 120952655151140) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642887) (lf 89620667662364) (lf 828755793682972708) (lf 14429642887)) (node (lf 9150449853405433594008) (lf 927847086555775040) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1826911) (lf 7379562422871689527354) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 122610311200828) (lf 3162371) (lf 3162371))) (node (node (lf 778255) (lf 102265520750650) (lf 7231925408891845099558) (lf 778255)) (node (lf 11953832472922519257092) (lf 8043591149838238384156) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638257831) (lf 1008926169741606988) (lf 15638257831) (lf 15638257831)) (node (lf 3359031) (lf 129757943160936) (lf 3359031) (lf 3359031)))))) (node (node (node (node (node (lf 155653) (lf 3391803) (lf 630578717038575624) (lf 155653)) (node (lf 1564833) (lf 1008913531397734458) (lf 7748461264554416341030) (lf 1564833)) (node (lf 13490495621) (lf 7084369465202851627036) (lf 13490495621) (lf 13490495621)) (node (lf 15503777959) (lf 1117015860944044108) (lf 15503777959) (lf 15503777959))) (node (node (lf 110511187370119) (lf 3490145) (lf 1062958372837965832) (lf 110511187370119)) (node (lf 1400875) (lf 702645114417414160) (lf 1099008063396806706) (lf 1400875)) (node (lf 51132458639373) (lf 864791188308672552) (lf 51132458639373) (lf 51132458639373)) (node (lf 111830139851395719213236274) (lf 1004384090159480844) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1224996691971768328) (lf 107212048007184) (lf 1062964970176266252) (lf 1224996691971768328)) (node (lf 64325524332597) (lf 1008892088639291420) (lf 1062960576022003782) (lf 64325524332597)) (node (lf 47834326425623) (lf 927837189072076846) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284664) (lf 15839518756) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 101715094462601) (lf 102265520603176) (lf 129753780928548) (lf 101715094462601)) (node (lf 33539064487979) (lf 1116998270905679936) (lf 33539064487979) (lf 33539064487979)) (node (lf 1843423) (lf 864793391358541882) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 134155384815676) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3342661) (lf 747672307484622856) (lf 1597579)) (node (lf 6510092321) (lf 1008913531800387648) (lf 1062964971921096742) (lf 6510092321)) (node (lf 8486466157489772093634) (lf 9150449837458353291292) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136355080093924) (lf 981902374833176662) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 13624254603) (lf 3506545) (lf 747674506507878412) (lf 13624254603)) (node (lf 164929563033612) (lf 702640709391581200) (lf 945857082723811384) (lf 164929563033612)) (node (lf 15101190345) (lf 900825483422728232) (lf 15101190345) (lf 15101190345)) (node (lf 68727329300533) (lf 129757338501132) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 82814444134824463330082835) (lf 107214061895726) (lf 1098959680723779604) (lf 82814444134824463330082835)) (node (lf 134152566751380) (lf 136349643374632) (lf 990907372917162066) (lf 134152566751380)) (node (lf 1549291054346977352) (lf 9150449850652492824628) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 68727732084829) (lf 129757338714150) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 3959644179) (lf 864786796906020910) (lf 101160975794212) (lf 3959644179)) (node (lf 4094124085) (lf 10201563212) (lf 4094124085) (lf 4094124085)) (node (lf 942181) (lf 7896134310629814681664) (lf 942181) (lf 942181)) (node (lf 3391763) (lf 945864779774967878) (lf 3391763) (lf 3391763)))) (node (node (node (lf 10000343173) (lf 3408207) (lf 8117315064743311228936) (lf 10000343173)) (node (lf 1400995) (lf 119859854393420) (lf 1098971775351881770) (lf 1400995)) (node (lf 12101532535098123517960) (lf 85770229088284) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16846250155) (lf 122609640030271) (lf 16846250155) (lf 16846250155))) (node (node (lf 86321394720907) (lf 3309947) (lf 8560036924712169029644) (lf 86321394720907)) (node (lf 1573038) (lf 7896017190651223769104) (lf 909835981346619452) (lf 1573038)) (node (lf 12470512451469747699730) (lf 117653516156968) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16712130791) (lf 1004413777510744084) (lf 16712130791) (lf 16712130791))) (node (node (lf 1243022086335799300) (lf 123158389784672) (lf 81369766526996) (lf 1243022086335799300)) (node (lf 9076653869361651925158) (lf 927840489486008372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855819) (lf 7896134304032744914996) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105595) (lf 122607492595762) (lf 2105595) (lf 2105595))) (node (node (lf 51131384569869) (lf 900827139937992756) (lf 1044942872669356068) (lf 51131384569869)) (node (lf 532543) (lf 1117015863091724384) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 109959484899400) (lf 1990891) (lf 1990891)) (node (lf 3522847) (lf 129755928846410) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11208417415) (lf 3227993) (lf 1062950676256456712) (lf 11208417415)) (node (lf 1035927981531652258) (lf 1008923977362178134) (lf 7748515314347014651954) (lf 1035927981531652258)) (node (lf 58829979639883) (lf 1116978477817331740) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943791) (lf 882780300131205128) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956875) (lf 89620399390736) (lf 891789696731414540) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 79172354015248) (lf 129757942186044) (lf 8929061901273753084066)) (node (lf 14832672917) (lf 119854284357672) (lf 14832672917) (lf 14832672917)) (node (lf 70926621024345) (lf 107758515421220) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 6641530511650192507012) (lf 85767007526940) (lf 1099008061383540756) (lf 6641530511650192507012)) (node (lf 101717107974297) (lf 100065759690806) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332555702301) (lf 1116991671688364084) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658067521) (lf 1044957721445335096) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489084556) (lf 963877534855512118) (lf 1044956066809085988) (lf 990879889489084556)) (node (lf 1597507) (lf 85769423487004) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 1008916276016054344) (lf 16443613413) (lf 16443613413)) (node (lf 3457325) (lf 127550328922200) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375425) (lf 630578718649188360) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 102265521143866) (lf 1062950678269722662) (lf 1564827)) (node (lf 47834057990151) (lf 7379535384781250838556) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129454227529) (lf 136347764326476) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 684626317392527492) (lf 3195235) (lf 990866690986934280) (lf 684626317392527492)) (node (lf 129205167055019) (lf 819738704729260048) (lf 129754720600120) (lf 129205167055019)) (node (lf 1695823) (lf 100063074762792) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 1004400582834143244) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 981874338628845584) (lf 1062977064804352012) (lf 9731940489)) (node (lf 33538661720085) (lf 95667712540712) (lf 1098987168514900038) (lf 33538661720085)) (node (lf 135804116164759) (lf 7896026217641687826484) (lf 135804116164759) (lf 135804116164759)) (node (lf 2056315) (lf 1004403883113906214) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349897) (lf 10939367464) (lf 891810587452260388) (lf 101715631349897)) (node (lf 138001260109995) (lf 963880281621315656) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 1008908579434659898) (lf 1843297) (lf 1843297)) (node (lf 3211529) (lf 1004413780731969604) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3260743) (lf 74770817515528) (lf 1089541)) (node (lf 15100813469) (lf 107215269625920) (lf 8560280133385698639910) (lf 15100813469)) (node (lf 8486466157489704943750) (lf 7896107269240841109532) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080077512) (lf 1117010363386036310) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 13624369291) (lf 3195253) (lf 882782497342259212) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 810727101253877776) (lf 129754720829496) (lf 11142328850567594852366)) (node (lf 15034073288) (lf 105560632983592) (lf 15034073288) (lf 15034073288)) (node (lf 13724936103172250566708) (lf 747678908379611156) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 14161191059) (lf 107214867202106) (lf 801722101559345172) (lf 14161191059)) (node (lf 65424633258023) (lf 927837190951125038) (lf 1044956066809086040) (lf 65424633258023)) (node (lf 1794139) (lf 8043681235024925491252) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619388) (lf 1004411579963850794) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12550643867) (lf 107214061273134) (lf 1098979471933243428) (lf 12550643867)) (node (lf 8389107771) (lf 1117005967487074382) (lf 8389107771) (lf 8389107771)) (node (lf 876579) (lf 963875880890449984) (lf 876579) (lf 876579)) (node (lf 3277077) (lf 1004423676470984774) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3162451) (lf 8560054936911655288840) (lf 13221666949)) (node (lf 88255274414891845003001860) (lf 136350381572172) (lf 1062970469747753002) (lf 88255274414891845003001860)) (node (lf 15638012103) (lf 927827293467426844) (lf 15638012103) (lf 15638012103)) (node (lf 15906717924) (lf 666607518017028104) (lf 15906717924) (lf 15906717924))) (node (node (lf 79174300680324) (lf 3441021) (lf 765688908372852748) (lf 79174300680324)) (node (lf 1573008) (lf 9150395787665754980368) (lf 129755660206140) (lf 1573008)) (node (lf 14430134419) (lf 136347495530536) (lf 14430134419) (lf 14430134419)) (node (lf 16577880247) (lf 122605479329812) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537312403) (lf 89620666974236) (lf 1098959680723976212) (lf 10537312403)) (node (lf 1515577) (lf 98966247964724) (lf 1515577) (lf 1515577)) (node (lf 8191345281055680184474) (lf 9150512901047276126260) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105535) (lf 1099000916571226162) (lf 2105535) (lf 2105535))) (node (node (lf 85837127663780156267462668) (lf 981891933230809140) (lf 945864778902454308) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 136349643407480) (lf 1581247) (lf 1581247)) (node (lf 1990819) (lf 9150512912042392404040) (lf 1990819) (lf 1990819)) (node (lf 3309861) (lf 122609640079442) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3359067) (lf 74772696760328) (lf 1122313)) (node (lf 31338833174565) (lf 1008926176385433690) (lf 8560181060790966075442) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 1116988373152940072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1076488969238724782) (lf 909801897895477256) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 11745222795) (lf 878287698908119056) (lf 1044912086343712780) (lf 11745222795)) (node (lf 1482805) (lf 8043744265628499492880) (lf 8560181070686570725444) (lf 1482805)) (node (lf 120960373522580) (lf 1117015860944044072) (lf 120960373522580) (lf 120960373522580)) (node (lf 113643749955258445950812216) (lf 111057050353700) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 10268893331) (lf 927848736091652124) (lf 91263491948580) (lf 10268893331)) (node (lf 136901614297241) (lf 963872585039921210) (lf 136901614297241) (lf 136901614297241)) (node (lf 12839366271999406604316) (lf 900819986133090358) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 8657969249) (lf 107758515421244) (lf 8657969249) (lf 8657969249))) (node (node (lf 270359) (lf 100066497790006) (lf 1099005860212703268) (lf 270359)) (node (lf 680003) (lf 783712102170083356) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 963883575726948428) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 15838470232) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335429) (lf 3506497) (lf 8559919828922833928200) (lf 1335429)) (node (lf 1826967) (lf 107215269232704) (lf 990883183661121574) (lf 1826967)) (node (lf 98531217821732469624815622) (lf 9150422815860589019164) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129453998121) (lf 9150548944137946316878) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 900803498022609030) (lf 3260777) (lf 8560280116893024223240) (lf 900803498022609030)) (node (lf 1053944579064422562) (lf 83572548010000) (lf 8117450199120411656248) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 900822184887795752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846315699) (lf 1004411577950584844) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187977) (lf 107212048302096) (lf 828743699055018004) (lf 1187977)) (node (lf 93091568025198314593337364) (lf 105563317338152) (lf 9003056051943247773766) (lf 93091568025198314593337364)) (node (lf 1108007568553951382) (lf 7084387492795500675124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255135803) (lf 1004411579695415334) (lf 8255135803) (lf 8255135803))) (node (node (lf 828746454143238280) (lf 123156241842216) (lf 990889780730806308) (lf 828746454143238280)) (node (lf 1126004372998078634) (lf 1117002668952191048) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 106390194929471084095537184) (lf 900825486107148352) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326217) (lf 122608700555332) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 990866690986508296) (lf 4630585349)) (node (lf 12953329809) (lf 981894683016511560) (lf 1099008062591500326) (lf 12953329809)) (node (lf 40136939708425) (lf 9150485866255372320796) (lf 40136939708425) (lf 40136939708425)) (node (lf 7181262891) (lf 119855089844314) (lf 7181262891) (lf 7181262891))) (node (node (lf 15944059559947) (lf 3252619) (lf 990868890009763852) (lf 15944059559947)) (node (lf 16040452267) (lf 963849490866176016) (lf 9003056044246666379320) (lf 16040452267)) (node (lf 123159128375440) (lf 927851479636181032) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712114357) (lf 828743701672427540) (lf 16712114357) (lf 16712114357))) (node (node (lf 14161240211) (lf 109964250251336) (lf 8560090972305744085012) (lf 14161240211)) (node (lf 101717107957927) (lf 95667713081390) (lf 1099005860212703320) (lf 101717107957927)) (node (lf 104575551798932480008470554) (lf 900818889842688052) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1056887) (lf 1004403883919212594) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 95668451278894) (lf 5906071588) (lf 12550627467)) (node (lf 68723839311925) (lf 117657945636950) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 105561438683200) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 1099000917913403462) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 801715506368626696) (lf 4764803079)) (node (lf 56628540153895) (lf 963883583041880142) (lf 9002839868166017318962) (lf 56628540153895)) (node (lf 13490495625) (lf 963856090486456348) (lf 13490495625) (lf 13490495625)) (node (lf 1941732) (lf 747672311309844488) (lf 1941732) (lf 1941732))) (node (node (lf 1171471) (lf 3359103) (lf 1062947377989959692) (lf 1171471)) (node (lf 63225878437907) (lf 864770298393133072) (lf 129756465610812) (lf 63225878437907)) (node (lf 8929206034056095482002) (lf 1117005965339246632) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 9150697582724241866934) (lf 1044957719029415956) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537345173) (lf 878300893853155356) (lf 990873288056700948) (lf 10537345173)) (node (lf 35737953558569) (lf 900819991233364022) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 9150548929844295155764) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 1004410481391730744) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230797) (lf 1116991671687995444) (lf 1098987168514752548) (lf 121506572230797)) (node (lf 1581121) (lf 837755296490520604) (lf 1581121) (lf 1581121)) (node (lf 7047258181) (lf 9150548940839411433544) (lf 7047258181) (lf 7047258181)) (node (lf 3309863) (lf 1044957723190165586) (lf 3309863) (lf 3309863)))) (node (node (node (lf 40134926016521) (lf 3178845) (lf 1098953083654209544) (lf 40134926016521)) (node (lf 57728185999399) (lf 123156241973344) (lf 9002956961756329164850) (lf 57728185999399)) (node (lf 1053962173398212802) (lf 98961147199528) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 202318730371182) (lf 74773166751752) (lf 202318730371182) (lf 202318730371182))) (node (node (lf 13892968591) (lf 878300893047848976) (lf 7748515293456293724172) (lf 13892968591)) (node (lf 33538661834789) (lf 810733705034629148) (lf 990899676335767620) (lf 33538661834789)) (node (lf 134155184144532) (lf 136347764326440) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905775554793) (lf 12818513956) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12282159251) (lf 89620667564060) (lf 1044926379994693668) (lf 12282159251)) (node (lf 136902151184537) (lf 102264782946362) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832853149) (lf 1008906380411404342) (lf 14832853149) (lf 14832853149)) (node (lf 17249018049) (lf 122609640030268) (lf 17249018049) (lf 17249018049))) (node (node (lf 221207) (lf 107214598537270) (lf 1062942981688213542) (lf 221207)) (node (lf 1728707) (lf 810733699934355484) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 1008923970718318668) (lf 16040927463) (lf 16040927463)) (node (lf 3309875) (lf 129757136805980) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 666607515668217864) (lf 1335431)) (node (lf 4362346525) (lf 981890282822516800) (lf 1062957275339587622) (lf 4362346525)) (node (lf 127008023060679) (lf 7600923335263932383260) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 1008919574550937678) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033517067) (lf 3408241) (lf 1099008060578234376) (lf 5033517067)) (node (lf 4093992997) (lf 1008889889079164944) (lf 1062958376059191352) (lf 4093992997)) (node (lf 16040714439) (lf 1008908577555300392) (lf 16040714439) (lf 16040714439)) (node (lf 68727329415221) (lf 122604942458892) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 5570207763) (lf 85772107800604) (lf 945837291111481364) (lf 5570207763)) (node (lf 134702591025301) (lf 117657945423912) (lf 129755928789066) (lf 134702591025301)) (node (lf 66526963769431) (lf 7379562419573154644020) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846250203) (lf 122606687289382) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 13087244328) (lf 101159096746020) (lf 1946378259)) (node (lf 35738222026805) (lf 119856968712268) (lf 35738222026805) (lf 35738222026805)) (node (lf 15101304993) (lf 1008911876090331200) (lf 15101304993) (lf 15101304993)) (node (lf 3408145) (lf 129755526193220) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 6272640657369000624136) (lf 2483200005)) (node (lf 319523) (lf 109964250021960) (lf 93464394432554) (lf 319523)) (node (lf 57730333745221) (lf 981870486714155036) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906726059) (lf 1117015861212676192) (lf 15906726059) (lf 15906726059))) (node (node (lf 5167521805) (lf 3506553) (lf 6272640659568023879692) (lf 5167521805)) (node (lf 131403384971431) (lf 79173159026704) (lf 107758045659196) (lf 131403384971431)) (node (lf 50033618214931) (lf 109958679560232) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147479) (lf 1004410478975811604) (lf 8121147479) (lf 8121147479))) (node (node (lf 1243008891726479364) (lf 117658684162134) (lf 1062950677061763092) (lf 1243008891726479364)) (node (lf 135802102669479) (lf 837768496938434612) (lf 1099008066215379036) (lf 135802102669479)) (node (lf 138003542139091) (lf 1008905279020564532) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007727) (lf 1004411580500721714) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 107214061666350) (lf 134148203708452) (lf 1286173)) (node (lf 4094074909) (lf 119856968892506) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 981894675969966152) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 990902975072010314) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 828737102253850632) (lf 11208302727)) (node (lf 100617059360903) (lf 1117005970372755534) (lf 990889780730888242) (lf 100617059360903)) (node (lf 50033081294923) (lf 9150593952646429409308) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211023) (lf 1004400582565707784) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 3473791) (lf 828739303156154380) (lf 5301739535)) (node (lf 100617462112403) (lf 927820693310636048) (lf 134148203937852) (lf 100617462112403)) (node (lf 16443400389) (lf 117655261069352) (lf 16443400389) (lf 16443400389)) (node (lf 70926621122649) (lf 122606686879780) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 99516339626117) (lf 878304192388087836) (lf 8560280123490093989908) (lf 99516339626117)) (node (lf 66524816023605) (lf 981884784526180406) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605901) (lf 981883683135504436) (lf 68725718605901) (lf 68725718605901)) (node (lf 2105473) (lf 105015709204536) (lf 2105473) (lf 2105473))) (node (node (lf 121506572181645) (lf 878307492667850806) (lf 120952453791780) (lf 121506572181645)) (node (lf 11806492703664705568800) (lf 927827290380107804) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6778560549) (lf 9150566955237920948296) (lf 6778560549) (lf 6778560549)) (node (lf 3522857) (lf 1099000918718709842) (lf 3522857) (lf 3522857)))) (node (node (node (lf 9740205152083120300038) (lf 3375457) (lf 1062957273326321672) (lf 9740205152083120300038)) (node (lf 57727112224777) (lf 136352529055856) (lf 1062970470284623922) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 1008905279020367912) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7852679251) (lf 1044909887320743944) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035172900632860393480) (lf 864780748316999696) (lf 7748524300655548481548) (lf 10035172900632860393480)) (node (lf 64324987412517) (lf 85772108136476) (lf 1062970471492583492) (lf 64324987412517)) (node (lf 48934106587159) (lf 8264952088618760306734) (lf 48934106587159) (lf 48934106587159)) (node (lf 141303956283577) (lf 122610311200804) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14429905047) (lf 107212853706780) (lf 93462515236900) (lf 14429905047)) (node (lf 1116994424628740248) (lf 963875883574804544) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 794719) (lf 864793388137316410) (lf 794719) (lf 794719)) (node (lf 3187075) (lf 127550328922172) (lf 3187075) (lf 3187075))) (node (node (lf 86441664369572614215221262) (lf 107214866579514) (lf 1062947379734790182) (lf 86441664369572614215221262)) (node (lf 97926681079912863791333380) (lf 8264952078723155656732) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911047) (lf 119854284357708) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 1099005867393450088) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 548869) (lf 3440955) (lf 6124949611188743929864) (lf 548869)) (node (lf 1826977) (lf 102265521045562) (lf 828753596807315494) (lf 1826977)) (node (lf 1026930679425286276) (lf 819740899189112860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9076870068535266164902) (lf 123153624596556) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432581) (lf 3514795) (lf 9002902895471056437256) (lf 84122371432581)) (node (lf 3959808043) (lf 83572547715088) (lf 101160975827000) (lf 3959808043)) (node (lf 1495237412451287052) (lf 900819985864507432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577896691) (lf 122604942032908) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 927831143100301328) (lf 1044912086343942156) (lf 9731956877)) (node (lf 31339638464533) (lf 85772108431388) (lf 1062964974068580422) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 7084369478396991160372) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1121531563521933496) (lf 134155384815652) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88520954912905) (lf 105564055535656) (lf 828760191729549348) (lf 88520954912905)) (node (lf 94905178124558541550665754) (lf 105563317829696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827035) (lf 900822185156345914) (lf 1827035) (lf 1827035)) (node (lf 3326211) (lf 891820484734795844) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3162439) (lf 765686706262540296) (lf 1335443)) (node (lf 10805813401) (lf 107215269527616) (lf 990883183661350950) (lf 10805813401)) (node (lf 7896134315035445444742) (lf 864776898684125212) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108541542600) (lf 1008923971792142422) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476787339) (lf 3539313) (lf 801717702841630732) (lf 11476787339)) (node (lf 164930771042316) (lf 6641530507245635469328) (lf 1062964973129056312) (lf 164930771042316)) (node (lf 13893181585) (lf 105558217064488) (lf 13893181585) (lf 13893181585)) (node (lf 13724936103172250681444) (lf 1099000914021089292) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10134659219) (lf 98966986489908) (lf 6567788569145960087572) (lf 10134659219)) (node (lf 134152768102548) (lf 10201563176) (lf 1044950569250914386) (lf 134152768102548)) (node (lf 1549304248956297302) (lf 864790092823658548) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 68727732084797) (lf 1099000915765919782) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6107389979) (lf 878307492130979886) (lf 990893079265738788) (lf 6107389979)) (node (lf 33539064504349) (lf 963883580156198990) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 8265069192104676802624) (lf 876647) (lf 876647)) (node (lf 3522835) (lf 1004418178912763974) (lf 3522835) (lf 3522835)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 8560036922513145774088) (lf 13221568645)) (node (lf 1466531) (lf 123158389325900) (lf 1062957275608023082) (lf 1466531)) (node (lf 13490512069) (lf 7896134290838605381660) (lf 13490512069) (lf 13490512069)) (node (lf 15772246187) (lf 14965997631) (lf 15772246187) (lf 15772246187))) (node (node (lf 86321394720901) (lf 3375485) (lf 1062940780920094732) (lf 86321394720901)) (node (lf 1425552) (lf 8043591143241168617488) (lf 108857557303356) (lf 1425552)) (node (lf 12470512453668770955282) (lf 119852807847976) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16712130775) (lf 945837291984273428) (lf 16712130775) (lf 16712130775))) (node (node (lf 86321931657363) (lf 13087473776) (lf 990873288056471572) (lf 86321931657363)) (node (lf 9076653869361651925142) (lf 963869286505037876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120410684874907) (lf 8043708256622689763380) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105591) (lf 1004423675128807474) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 107214463926324) (lf 129755525972004) (lf 85837127537679366701088780)) (node (lf 516155) (lf 123155503874144) (lf 516155) (lf 516155)) (node (lf 1925315) (lf 7896134315027861192776) (lf 1925315) (lf 1925315)) (node (lf 3178789) (lf 129757339009098) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13355901063) (lf 3277145) (lf 9002839845076273135624) (lf 13355901063)) (node (lf 1035923583015338118) (lf 117660831318102) (lf 1062957276144894002) (lf 1035923583015338118)) (node (lf 50033081278475) (lf 810743593928343592) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040911055) (lf 1004410478170505224) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956871) (lf 83572547936272) (lf 945832893065166860) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 1116971880478769168) (lf 1099005860212703292) (lf 8929043885775664726162)) (node (lf 16443482261) (lf 1117012562409111592) (lf 16443482261) (lf 16443482261)) (node (lf 66527500640313) (lf 122608700391460) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1237015) (lf 89620667269148) (lf 765703198936973348) (lf 1237015)) (node (lf 136901614297269) (lf 864793393237590074) (lf 136901614297269) (lf 136901614297269)) (node (lf 68725987057693) (lf 98964368916532) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 129754720886840) (lf 8658034801) (lf 8658034801))) (node (node (lf 990878240020267148) (lf 981884785264377910) (lf 129757136781348) (lf 990878240020267148)) (node (lf 565315) (lf 1116978477548240924) (lf 565315) (lf 565315)) (node (lf 15906676933) (lf 1117002666804641864) (lf 15906676933) (lf 15906676933)) (node (lf 3522861) (lf 127558314950744) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1106053) (lf 3408193) (lf 7231754255613330292744) (lf 1106053)) (node (lf 1826971) (lf 107214866972730) (lf 9002839861568947552294) (lf 1826971)) (node (lf 98531217821735768226848834) (lf 837755297698627612) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129454227497) (lf 8043744299713359953998) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 1044909887320686600) (lf 7379382255801213173892)) (node (lf 129204361715851) (lf 837753103238774800) (lf 1098979471933276216) (lf 129204361715851)) (node (lf 61028197556295) (lf 1116992771199516712) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880275) (lf 1004403881369075724) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 981891930814890000) (lf 1099008060846669836) (lf 9731940489)) (node (lf 64325524299813) (lf 98966247473192) (lf 8560280150977884684358) (lf 64325524299813)) (node (lf 135804116066455) (lf 8264961099116549947444) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 122606687060006) (lf 8389615707) (lf 8389615707))) (node (node (lf 6789122479188201341064) (lf 13086851112) (lf 909824986230177828) (lf 6789122479188201341064)) (node (lf 138001260109979) (lf 981894680130830408) (lf 138001260109979) (lf 138001260109979)) (node (lf 70925010313305) (lf 1116994970491748410) (lf 70925010313305) (lf 70925010313305)) (node (lf 3227913) (lf 945863680263340100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3293511) (lf 882780298319003656) (lf 872488965)) (node (lf 10805780625) (lf 109964249628744) (lf 1062970469479317542) (lf 10805780625)) (node (lf 1646665) (lf 8043681221830785957916) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 117656066588758) (lf 1925227) (lf 1925227))) (node (node (lf 13624500363) (lf 3277173) (lf 891789696731217932) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 819734300642836496) (lf 1098979471933505592) (lf 11142328850567594819598)) (node (lf 123159128375440) (lf 1116998268757737512) (lf 123159128375440) (lf 123159128375440)) (node (lf 16712114419) (lf 1004393986301149204) (lf 16712114419) (lf 16712114419))) (node (node (lf 12013723795) (lf 105564056256576) (lf 7305712375291212873748) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 963865987970154542) (lf 129757136781400) (lf 93696104730989123407855654)) (node (lf 51133398278219) (lf 8265042163909842763828) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 105014769680426) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698127515) (lf 963877534318641198) (lf 107756703416356) (lf 14698127515)) (node (lf 68723570860061) (lf 113259899224142) (lf 68723570860061) (lf 68723570860061)) (node (lf 942115) (lf 981890279399964736) (lf 942115) (lf 942115)) (node (lf 3293461) (lf 1044957722384859206) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882786900221427845) (lf 3195219) (lf 1062942979674947592) (lf 882786900221427845)) (node (lf 1368103) (lf 136352529055820) (lf 1062977066817617962) (lf 1368103)) (node (lf 13490512009) (lf 8043744272225569259548) (lf 13490512009) (lf 13490512009)) (node (lf 15906717924) (lf 1004384089891045384) (lf 15906717924) (lf 15906717924))) (node (node (lf 85771571798154) (lf 3473789) (lf 8117333081340843999244) (lf 85771571798154)) (node (lf 1466419) (lf 810727106085814288) (lf 945866977925742652) (lf 1466419)) (node (lf 16309248211) (lf 8322121768) (lf 16309248211) (lf 16309248211)) (node (lf 16577781975) (lf 990873288258060308) (lf 16577781975) (lf 16577781975))) (node (node (lf 12147925139) (lf 107212853018652) (lf 1062957274131628052) (lf 12147925139)) (node (lf 35737953558581) (lf 1116991673835913268) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956933029675162) (lf 8043744285419708792884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 101161445589048) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 1008913530995081268) (lf 108857557303332) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 783712100156768284) (lf 1564859) (lf 1564859)) (node (lf 8929278100447367282850) (lf 8043744296414825070664) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 990907373118521426) (lf 3326245) (lf 3326245)))) (node (node (node (lf 22541129293831) (lf 3391835) (lf 990866690986704904) (lf 22541129293831)) (node (lf 22542605918217) (lf 119859854573658) (lf 9002902918560800620594) (lf 22542605918217)) (node (lf 129207314800843) (lf 819754091852234792) (lf 129207314800843) (lf 129207314800843)) (node (lf 1657395039200723048) (lf 1004413776705437704) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 13892706443) (lf 107212047712272) (lf 129751767810060) (lf 13892706443)) (node (lf 33538930286643) (lf 8265105194513416765456) (lf 1062958376864497732) (lf 33538930286643)) (node (lf 134155184259220) (lf 123153624596520) (lf 134155184259220) (lf 134155184259220)) (node (lf 113643491687329514818043960) (lf 122609103093796) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10268893319) (lf 963877533110681628) (lf 882796790993436708) (lf 10268893319)) (node (lf 106115288703129) (lf 1008908581313708090) (lf 106115288703129) (lf 106115288703129)) (node (lf 12839492372788972978204) (lf 8265042165009354391606) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 8657969217) (lf 122608700391484) (lf 8657969217) (lf 8657969217))) (node (node (lf 270351) (lf 107214598438966) (lf 134156257230884) (lf 270351)) (node (lf 1614019) (lf 6862999529118679597084) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 981897974504865868) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 15839518808) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3522881) (lf 1062926487000285192) (lf 1597573)) (node (lf 1826959) (lf 927847087293972544) (lf 1044926379994873894) (lf 1826959)) (node (lf 98531217821735768159698950) (lf 837755300919853084) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500509225) (lf 8265123242996786741326) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 900803498022609028) (lf 3309929) (lf 1062970467466051592) (lf 900803498022609028)) (node (lf 1053937981793255562) (lf 927825095786348560) (lf 8560172056890246201400) (lf 1053937981793255562)) (node (lf 13893198023) (lf 102259682132008) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 1004413776973873164) (lf 16309182643) (lf 16309182643))) (node (node (lf 1319057) (lf 1116999919636250640) (lf 81367887282196) (lf 1319057)) (node (lf 101716973740181) (lf 109961363914792) (lf 1099008064738984006) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 8264979113515059462196) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 114248065300118170422165562) (lf 1004413778718703654) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 828750302635278472) (lf 10939662376) (lf 1044932977064558628) (lf 828750302635278472)) (node (lf 1126004372998078618) (lf 109961364340808) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12987084341976450695200) (lf 9150485886046581620800) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3244301) (lf 1004423676336767044) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1044909887320260616) (lf 1409392645)) (node (lf 15100813457) (lf 1008916280780783688) (lf 828755795830571050) (lf 15100813457)) (node (lf 57730333745223) (lf 900805695703154716) (lf 57730333745223) (lf 57730333745223)) (node (lf 16040960235) (lf 1117012562677792858) (lf 16040960235) (lf 16040960235))) (node (node (lf 42333143932939) (lf 3424633) (lf 1044912086343516172) (lf 42333143932939)) (node (lf 11745419407) (lf 1008885487810969616) (lf 1099008063799459896) (lf 11745419407)) (node (lf 15034024080) (lf 963880277192015912) (lf 15034024080) (lf 15034024080)) (node (lf 16443547829) (lf 1004403881905946644) (lf 16443547829) (lf 16443547829))) (node (node (lf 14161436819) (lf 10939990092) (lf 9002812830075578630164) (lf 14161436819)) (node (lf 101717107957911) (lf 1116988375301029934) (lf 134156257230936) (lf 101717107957911)) (node (lf 104576584825608357357961242) (lf 927840484519936052) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056879) (lf 122607492366386) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 1116988376039227438) (lf 120952453562404) (lf 14698111115)) (node (lf 4362575901) (lf 1117010365533585494) (lf 4362575901) (lf 4362575901)) (node (lf 1990885) (lf 1116998269026631744) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 1004418179181199434) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3342675) (lf 8560090965708674318344) (lf 4765048839)) (node (lf 88859811120685952419553314) (lf 1008919577168183374) (lf 882803388063383602) (lf 88859811120685952419553314)) (node (lf 15638012041) (lf 8265123215508996046876) (lf 15638012041) (lf 15638012041)) (node (lf 1957999) (lf 1004393985495842824) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 3383707) (lf 7231952416195958210572) (lf 1140973579)) (node (lf 92487031301390908245950482) (lf 900799095412162576) (lf 120952453791804) (lf 92487031301390908245950482)) (node (lf 14832787653) (lf 113258019799080) (lf 14832787653) (lf 14832787653)) (node (lf 2039929) (lf 129752304967700) (lf 2039929) (lf 2039929))) (node (node (lf 99516071190661) (lf 819744752848519196) (lf 1044916484390453268) (lf 99516071190661)) (node (lf 66524816023607) (lf 100065759297590) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555817037) (lf 8265123228703135580212) (lf 53332555817037) (lf 53332555817037)) (node (lf 2023647) (lf 1004411580903374904) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 98966986260532) (lf 945866977925742628) (lf 88521223348365)) (node (lf 11806492703664705601592) (lf 864776894657396764) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258149) (lf 963880279742267464) (lf 7047258149) (lf 7047258149)) (node (lf 3326247) (lf 129756465717330) (lf 3326247) (lf 3326247)))) (node (node (node (lf 9740205138888510980100) (lf 3244381) (lf 7305793433487435923464) (lf 9740205138888510980100)) (node (lf 57727112241161) (lf 123158389456992) (lf 990889780731117618) (lf 57727112241161)) (node (lf 981897982089117834) (lf 927840484519739432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1657395039200723048) (lf 122604674023432) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7600842263877932630150) (lf 878301992559493136) (lf 882782498684698636) (lf 7600842263877932630150)) (node (lf 33538661834773) (lf 837755302798901276) (lf 1044942872669519940) (lf 33538661834773)) (node (lf 1761367) (lf 7379508373079091216430) (lf 1761367) (lf 1761367)) (node (lf 136905775554745) (lf 6376063012) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14429642899) (lf 107212853608476) (lf 129753512460324) (lf 14429642899)) (node (lf 864792845495992472) (lf 900825488791502912) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 15101304989) (lf 1116992771199991862) (lf 15101304989) (lf 15101304989)) (node (lf 17248821441) (lf 12818513980) (lf 17248821441) (lf 17248821441))) (node (node (lf 221199) (lf 864793393975787578) (lf 6789203551122010554406) (lf 221199)) (node (lf 1613893) (lf 7600869292068403839004) (lf 1613893) (lf 1613893)) (node (lf 16577798375) (lf 117655261069388) (lf 16577798375) (lf 16577798375)) (node (lf 3326259) (lf 1099000919389798492) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 7231790284410349322248) (lf 1597575)) (node (lf 6509830173) (lf 981891934036115520) (lf 9002893904764476096550) (lf 6509830173)) (node (lf 118210990497927) (lf 7896071240443822080028) (lf 118210990497927) (lf 118210990497927)) (node (lf 136904835915977) (lf 8265123247394833252438) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 3441009) (lf 666609713080860684) (lf 9597722763)) (node (lf 2885984269) (lf 83572548304912) (lf 909828285704781880) (lf 2885984269)) (node (lf 13893165199) (lf 102262098051112) (lf 13893165199) (lf 13893165199)) (node (lf 68727597867109) (lf 1004423672578670604) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570224147) (lf 107212853936156) (lf 81369766330388) (lf 5570224147)) (node (lf 101167217918100) (lf 119856968712232) (lf 1062970471895236682) (lf 101167217918100)) (node (lf 66526426882121) (lf 864790089602433076) (lf 66526426882121) (lf 66526426882121)) (node (lf 16846250171) (lf 1004423674323501094) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378251) (lf 810743601377476654) (lf 882806686598234148) (lf 1946378251)) (node (lf 4362575931) (lf 123155503644748) (lf 4362575931) (lf 4362575931)) (node (lf 1153045214564941984) (lf 105560633081920) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3457297) (lf 129757338959940) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 6789149491433807593480) (lf 4630683653)) (node (lf 352291) (lf 113260637044812) (lf 990885382684377130) (lf 352291)) (node (lf 48933166948361) (lf 1008892084881031196) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943819) (lf 136347764326512) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167489029) (lf 3539321) (lf 6789149493632830849036) (lf 5167489029)) (node (lf 131403384971407) (lf 7379508356586416799760) (lf 1044942872669356092) (lf 131403384971407)) (node (lf 63228026183699) (lf 1117002666804314152) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147447) (lf 891794096455729172) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243022086335799314) (lf 117660831645782) (lf 9002839851673342902292) (lf 1243022086335799314)) (node (lf 100617327796375) (lf 864790094702706740) (lf 1099008067020685416) (lf 100617327796375)) (node (lf 121510733439131) (lf 98963563315252) (lf 121510733439131) (lf 121510733439131)) (node (lf 974959) (lf 1004413779524010034) (lf 974959) (lf 974959))) (node (node (lf 33537051025421) (lf 878301994975412276) (lf 891820483057057828) (lf 33537051025421)) (node (lf 8389107765) (lf 1117012564556841050) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 1008916274136842312) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 1004423676739420234) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3473751) (lf 7231952413996934955016) (lf 13355786375)) (node (lf 127005875364007) (lf 113260637421646) (lf 1044932977064640562) (lf 127005875364007)) (node (lf 43435877294091) (lf 1008892086760243228) (lf 43435877294091) (lf 43435877294091)) (node (lf 7584210991) (lf 828737104602660872) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 3506559) (lf 8117396131735627300876) (lf 5301723147)) (node (lf 133602945179827) (lf 963849490866470928) (lf 1044956066809086012) (lf 133602945179827)) (node (lf 14161584277) (lf 1117010363385823272) (lf 14161584277) (lf 14161584277)) (node (lf 66528306077785) (lf 122607492284452) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10537312389) (lf 864780749122306076) (lf 1062970468271357972) (lf 10537312389)) (node (lf 66524279119913) (lf 1008906382290452534) (lf 66524279119913) (lf 66524279119913)) (node (lf 51133398229021) (lf 1008905280094470196) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067577) (lf 101161445818424) (lf 8658067577) (lf 8658067577))) (node (node (lf 720662262378037388) (lf 100066497495094) (lf 127550328864804) (lf 720662262378037388)) (node (lf 12953526433) (lf 963856087935942684) (lf 12953526433) (lf 12953526433)) (node (lf 15906709733) (lf 981894678251782216) (lf 15906709733) (lf 15906709733)) (node (lf 3162411) (lf 120952655151192) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205152083120300036) (lf 3408225) (lf 9002893888271801679880) (lf 9740205152083120300036)) (node (lf 57728185999369) (lf 10939760752) (lf 9003001997752602951730) (lf 57728185999369)) (node (lf 51132458688581) (lf 98963563118632) (lf 51132458688581) (lf 51132458688581)) (node (lf 7852679219) (lf 1044957718224109576) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224988445433233416) (lf 878307490117713936) (lf 8560181039900245147660) (lf 1224988445433233416)) (node (lf 64324987412501) (lf 927827295346475036) (lf 1062977068562448452) (lf 64324987412501)) (node (lf 65426915254343) (lf 9150395804158429397038) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905641238713) (lf 127550328922148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 7896026202252887867526) (lf 95668450738216) (lf 93464394285092) (lf 7896026202252887867526)) (node (lf 1116998273120780440) (lf 981890282084319296) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 778331) (lf 8265006138411358617658) (lf 778331) (lf 778331)) (node (lf 3219847) (lf 127558314950716) (lf 3219847) (lf 3219847))) (node (node (lf 1319067) (lf 927848738104918074) (lf 828753594928267302) (lf 1319067)) (node (lf 11953940559313576148996) (lf 810733702350274588) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16040911015) (lf 1117012562409111628) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 134156257230943) (lf 3506487) (lf 3506487)))))) (node (node (node (node (node (lf 90119) (lf 3506491) (lf 6272523563778688778248) (lf 90119)) (node (lf 1269911) (lf 107214866874426) (lf 8117396146029278461990) (lf 1269911)) (node (lf 1630279) (lf 9150404801462079504412) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 136347495825484) (lf 1908841) (lf 1908841))) (node (node (lf 110511187370117) (lf 3539297) (lf 1062960571861254152) (lf 110511187370117)) (node (lf 90068884532267569981440010) (lf 783709907710230544) (lf 990893079265771576) (lf 90068884532267569981440010)) (node (lf 1495245658989871116) (lf 963870381587218472) (lf 1495245658989871116) (lf 1495245658989871116)) (node (lf 16846332147) (lf 1004393985764278284) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731956877) (lf 927848735286345744) (lf 129751768039436) (lf 9731956877)) (node (lf 64325255864357) (lf 1116978479696379932) (lf 1044943972181147718) (lf 64325255864357)) (node (lf 103367511432038389123694614) (lf 7379517383576880857140) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 1153058410315186360) (lf 1004396186532397094) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 101715631349909) (lf 107215269134376) (lf 97860561813540) (lf 101715631349909)) (node (lf 94905178124558541550600218) (lf 109961363947592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827031) (lf 900822187572265018) (lf 1827031) (lf 1827031)) (node (lf 3350935) (lf 1004411581708681284) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3211591) (lf 801715503818375176) (lf 1597587)) (node (lf 10805813393) (lf 1116999922857476160) (lf 1044926379995103270) (lf 10805813393)) (node (lf 8486430125394151096454) (lf 900805692481929244) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117020816129425608) (lf 9150593984532266614870) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624270987) (lf 3424627) (lf 828739301008506892) (lf 13624270987)) (node (lf 164930770993164) (lf 702640711807500304) (lf 990893079266000952) (lf 164930770993164)) (node (lf 15101190289) (lf 963875879145439272) (lf 15101190289) (lf 15101190289)) (node (lf 13724918087124272316468) (lf 81370236092436) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10403094675) (lf 107214464548916) (lf 747678906030800916) (lf 10403094675)) (node (lf 1499191) (lf 810743600639279150) (lf 129756465659986) (lf 1499191)) (node (lf 1549304248486510664) (lf 900818886621462580) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 68727329235005) (lf 882798991828877354) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10537361555) (lf 900815593925050414) (lf 1044936275599491108) (lf 10537361555)) (node (lf 68723570860085) (lf 1008919576429985870) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 8043744292016778559552) (lf 942183) (lf 942183)) (node (lf 3178773) (lf 108858027212870) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3490127) (lf 1062940780651659272) (lf 10000375941)) (node (lf 3557105701) (lf 10939662412) (lf 1062958375119667242) (lf 3557105701)) (node (lf 128106595147973) (lf 8265069172313467502620) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 134155384815679) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 702640716170477700) (lf 3391869) (lf 7305676342096147333132) (lf 702640716170477700)) (node (lf 12886327440) (lf 8264952072126085890064) (lf 990900775847247932) (lf 12886327440)) (node (lf 14698602707) (lf 123151745384488) (lf 14698602707) (lf 14698602707)) (node (lf 16712130743) (lf 1004418175557320724) (lf 16712130743) (lf 16712130743))) (node (node (lf 99516071190675) (lf 136352529318008) (lf 1044916484390223892) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 981883685014552628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138003407790235) (lf 8265069185507607035956) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105583) (lf 1044957721042681906) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 927848737702264884) (lf 1098986069003108388) (lf 85837127663781805736280084)) (node (lf 516151) (lf 136349643374704) (lf 516151) (lf 516151)) (node (lf 1925283) (lf 8043708267617806041160) (lf 1925283) (lf 1925283)) (node (lf 3195173) (lf 1099000918181838922) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13356032135) (lf 3293529) (lf 882780298319200264) (lf 13356032135)) (node (lf 1035927981061849222) (lf 1117010368419266646) (lf 9002893911361545863218) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 900815587817930792) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 891787499385962504) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745239183) (lf 107212585435152) (lf 76971720015884) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 79173159321616) (lf 134156257230908) (lf 8929061900174174208146)) (node (lf 16443285653) (lf 119855089664040) (lf 16443285653) (lf 16443285653)) (node (lf 113643749955258445950943320) (lf 108858027065380) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3691175955) (lf 85767007789084) (lf 801731996492808228) (lf 3691175955)) (node (lf 106115288719513) (lf 900822190256619578) (lf 106115288719513) (lf 106115288719513)) (node (lf 68725718491165) (lf 1116991671956865076) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658034785) (lf 129757338861624) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489035404) (lf 1008906383028650038) (lf 1098999263142838308) (lf 990879889489035404)) (node (lf 581699) (lf 85770228793372) (lf 581699) (lf 581699)) (node (lf 16443547845) (lf 109959485194312) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 15838412863) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138821) (lf 3440961) (lf 7305541231908302716936) (lf 1138821)) (node (lf 1237135) (lf 900827140743299136) (lf 882796790993616934) (lf 1237135)) (node (lf 98530627489893313900199942) (lf 8264979100320919928860) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66528037642313) (lf 8265105228598277226574) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900799099506311300) (lf 3178857) (lf 129751499603976) (lf 900799099506311300)) (node (lf 129205167022219) (lf 864774701003046928) (lf 7453367412465659838520) (lf 129205167022219)) (node (lf 43435743043599) (lf 100063880069160) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577880243) (lf 122604942229516) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 1008913528579162128) (lf 747678904554389524) (lf 10805715085)) (node (lf 64325524299797) (lf 100065759117352) (lf 1062970471626801222) (lf 64325524299797)) (node (lf 1108007568553951430) (lf 819754095744565300) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 882796792805621798) (lf 8389615675) (lf 8389615675))) (node (node (lf 720660063086346376) (lf 113262784528424) (lf 945853783786012708) (lf 720660063086346376)) (node (lf 138001260044443) (lf 1008916277895102536) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555800609) (lf 900825483691229248) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260681) (lf 1004418178778546244) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 891787497707962376) (lf 1409359877)) (node (lf 12953329817) (lf 927851487487967304) (lf 1062977066549182502) (lf 12953329817)) (node (lf 48933166964805) (lf 8265042150715703230492) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449960523) (lf 1117010363654537302) (lf 7449960523) (lf 7449960523))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 945832893064970252) (lf 7453250302387237781643)) (node (lf 11745452199) (lf 900799095143464976) (lf 1062970470687277112) (lf 11745452199)) (node (lf 13826064528) (lf 105561438289960) (lf 13826064528) (lf 13826064528)) (node (lf 16443662517) (lf 801722103908155412) (lf 16443662517) (lf 16443662517))) (node (node (lf 14161207443) (lf 107215269855296) (lf 7748434233061047418900) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 981880386479669294) (lf 1098999263142838360) (lf 93696104730989123407855638)) (node (lf 67626206978123) (lf 900818889037381684) (lf 67626206978123) (lf 67626206978123)) (node (lf 14020102025499227422780) (lf 129757338746922) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627475) (lf 1008901984982138926) (lf 108856349261860) (lf 12550627475)) (node (lf 4362575925) (lf 981902376712224854) (lf 4362575925) (lf 4362575925)) (node (lf 106994141370981130044981282) (lf 1008911877969543232) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326229) (lf 129755660410950) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1105927) (lf 3227987) (lf 7231925392399170682888) (lf 1105927)) (node (lf 30239724216359) (lf 10939760716) (lf 828760191998033970) (lf 30239724216359)) (node (lf 128106595147913) (lf 8265105201110486532124) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941738) (lf 74773166325768) (lf 1941738) (lf 1941738))) (node (node (lf 85771370446980) (lf 3506557) (lf 1062942979943383052) (lf 85771370446980)) (node (lf 32439284441139) (lf 819734302119346192) (lf 129755928674364) (lf 32439284441139)) (node (lf 14698569875) (lf 963883575726948392) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 1004423673115541524) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657349) (lf 783715955829489692) (lf 1062958373643272212) (lf 86321931657349)) (node (lf 31339772813353) (lf 98966248063028) (lf 31339772813353) (lf 31339772813353)) (node (lf 9224371956933029609626) (lf 8265105214304626065460) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 122607895019576) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 107214464221236) (lf 1044943972181000228) (lf 86322065875085)) (node (lf 1564855) (lf 810733698323644444) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 8265105225299742343240) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 1004423677276291154) (lf 3162407) (lf 3162407)))) (node (node (node (lf 22541129293829) (lf 3473755) (lf 1044909887320457224) (lf 22541129293829)) (node (lf 57727112241189) (lf 1117012567442522202) (lf 9002920932959310135346) (lf 57727112241189)) (node (lf 120410416439435) (lf 864790088797028392) (lf 120410416439435) (lf 120410416439435)) (node (lf 1657395039200723048) (lf 945830694914506760) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11745222791) (lf 783715955024183312) (lf 1098955282677465100) (lf 11745222791)) (node (lf 31339638579237) (lf 85772107841564) (lf 1062960575887786052) (lf 31339638579237)) (node (lf 134154513055892) (lf 136347495825448) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643749955258445145505848) (lf 115455096930340) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12282175639) (lf 981891931620196380) (lf 91265370996772) (lf 12282175639)) (node (lf 136902151184565) (lf 102264782848058) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305051) (lf 963870383332311094) (lf 15101305051) (lf 15101305051)) (node (lf 8657838145) (lf 122608834625596) (lf 8657838145) (lf 8657838145))) (node (node (lf 516129) (lf 1116999922186387510) (lf 765703200144965670) (lf 516129)) (node (lf 1630403) (lf 7084360458003596869660) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1008919572671742028) (lf 7047274535) (lf 7047274535)) (node (lf 3522863) (lf 134155384815704) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 666607514057605128) (lf 1138823)) (node (lf 8191210140627507527822) (lf 927848738507571264) (lf 129753512640550) (lf 8191210140627507527822)) (node (lf 118211393167559) (lf 7379562406379015110684) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 981897976786665550) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 1138699) (lf 3285391) (lf 1062977064535916552) (lf 1138699)) (node (lf 1053944578863022218) (lf 963853892805378064) (lf 1062957276547547192) (lf 1053944578863022218)) (node (lf 16040714443) (lf 927843783054671912) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 1004418175020449804) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 89619862355984) (lf 882786895388770324) (lf 1204243)) (node (lf 134702591025331) (lf 10201169960) (lf 1062964974337015882) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 9150422829054728552500) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315739) (lf 1004418176765280294) (lf 16846315739) (lf 16846315739))) (node (node (lf 828750302635262088) (lf 13087146024) (lf 129754317864996) (lf 828750302635262088)) (node (lf 1126004372998013082) (lf 113259898847308) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 12987084341976450662432) (lf 900825486912454720) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3326221) (lf 1044942872669577284) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2483134469) (lf 3260747) (lf 129751499177992) (lf 2483134469)) (node (lf 15101075617) (lf 109964249923656) (lf 8560118005998136262698) (lf 15101075617)) (node (lf 48933166964745) (lf 927827290380402716) (lf 48933166964745) (lf 48933166964745)) (node (lf 16846266603) (lf 1117015860944175200) (lf 16846266603) (lf 16846266603))) (node (node (lf 1946296333) (lf 3449251) (lf 129751767613452) (lf 1946296333)) (node (lf 16040452263) (lf 79172353720336) (lf 891820483057057852) (lf 16040452263)) (node (lf 1728595) (lf 981894675969933352) (lf 1728595) (lf 1728595)) (node (lf 1117027414004498612) (lf 122605479100436) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 7748434236364146507923) (lf 13087473740) (lf 828743699323617300) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 95667713179694) (lf 1062977070173061212) (lf 135802102669491)) (node (lf 104576584825608357357895706) (lf 963869282075770932) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056863) (lf 882803389875388466) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 1116999921649516590) (lf 127550328635428) (lf 14698373275)) (node (lf 8389140541) (lf 117657945735254) (lf 8389140541) (lf 8389140541)) (node (lf 1876163) (lf 927851479636213832) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 111057050468426) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 1062947377721524232) (lf 9597689991)) (node (lf 88859811084653856798556166) (lf 1008919579315667022) (lf 909824986230259762) (lf 88859811084653856798556166)) (node (lf 1044945627757707400) (lf 981870488190664732) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211051) (lf 765686709819359240) (lf 7584211051) (lf 7584211051))) (node (node (lf 1140973575) (lf 3408255) (lf 7453313345080875483148) (lf 1140973575)) (node (lf 92487031319405306755432466) (lf 8043681215233716191248) (lf 127550328864828) (lf 92487031319405306755432466)) (node (lf 16443482323) (lf 981902372551442472) (lf 16443482323) (lf 16443482323)) (node (lf 66528440393833) (lf 129757338566676) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876933) (lf 878301993364799516) (lf 129752304910356) (lf 10268876933)) (node (lf 66524279136297) (lf 927841588997636150) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725987057755) (lf 981883682330198068) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023615) (lf 1004413779926663224) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 107214464319540) (lf 129755928674340) (lf 121506840682645)) (node (lf 96718788228421268288241696) (lf 900805692213231644) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852564549) (lf 8265123239698251857992) (lf 7852564549) (lf 7852564549)) (node (lf 3375401) (lf 129757339074642) (lf 3375401) (lf 3375401)))) (node (node (node (lf 79791760605864921497911300) (lf 3277149) (lf 882780299661443080) (lf 79791760605864921497911300)) (node (lf 31338833158153) (lf 1117015865977405536) (lf 1044932977064869938) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 963869282075574312) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 202318730371176) (lf 990866691188293640) (lf 202318730371176) (lf 202318730371176))) (node (node (lf 1187857) (lf 837759150552727568) (lf 8560172032700990390284) (lf 1187857)) (node (lf 64325524299827) (lf 864776900563173404) (lf 129755526135876) (lf 64325524299827)) (node (lf 48934106587207) (lf 810743595539005486) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 14965997604) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12282159239) (lf 1116999920441557020) (lf 1098969576328445988) (lf 12282159239)) (node (lf 1116998273120780468) (lf 105563317436480) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 123160135155868) (lf 1116992771468492854) (lf 123160135155868) (lf 123160135155868)) (node (lf 141303889002688) (lf 14965997628) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 188431) (lf 878307492936286266) (lf 801731997163995174) (lf 188431)) (node (lf 11953940561512800755778) (lf 7896017197248293535772) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 15638257863) (lf 1117010363385823308) (lf 15638257863) (lf 15638257863)) (node (lf 3424565) (lf 129757942186079) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 1062930885046861832) (lf 1204363)) (node (lf 4362346513) (lf 1008911876090232867) (lf 1062958374851231782) (lf 4362346513)) (node (lf 127008023109831) (lf 8265006121918684200988) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835899593) (lf 981902374027870294) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403029131) (lf 3457393) (lf 7231790286609372577804) (lf 10403029131)) (node (lf 4093992973) (lf 1116976280136253456) (lf 8117477220718175928376) (lf 4093992973)) (node (lf 16040714383) (lf 1116994970222805032) (lf 16040714383) (lf 16040714383)) (node (lf 68727597867061) (lf 1044957718492545036) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570256915) (lf 13087473704) (lf 1044916484390027284) (lf 5570256915)) (node (lf 134152768102578) (lf 123155503644712) (lf 1062977068965101642) (lf 134152768102578)) (node (lf 66526963769417) (lf 7896071253637961613364) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846119099) (lf 1044957720237375526) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 819750800632234030) (lf 891813885987192868) (lf 3959660571)) (node (lf 35738222026781) (lf 10201464908) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 1116998268757835840) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 1099000917779185732) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4630814725) (lf 3490125) (lf 747672308961034248) (lf 4630814725)) (node (lf 417827) (lf 113262784528460) (lf 1044928579018129450) (lf 417827)) (node (lf 57729259970569) (lf 85769423781916) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 14965792804) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167620109) (lf 3187075) (lf 747674507984289804) (lf 5167620109)) (node (lf 8781505959233624260750) (lf 810727102864588816) (lf 129755525972028) (lf 8781505959233624260750)) (node (lf 12470512453668972421186) (lf 109959484866600) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7986667575) (lf 1004411578487455764) (lf 7986667575) (lf 7986667575))) (node (node (lf 1243022085866012676) (lf 119859854901338) (lf 891794094777925652) (lf 1243022085866012676)) (node (lf 135801968418967) (lf 900818891721736244) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003542139083) (lf 1116991671688069172) (lf 138003542139083) (lf 138003542139083)) (node (lf 909407) (lf 1004418177570586674) (lf 909407) (lf 909407))) (node (node (lf 33537050976269) (lf 837768497676632116) (lf 945863679390810148) (lf 33537050976269)) (node (lf 68723570810909) (lf 119856968990810) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 109958679593032) (lf 1892547) (lf 1892547)) (node (lf 3473695) (lf 1044957722653294666) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 828737104132898824) (lf 11208351879)) (node (lf 127005338427527) (lf 113262784905294) (lf 129754317946930) (lf 127005338427527)) (node (lf 58829979623499) (lf 1116978477548830748) (lf 58829979623499) (lf 58829979623499)) (node (lf 7449731119) (lf 1004403881100640264) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 3539327) (lf 8560117989505461846028) (lf 5301723143)) (node (lf 133603213615283) (lf 981863889644388368) (lf 129757136781372) (lf 133603213615283)) (node (lf 16443400341) (lf 117656066375720) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077753) (lf 122607894986788) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12147990677) (lf 878307490923020316) (lf 1062977065341222932) (lf 12147990677)) (node (lf 66524816023593) (lf 100065759592502) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718605853) (lf 9150593965840568942644) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658067569) (lf 122607895248952) (lf 8658067569) (lf 8658067569))) (node (node (lf 8117288054694580748428) (lf 107214598144054) (lf 15838412836) (lf 8117288054694580748428)) (node (lf 17248559289) (lf 981870486713860124) (lf 17248559289) (lf 17248559289)) (node (lf 16443580645) (lf 1008916275210747976) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 122610311200856) (lf 3326251) (lf 3326251)))) (node (node (node (lf 84122371432583) (lf 3440993) (lf 891787498916200456) (lf 84122371432583)) (node (lf 10920940896786378440712) (lf 13087244400) (lf 1062977067354488882) (lf 10920940896786378440712)) (node (lf 42336231399437) (lf 1116991671687872552) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255332403) (lf 129751499661320) (lf 8255332403) (lf 8255332403))) (node (node (lf 1224996691971784716) (lf 900827137522073616) (lf 1062958373106401292) (lf 1224996691971784716)) (node (lf 33538930286629) (lf 963856092365504540) (lf 9003056050843736145988) (lf 33538930286629)) (node (lf 48934106488855) (lf 900815588086579246) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185273) (lf 127558314950692) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84122774184073) (lf 100066497314856) (lf 990885382684229668) (lf 84122774184073)) (node (lf 1116998273120764056) (lf 1008911879848591424) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 778327) (lf 864793390553235514) (lf 778327) (lf 778327)) (node (lf 3285391) (lf 15838470204) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 963877535123947578) (lf 7231952430489609371686) (lf 1319063)) (node (lf 11953940561512599404548) (lf 9150395794262824747036) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16577781959) (lf 119855089664076) (lf 16577781959) (lf 16577781959)) (node (lf 3522871) (lf 134156258107508) (lf 3522871) (lf 3522871)))))))
set_option maxRecDepth 524288 in
private def p36833 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ebe40487aea7e7120c80a53f18b7616f439053478c064d1a9f7c3cb0eea08dc1f053ed8aae2c729f5c65d0792036415553e98ebe1c342ad93e78e5e4f9633993e3918e232444d43d98ec20f0c11183b707b14f8632e8672a7bf1d8c1eb53dd8af61dac2ca53db8bba47129ecc7f10f4d4f5e1f785890b0e10aa9eac6f70dfe1d629e9c2bf014e03cc23b47f1917e1fc20cbd1c50bb24c020c9c19303fe065a9e8c13509a50cbe1e3832ea79f1e2c40d539187864e429e6c03307f509961208067056e09929e5c333268d4f260518474a78f06b40d48474a78b161c3298029034e085a9e1c8d50fcd4f062bd8595038a4efe43e87b391921eca9dec22f277705c40ca538f8d7a4e3a9dcc76b0af6196c24993b78cea03469af8840819b033400780d0a76b090413253b3814611da9a3c241268d4ec6320847708e6008438b85cca75f177c37e8622a75b07d407f53ab834214da9d4c65d0ce94e9e32e824f05594e960518478a7471c5c266854ca74317749ccc6390c994e5e2bd8223272216549c9c81311072214441539184460f6a9c7c3c7049e197415681f706614e2e023802b00514e1e0b7822f06ce06529c2c713034a0e129bbc5830aea1672953c585079a1c7c3ac52a3809610120f3c695026a0b920f2c1e503fa079a94ec5d504954a662f880550825494603b88258f8e1e2e460878a8f07043422a808e8e131c2495485dd25551dfe020810d01911c269cb87088ef7044406547098efe417c948843f104a1dec94e83e90b9e1c243e5878310420ff2384c77f20be468c13d8239104a4e4c95685cf271d1c1638487450e09209601891a28ef74e2c2db85b30ef60f9c94c849508ed1dee9cc938b0efe417c21f925110321dec41285b70b664e4423b52518b9e0ff291ad35b10311dfe8d1877f24a2436c05093a5246949468d1913985424a121fbc3e507ed1eae2db85b1089a109a3bfd393255a4e1c8d187ab0efe4e623d5c5b90b6e0c4417d913924a2010c09480288eff4e8c9c992ad0b6e16cc9c287c50ef6212c3bf80410086436c89c847f09064a74953937708f11dfe9c287c90efe1eac8d1803f270e16e42db8029022e4a8c09f9138a547045c3e5878310421f143bd884b07ca4e4c95685cf025204ac92892a30cfa130c1fe84f527414e168d1803f04724e1c2e7824b270a48d414e90db272b01049ca53a3a34600fc1f28239270e4e4c95685cf2746010402190db22720c449bf88210f061f2c125829d270a48d29d1d1a3007e08e49c39393255a173c2dc85b700520ffc41087830f964e9491a938504960c449d153a585364a129d1c2fb227204a492843ff87ca0ffa9d0c5b70b6210b4218842925314e7e1128190a70f4e1c8d1803f27314e7606381cf03aa085a9cdc10b01294e1e9c391a300b6481411d9393255a173c137938fa71e092a9c3c05d25324e1c9ccd291272f179495553958216032a9c3c7cb0f0620841f385cf08620ff23eed3870fb94e4e2f192aaa70b16e42d8826f27094e462458495253217b40298410a71f0c34942538d8da205ec1a2538b815a028c91a90db053a468a9c4c113011d4e0e04f9382906720cc9c3c8bf10314e1690282af04c94e0e00b800f013a04340469381830a05fc10b537f8bae00f41ff537d8d261c7c173537b823605029bcc6d102f6144a9bbc52b0a724a8c9bac3eb0cf6046c26253738f924dc644b87aaa6df07ec43688c90f794db637986f90eb14dae0248404812b02840634093812a0034049535787e24d5a9b4c5f90672018c1335367a6ca061c0b153658056085c0c08162a6af1914056847680e31c741c9406f81420abc14a402b824e049410b400581ee036c0378071000a4d5c018802f00560344065809f0146193c781912123ae139c0ed84dd02a647b48dc91e523b2152c393852d177d4d5e01980310c9e47129a8c50d0da542e63f888bf115100160198031005a00bc0159351213a42ac85b83ed0bca10142738445217242c485685d10dba17b49ab8004a53f162433484a08fab091418c929e8f0f1e1c3ea47d38fa620b643c882ca6c70abc16253618e8219d4469935f91aa22629aec8bf10654d6e3bd8824a6b322fc3ee5357905a186c3c18894912305c410b48518efe2142002c005000217b4208477d8efa22429a9c5e126a5209e3be8826a6ab20d4459884ea6a300cc018802d00564d44855935321691f4646087d0a6a70fb4228840490731e0c41c5351a156178485a47cf917e1f3a9a7c103269b22043cec8a10f39194e0ba81790051193e32985b30c9d4d2e0bb817300514d260b6816b00514d1e0338266a543200446a88c49ad30f0c1ec4c8d862a04a41724c8399060d6c1a683591919320e6418d69069e32b2641c35106ba320a94fc1290d160b92949c1ff040e078a947d28f252611fc94f528f8902120c9475253835206b423c524fa54211fc94b50d1840208240f1507fa1da120c96f42ef886210fc21d907e85db0bb4177924e85e3434485482fb21dd0bbe17891bb05de4982176d25306060bb417f919885e30bc41839186a49f493c929d25305ee0c348c25253a3560bcc929524fa336493c17d928ca68b1d2c3a4934380be018c10b43f987ca0fe2800d343200200b4018909ca0034d0c80b803720014d0e01780350076400a9a0d10709064cb299fc22307ad) (ReplayFast.packedGroup 6 0x7ec44553df81fe19cc3d0c7a111494f4e02080c7279b005c04553c18bae51829d8c22528e14eae20b851491431c34450539d913e19ca9cbc1350d2a0b9a0e2c21903894e3e023939ca67f0fc4a17529d848251ca46fc4392831237610e93c091b70fc49e948d986ae4e3a46bc24128b523563af93e091a70f0c9cb48c98b0a5132463c3d1288d230e019940291830904a1d48bfa882509245bc3c327bd22ce1f293cc914315f49d5488584724a7243cc3f127611e0e020878280df090c03743db87860f6a155c3c905550a1e11e828688d70fa423545958af61652206c3e70819104e1f3841286630f1c19842598476096212ac23b04a9095e11d8256855b0f24156432d878e0cb2125c23904950b5e11f82d690e30f0c99f43d787860f5a1eac3c307a90fee1f283fa902f00f41fc44c387d6130a207c3e7081d10461f38410882b0f9c20a44bf87d612fa260c3eb098114ce2be85328a6f15f429b44918b0212423d2c8170f49048e40b8122902b205c40a47ff902e1ffa3f7c8170fdd1f9640b87e48fb7205c3ed47a1902e1e820fdc88503f51ede44287b6907f221441f4847910a211a404c88510e11e7e442879e8017202400547cd90121f323cbc8090f2d1e4e40487928feb20243fa478190f21e02433c87910cd214e43c8852913f228444f484591422112418c8a110611f8e45087e28d0722dc34147f7916e1fda42dc8b710b51e164648784915b2324463486d919221b241ec8c91079200e46488028fc323243f047c391aa1f0a3d1c8d50f4521ae46a886a90af235442b484191aa2102400c8d510011fe646a87f8912f225c4564877912e21da432c89710c921d64598874906b22cc41a479591661e52430c8c110c11f0645f87c08ef322fc3bc484b917e212a3a0c8db0e81229e46f8740911b235c3a0488b91ba1d02444c8d90e811f0e46987408e2b230c38a4683914e1a0a2d7c88b0b5d1f0644485ae8f7f22342d741fb8f8207ea3ddc7bf03f51e963e181fa8f471eec0fd41238f4a048a3c2c7a30245002e3c2800a8f031e0400547798ef2002a1c2c3c507090e1e1e283868a6b15f429a45078afe141a282c57f0a09124e2c0849288cf0fa4233446987d211a2262c3eb0989164e2bd85928b2315ec2c8545d84865172a28c22328a1509e2c19426a83f0904a0f53fd8b0e4ff2a15c24328554f6e2f093daa797180c9e5547b84424f729c8c76f27214f1e1f893c6a7930fc49e453d18d2a4f429d2c3f127494dfe1f2937ea6ef08ac9bb47ab80ba1eaa9bec24526f94e161e29384a7670fc49d9529987ce4a62951c3ed25454dae1f6936aa74716149d14071879a01c215fc3d1057d12862c484a08523090c148429584860a52149c243052510161f684048a9316142a4447b87e211ea23ac3f108e911ce1f88472991b09146464343879e0d0a1a3c3cf068d0d261e7834887330f341cc4393879a0e4a1c8c3cd0721099e120826684c709041314269848209a214bc243052d0b8612282e085cb091417244d387e6134a130c24104c110a61f784288a2f161c28b45158b0e1452289c5870a250d161e7834485d3091417442e3848a0b8a173c24505cd0a66121829888570fbc215442787de109a211c3ef084510961f7842488ef0fc423b447987e211e2287c5870a1d14462c3851087c30f2c1f0459d8b0616722a8c5850aa115362c2854c8a9716142a5454f8b0a153a929c3f124a5515e1f79456a8a70daca29540d848650329bcc58726f1079e12281e6a71b0f3c9c6547980924d4a9b4c24126d151de021942102c551d62ef86b6a8e74d1c13385f908ad51c60a9818e84cb180c13247bd8f7a07eaa37c03d07f951b69fa83fca8d7046ca1b54698bbe188ca33c5bd0d6d1f6645b87d88ff722dc3fd546580be085aa31c1ab03b9518635383fd104222baa2fc119286d517615880a50529516e02f80ef2769516602d806708ad515e0338603085503be07780eb00510ff61f283fca8ab16fc00e93b4a8a70f3c363816f068951462bd876f0b25506ea0d8b14a89f086c1cf819f038d51360da80e3042d512e2ee8626a893087444381c70f73205c3dc542d844650b20e2c0b7275a0712a23c28b0725165e2bd8596a88b17e43134341879e05bc1a0544390fe22d645b88b4a88351045898355161d51061ab835f16a150fe2fc8622a87b016c021808aa8770abc1495439960e0ea45b8543787ca00f409f93f507f950d61f983ed09dd50ce611839d182550c62c386cd08361452a17c457092a10aaa16c57b0ede164c9c98d68a8570fc432285cca853011c04a4395879a0e52a13c2310b391f7e40487dea84b2d8459183531705508e00a801d0115508600c808aa83f016c133541d8c0217f43ac42d5847e0b52a0dcb5306a62dd2a0cc5ed00a6505e30d8079112a1e4643c8790a82b08b40ca5413848217e41315411879608bc1f0535f81b20f1c32e876b274e19d43f3d35f0fcd0e5e1e68396a81f06ac0f1540d8c8a02b414b540b8eba1a7c39654098ba6186aa03c6670cc61732983c4f70a4d4bd622b849b08554ba698392f508724ba2983c43f08664c1aa02d109220211f487c5403887e174c1fe54018e9a1d0c38353ff8ebe1cb29fec1710a254fee240847f25f54fe60fe8207031d208643c8820a7ef07f410381948f5b21e43d653f59046)) (q (ReplayFast.packedGroup 6 0x158c2aa8c58ab17131c2875589ab1215842b28afaab132e8c2b18b08a683057c0ee52f3a6824bcaac3c4550c5156163b1870d0ab653daac1c3cd0356085aac0c1ab072d553e0b4954eaaff0bacaae82ecaafb0284abdc63b0529528e11194a2aa83159c3af821d29fe5504a61557984321d7ca94c0b92a0118ae3e195288c5318a42d8862aa75b08643cf87b7275955dea7f9575a69a03faab9c76b04422d32ab8c14902ae00a23ddc7bb01fd55be02080c6aadb131c289556b80a20962ab4c21d29fd559e386872e900f201c0e35565aaca316c2b38e02aacb15942b08c40aac7010c0465385859e4e12ab0c2cf0709557e4518672aabb04a4170555b90024e12aacc17b0a29555e0b88514aaab513439654c38ec2530aaa9d44d0b2955461f983f10a95553e35f832eaa9b21ec2ca554b8032058aaa4c75f043202dc9ef55478f4a2122aa2c1b1042d550e3dc81c8900f1edc40354cb833e1c3ca6581c8aa83220439d939caa7f0f1440087a3070a05941668344aa7b131c9bc41a383460e123cbc797104554ee39d872eaa73186ca9bc77d103554561e69514aa6b010ca128028aa670a8481b552b8312010ca8dd4250115484e836921304da46d2a4dc4b709dd359e40481a10e1a07ec27d85349ac741c490b826d2371357e0b781909ab306b42b881e29aa7216c43f4d4b85060e5a69fc89f0ce134c6436887c9a470894a8d4d1786ce4fba688cd69039233f63db881298ff036c07f4bffa9c60ff25a6c65b01b64f7a4e8c9d11ac6357c2538d4b0cb631fc691876d17fe2d34420952897ff27446b18c7f1a461db46af84a71a96196c33988a5102a52a41db8d66969b31fc6918b4d04362ffc0f68d6313a2357c2538d4b0cb634fca4d84930922354c203845908b605c46ac8515035a15c43a6854e98ff27446af8d3f094e352c2548d31046a160c6b183cb0582042467e8c7f0792038430986711146226442393c3293654649d382ab1aa63564688828502f6345c0db8216a85f03149e24387833e0e1a6afcd631abe1dac4e8942f03da07bc1118d23169a044c1608cfd18fe541c9c38d10aa0f19749d3943b8fce19caa17cd3f1ac6357c3b589d128762ffc1138111285e1654440889f0ce619c432d8d4b094a54caa82c1a7035200a2a1dd5051a46158ca1d55058ed62744119950517fe04441608cfd0cba19cc45188830b2a50be2a98555285d54163b585630b2a220444f82c127c233f21c3c3ad070d2b2e0d681e293a354144e8822b1596541c10f8d230eea54ac2ce55079ac6541c3af8d66aa6734c43098c7eaa0f34fc6b189d1159602eca8380db1a96128c6988c7f2a63184c03986710f42040aa83cacb1ac634fc05d89d12a0e31faa97c217067a0afa3ddc79d0f7554b64368842aa5727442ba9504aa532264339552782a606424e9c29f25c527465658d5f1ac60b1469f84b1096a19a407989d10ac2359a4e8c42d091602ec3b5822113a62744a3d934f10fe21f4440885b107a1e7444f8487091203fc339867108b200cc2e981f701aa1cf432b86590942101c20b8d530a0e0ff440c935d0f8212e42355525844a054c9fc81dc906720cc1fe55238cba54869ce8880aa3f096c03454f38ec60edca79551d8d921d62a8dc15303b9546622d95178cbe1242a8ac719072a1a3e34787588557197c15555138452503aa88c61b0efa1f1aa87d2530941543640988830b2d542e38e8396aa13131c2a6874d0a2550bea1781e2aa0b54146b3550781fe4f7c3cf865b1146352c33884a30c2634c2a82cd3f15962ffc05c80cd0c9e540e1e090ecaa03036432e93dea97f0ee4a5f543b876a50eaa7fc5650ec21652a7ec28327d553ee0cf83878e1e0e1a448c587112153e63b194f79ad21cbca7ac8ad101953ce10f80bb29a553c60a78145005153be1428386a9db211c445549b8952129c698949b1a9553ae0a98192a9d3088ca1d54e78ed6516ca3d54d18eda5342a72c1f529a5538e3e68822a9c31c4c22d8536a9bf038424954dd8aca4efaa6dc71f0aa14efe10e80b728f64efc44081f50f3a03faa6cc4c70aa1535e0b78344a943196ca5054d5808e0322a69cd69294a03faa68d4ad299f526433954cd8ebe159c0d0870d08b61cbca5a8536a9971cbc3dcc7b911a151fe0e4947f01fd5326100820f031d531e0b78346a98b016c9da54c3a8b61652a60c5f9276952fe3b18d68a97b06b42a754bb8cb61242a5cc603085152de3868536a96b202446753bf843a4efaa59c22502a6077aa55c75f295651eaa48c70f11aa1974142889927862004a4882aaa96306dc38f854e8cef1d4c28a46718cee1cd433854af843a1652a56c21b295152ae43e8881115a227ca5354a98eda35a2a53c72f0e7619caa52c79f1025528e3b78d68a77f51ec9df81c8a8771dbca1d54a181b61242a4fc89f0ce952760cf81c8a937196c2048492a93320544525497846a1672a4ac0bf054d524e115859ca92307d41c3548fa84a023aa46c65b0ce9522e2ca94899106228aa43c1130125521632f82aca9070404a40c7a10ce951fe3ce87b4a8fb214440f54738e1a14d2a38c20f0329516e397944d915a21f2a23d47b269a0402a1dd43b1ad151061eb943b9026220c2ca542f835a35629a7c22101764d3c2ca542580ae016410b54198f021efa3f2c7e511a14eb69d681c8a807) (q (ReplayFast.packedGroup 6 0x37ac2aa8ff103b631143cac1a111b91e36b5785830b1212ac0448e7d085a38443b580f70696161c74f878d1bd615544698da306da333c6a182471dfd1e363b58587040a083432d86751146220c3c685950aa615542ac81e318711e363b5865b0cea228c423802d03da08749dc849100a6116c04c807501821e543c64e118b0e16142c48e111bea387cb63c45b1f7e5b16b548ff8ad871db432d821f2d720f6ab60c76b28f65afea448674ad7b1db41ea56afad5e3fe2b5cd49f10215abe2c48587174a16145d796a91732116c7df56a784461dbc386855707665774a72d4f50e59225628e851f19b11aae00685b1080905062c385891d3e174cb538e9b02821aacb5788950dca3a34b5c83fd10461e4c3e68e850496539472496a31d26515c743805100f15a8e41187932c7d539618d80430312539474582f31d1d5396102820d0252058c27281e2912b050435596af1d3e5a9c2e996a3112a20841fb96a929ca139474e56af9d3e5abc7468e8504de09ec7438e492d77016c02181892d6f044c04546ab82823a6c74f96a70ba61d243aa8ea50e021b7435582eb2d6e5184b5cc03f1d095ade2c385850cf219ec74b8e898256134a355c9d11d1e0c3474241419d363a7cb5385d30e921d54741803d07fa208c40f87af112e3a2475287010dba05044e8830f1d1d050636e96b505d61aac0a083c11d1d3a262f18e8f1d0a0a6cb458e88ad6b161c2c281170236046474b8e8b0d2a134ab59c3f327a15ac6089943cad5f09e474256ad8622092ab55ce9328ae3a1ab54c5850b1218e423956a78b0e1624216843f0862392474996a580ba1092b51c5d30b0e1624a048e9328ae3a1c2f7861b085a10fc212805d1c91539623e84831d2934462b380b904321d7c1dc94e51a215a8638f81b7072d5a7e1dc83ad16c95a762cf83fca9ef1d8c38694f6a973019ca5c559d9602567458153d9823219f417e813f27b20b5ab4dc43b0ba61b94139861aac1f1744b0756998bf259ea12cc26f04b15a5e15793b4acaf02642409656ad2b0a748265693ad260bec17e9016ad2740641889026ad2317dc21348538b860a5a3f9c8530fe55a3e0048412ad1b58ac25f568b8c761932b44c2af2af55a1e31c84768c2f1b7430b5685852a5a0e2dd93b4ad03191423c567f835a1542b3ec5ed0872014c208567b8666099aab5c5ef2ad559e619982e4acef21543d7813eab3f1b44acf56758b6616c424a8427002e11dab39c03700624032a0cd47d07fd1f463e887c68f0701743c14251847609441299418ace3086c688566f82220332b36c1210d021312b35c76907b559a6008801f0ef5599e2258620accb005c065561d80825872b31c011003e0322b30c3fd2cbf51f4261565d8afe130ab2dc5b50b861942b06c01100325832b2cc011003e044406456578a5a11a2b2ac11b027d594e12594e307f559462e18298ac9f00cc1fe93cf00ed20b641687beac9b4d6cb25c81907f959263c8963eac8f0f44b22c3cb0585590e2d896418b761932af3d5e718d958fe0298078ac7b00ec13b95c6ac77170c35b55e5879e0f2caf25639807e2ffab1bc3cd079e0f44b1b826097ff2ffc125563780320ba42de8262ac6b2e64b19cba10a362e72b18c5bb08ed58862e882fd2c4158be20985a7098558b620984c32c57214441555118baa54444425629977a15545e156278ba21b7446f56258b0203840fd56238d661c029b9c11905f24dcab10c67d2c1d587e01d830526e55876046961b802e0322b0cccfd038d585e2f6840cac2b017421456138bce584602284530809583e36e86a6ac1b044c046560b826a1a541745609808a1012b00c3cd07a25802b03c68b05c5581621e83fcac072fbc5f683a1180158060508290abff00ec9b9c13f26e62212afec4390bda014c20955fb807657e609f93730495502621885ed281157de01f95acabeb17dc21455f38d02048426155f18d4e57be44b87c8abcb57941bb5353808a4d4aaf6c67d0d4d57ae07b82c8abd313942ce55e7961a0d4c59e55e58e961d5c38055e386e257860ac8190abbf016c13055dd876622daaedc3c50e1e1f0aaecc76d29a7087ca69468f8d261a3aaebc6bd059e0d4419655d58e1e1cbaae9c5e726d5574635d851d0dcd545e0709516ab9f05c40c755cdaaa61ca2aaac883101216540f48536a9ff155c3868761043a53fc1df9554ab9710eca0455c9806209dc2ec83072b8f01e4412824aab8b01440198079279e0fe2ae1c1b70e3e1532ae0c7710e0556fe07180e5005156f62ba95bb8ee2524aa52c08500fe00a20ced4a507b502d605a819d039156e60cf870f070956de3b085570b2956d61108c7eab6708842cb55b18d7e05a419855af8aca0722ad6c5db07f95136a268730a9970eb4a6555ab8e7a19b2ad4c65b0ce54e2e05082432715569e35e8330ab4b569495886e12679569636e86e5256956663078ce897632f0c5c7851d17615656aca9598ab4750341218551015206c414b85c5005156863078cf2a91b1844a464dd5ab42375428d8ddb0aae37a26eacc2b0aca3752ad0c51f0a323884717c5571c5d567e0bd8516ab3b155c584559b8e1a530aacccb8b2b2f146c5c955958a3e14645da55938d761baaac8c1a703b9563ea0293fb26395636099812f042d53ee64e8cf129f62f8a98dd31b220e11fc97b4c598ac2) (ReplayFast.packedGroup 6 0x1b8c13d8ef68dc7014c21885d30b06162425680f72c9d1b667f88e188c5f161c2c48f1b28ae3ea2208c0df082217bc2f68f988823037c7f7843b0072174cb65881926ba3f1c7de881b0efa208c3c9935b07ca1d543a487010b0e161470c86e30db21b947b484e91fa616f431783f327a2101c7a5823f0f8210447928f0508c6024474087ef84f658fa048c0430312016c0484463ad76115a208c4070b06161494c84110a36118c5dc8dd70312115a317ce470f9e037c2c385790b123e647d9823b0f8218cc3178631114e1fbc21193d7089a013c74082750c3201dc9f582569fe3174c2d385ef0bda3e6401c85870b125b2c40f88970d4a1c9c7f2cf0d28ae3dba7ccc5870b123c94a2b8fb29c33120c01c85d307ca161c2c28f991f8e3fbcb65881926ba3ef427483f327a23d2c11f87c11bfa31262c185870b12118c70c8e130ab231240a996c69fa7161c2c28e889f7b161c2c285a90cf2595c7448fda9f3300e42e996cb103e225c7cc84e89f5b04a41734f998ba6161c2c283f327a204ac26986790b8616d43538f9905f6192c7a44f998c963c0a7a2c25901be161c2c28fbd1fea17447d68f991f2a3f4c7e783f327a23d147ef867d08761b74a3082fb1df53f4e7de825901be3fd47d696d51f33037c7fa85d10e921d5426e8fcf0e023f7c36e8f99088210d473c84f11f553e667cc85870b123efc27b8fab28ae13c478e8e7900a209d4a0b4fbf8b0e16142c48e211c26116c6fb4fad9f3200040018039005a3e5473c84dd09e23f3c7ef8fab0cf613dc21a962c9f33161c2c485ef0bda3c74a2b8faa84b3096475b82a11d513dc6296966c8adb1a2c094831905cd096626f84e70162037c102820d0b0a09647728efb1de23bb42e9803909065b2c2968819103e212c43b966d1dba0c640f18ee1038615b41de8bf884b3037c27384df04b1131619987d484b300dc2ea85870b120a847b68f791eee3dcc7b8852d2d9620643e7935d1096595cb3685a50b523cd426284bf0faa002427b83271ede515c12c8f0c9efb0044a104f478b0a16249e44f1f8dce22d44444eff821a022a208c0550be21042769c11109593a7e09c84ee9cfb510c377478d80ba4f5a278c5870b125b7a06fc0df0f1a084c1028ff91efa3a7c27885e31cfa3e649b584db09ce3f4c7f2818f09ee5b5a73eced31cfa3f92769cfe509e23fe4b628fbf01be1e341098587040a161478f8ed3031e00f47d683f327a2135c7a38ff1023211f440b88230f5e04fc17c8efe9f5b178c7e984f71f5a0174b2093d69e3f13c4b628fbf01be1e3410985870eaa162427284df1fe23f4c23e8eff0a5a13dc01f8fad07f2515c40c8f1f109659b47a387d5068e0624ae244f19efa3a7c2c1858509e23fc47fd81db0aed3fee7fd84f11fe25b647cc85d70b0e161476996db2dc20fcc9e88f471fca0464a1b8e7d9cfa10bc7d656e189e23fc427796d99ff2138c26a96d91fa513c67be8e9f1ff2037c109820509e23e642f2936b2dc2114c0c756e19ff213c47cc85e51efa3a7c9b58fe50f1a13747e984f7088a3eb2278c5532d8a3efc06f85830b0a0fd423e84f102b2054c77f96e12dc734ec5f985591a715b867fd82fb1e8e4dfeb6784e889e33e647fd85870b0a3b4c278803d26fe0fcc9e888231e8e1ebc08c82fd027d5b7e02e844908495b7623f83feadb70c4477f56d981be1e3410982050bca3f940c784f72c125b5e2248facadab12dc2744f7d9dfe0a847be56c98b0e16142c4847508e6007c2e184d2ad5f16142c480ad0c8a11eab19c68b05cd39f62c38589085a10f4212805d1cf9037eb57878d0b0616142bb81bb01be2e747f296330a32138427284d71f323b4c7e9803d102e046c70840df9fca1614b5785830aee06ec3c68ff92d523efc06f84e109ca135c7cc8ed31fa600f408d813b26e23df440f96c90d663bfc2ed830b07fa5b4e28c8b48ad93160c2c296c708b65b22b63c5830b125b4a06fc78d0e92160c3aa85892d8d037606e80df0ef15b1e38096c708b65b4e5d3851b17555b1e2c1858517721e343a487551fca1c04b6356338e92160c3aa8fe50e0258cab68d4f50e555b3e2c385852d655b3622284eaab8b571473e56cb89060ffab64cbb92d8f146c5de55c584da5712b57cff10b065abcb638bc50ab62e72b63c5570aaa2e8ab57cff10b0616145dc8bbf0ac22e6aa93d59d2a4e2ee42b28bbeaa4f15642af8bc49ec710b4a1b478d8b12161c3c68ba50b0a2ebcb638b988f1b1e3410982052a4e3d8c2c193f58b0a15da155c0e105553d8e10982050f1a06447f881531ec64fd42c385852d5d3d8e0ac8f630b06161c6a787490b06161c3aa87071c4e0d7466c56af9c46156462953f58b0e16142ab8565189938469fa813a988b148c430881a8f2b076c066478d8b06162425896af0b06162407b878d0956022473e842d0b0a161c6f88213040a16240c787951f32115c01994571e3e014403a8793104631147f884e507fa175c7fd4c458b0e16142c18e1d0ac6054c62647958b0e16142c18e1d1be2054c2718c4d0ac63fc23c6c5830b0e16243c68e0f2d8e37ca3c6d6af0426160c1028589095602240c796af1c221dac2c385850b121e349e48fbf188a116c3ca855902a630e23cac5890b0a4f247df8c4508b602c409c85871fe2076c3ca8c38988b02c409c85870b12)))) (q (q (ReplayFast.packedGroup 6 0x1e3478e462f90423c5423d87490eaa181c2298bff09ba139c78b87010c5e13dc7df4bff88f6084c2c382050b0a063c5ff84db1e2e13dc2968bae97ff1d242c187550b0a181c380862f2c522e823c6c4e10e0218bc26a878d1f7d2086b578f071e8e3a1c14f8f0c8f1b13dc78b462f9e4a1b7478d462d855e0e5a23dc47b0989163ea1b813b29fe2e52262c5870b12163a23dc78d1caa09ec2ea85870b0a181c7f28e8308f63e941f993d109be137479d8f990c5e123417d8bfe88f7181c7f282592d1e1e3472a80310baa08e420883eb098a3e6433d8f231e2611ec3e087c52b8911ee316847b10423e82791c5870b12515c3278f22abf3179432855c5adb25b5a262c3eb1fca181c74184c509ce1232262cfe50c0e3a0c3c68e55006217544618edb10461f34b6b8f23098a5aeaa14c111285112362c385890919531619983769fcb1e3472a803104f617542c3858926e63cecb678fa5023657e41858fe49e5709ec2ea83052c3e0024b1e478d9f563dbc7d5878d0b763ba41508f2b2d1d131617982ff1e7613147854f2b9e2601bc14d8f2a9f571134ae248218c6601bc795478d8f1a3ba4a628f3b2d963c2c3c696df0f1a5aaca628f3b2d963c2c13c85d50f1a3c4c02d82410c0e5b9c12c8e832d1e010c09480a100520fb47c3803f04961f2c41083ff2d5e3e8423e8fab03b64e6e020939aadcf531479d96cf1f4a5b2c785803b04f2175412587cb2dc31eb4b2a54c58f1a3c4c02d82130eaa0b34a62834504cd53163c68f13298a3ba4b708f1300b60abc795829d2d1e5b96020810b011d5b86b70842d05f2175408c8453286e3e1ab70cf130c0e09647418ffb2d1d5b7e17f8f6ead971e34b6556db89a613bab6cc30d2d753cee2c385891e755b5e13d824aadab006413355efabde092ab65cf1300b659eab63c78b0f515b1601d813e8823193c2084bff807e10ec5ff4f3b9e76515c7844fa58b0e162478b94571f4939562c385891cd2515c72a56bb9ede161c2c494571e193c2e2c385891eaa515c78556ab9e560a6c7b7568f8b0e1624b5540cf802e033ab2bc7cf0f115906137827b1ca958b6050829482833fd40a055c7a6b65a3aae2c5870b125a92aa3c793105d518602895c6a843160c2c394179692502628d8b44a807161c2c286e526ff13dc710414182823a4276dce8304b23fd476d4ffb8312042ca1e4e8384b23fd47414ff986660b8a7fac5830b123f4a23dc5850b12028c23d4ff181421dea7e9c11109613ef676396b31d613b4e2c185891da53ea621a84311f253d169ad9298812b044404a4e339c66318276dc14109ce3a4271ac5551c69096612c96a91db63c0a208c5870b1217bc2f684109e5f007c0b14e339c66156471c4edb84b23b6cb57829d1e5d3b6eb5482589d9f04a40b14ec382420b5a736d53707f9391e08984b09c8313dc7aa4e2f887e22ca624c1bb0aed229e2f7805104ea095a2c6c0432d6d10467d894571e450966208825909c6163401b88a68b1b38bc72084d91de2037c2718c491dc213942c68f05103e19ec44b8e470d4e0ef43524e478dba3bda720c4e5054238bc06f84e3189213642c68f8301be138c624881b0efa161c2c48e47048e3904a048f6f28ae3c342f795cb1eed391e26c8f730cf6207c44b86a71c831b747bb4e2f89c638667728d7185423db2624c5d50ba63b92453c0391dc91b6618682fb1e69163606f85830b125b741fe858d085a16be08984ac8b1f3b6ca2b8ee88b1b3ed47c58e6d07d6230a278c2230ede0f6c9c99450897b1de425e87c0882309642c28583040a083405881dd0aed09660588205041a09642088ecf1d86077c2408ed901be1d242c187551d961c0436e858f18821564701441184b23d1420884f10b1a12043a487550e02160c2c78ba11c06054c2ac8c408b1f16146fe458d9e8a096420884f10902137406f858d0dba3f2c2968585173616140a98c3b03863dda2c6c5830b0a3fbc7ed852d1bf2161c2c2851b1be113c606f8fc70b1a13c436e8fb88b1b1d243aa870089e3037c7dc84dd1f6a16342c78441086a39b42788fa08b1f160c2c385851bb637846e995970ab2054c619458d8b06161c2c284451f4213dc7108e2f1c4d14c6aa3849089fb174c21f827b0c35123678894571f0d118e02d8333055e0982208cf4504b2037c3a485870eaa162438084111f163e7c7c986dd08c6123478885310a5a13f47c7842d086a3f4c7c385bd084514c678882130b0e1d542c28a6f09d24f445de8f39069206246b883291ea513f62f7823b0dba17441f4852d1f1e3f4c62486790b5e1df430d826f1dc912367cf8f930dba17441f485870b0a1624a2b8f870bda12342968f8f07e64f447e98f39189219e411f87c111521a9c17d8ee4891b084c2c387550b0a29bc27493d11fa62ef42de8189068a507a231c0df1f3e3e4c36e809907d239043aa87490e02160c2c385790b0a1624732802d0882118c78894571f0e115c6e58de11bb6374c247848d0b1e1634298852f09fe13f4a0144639f2611047cf86dd0ba2161c2c2823b0bde09d4028861b111e224c3e78779112e55ac27483f327a23f4c79c867905a21a9a208c75504b21d243808f4501be174c01c96cb10461f3420886d90dbe1b747af84631dee09bc44282fb26fe3d0a231c0df0b0e162478d945708c618bc78d80911cea) (q (ReplayFast.packedGroup 6 0x732b8ec4d726f15c6e2b29324ae33018c1335717a3d240dc21f91c4ae2b0dcc0495713a72e0d22b88d1c5216e11fc8eb570f9c0e146c6fa570d836e0e62b85c06727695c160319704ae1301444595077ad2640e2177d08d05de41dab0dc00d2c355c1e88782fd22cd5c1619c8266ae035c04b82902d085e40bab82c437087a46f2b7bc2232ded5c0e3fd95b0ae0340c48e0843323995bfe017902c906320c445c56ef843a5bbab7ec12905c95bee0158162a93f527c45c56f9887210fc9764871a8a24e4c43856f78ede543443856f58dbe4cd2b79c57509615bc6ac684d2addf147c73ece7d0b2d5bb618a81dc916700cc45956eb889e0174b4856e988aa024a459c077279e22caa21d4430b2d5b9e45a889cadbf11fc98f56dd870649fa15dc2bb0cd55b6623f90ecadaf02840655321a6024c8423f910cad97089c0ee56bb995e0eac64856af80ba109ab55ccf1076e32aab4dc67d02320b5a12ac32704a95a5e65783c117a95a3e00b8294ace702a414a559b8aae566a9b9c03b26e51cc63af8730ab5f0874ad754918756524246dc3d111b551962f994649ba715646e956618baa5b5a78dc03b1e35597e01c96dc87cf174c1f3563d8bde5a6ab12c3c92c4954660709518a9c30694a7054dd878253729d3c3c9274d587e1da94acaad709d4ab555cb807e59caadcc3ad2b7152fe10d94be9ab308ac6ac55c584624eea463c71d118d230e1f288c290e31dbc4384e2f8ba638baadbc5d72c0955663689558ab3b17cc2fa8758ab2f17e4b4b554d8ae65532ac9c6bd065d55362639544a64b1daca269568a6334c64995852d264955160d6854ca9ff16fc2db8620a94b019421254658c6a17742e654038bf6109a8c8c061042d44c68c8913105e644728c8c30b05ea46429e8c36504c5095e2f782569fcb3f94940831122653f9617d82f922c13f7e18a81e09f9f5074133816d28c93efe34782e6927b16240748216927724ec49e85cc8fdf146c3f74fb98cc21732469c76f11a53e863af86729f2b036c32d84929ecf08dc3ba859c9ec302ac2a084789e77028414b4f25845a2324a5285852a893c8e2aa947a9da708a41f04e858d661c1273cc65b2d81374e0d08820989f08740e34931844256da410c21d03911fbe3b395928dc70c4417e8edc87cf10c4a374091840a08342c286070122136c7fa83e71d363f2c12c813909c2077c7ef81c10dc63ee4b548fec8dc714b42408c3a87cf024426d83e70dc613847e746e388f613dc303841108f602447fa843507ce179c1098587040a083427084e71d06077c3f786e32c22063c57f47ef8426161c1029611031e2e62371ce9d006a02e437196111cf11b8e02984132a8e01d21f3c47b1fea02442c18587040a08342c2855307ce13dc27381df095a1b8c6f9855d1c391b8e2c38585126112b62c185870b0a30e46268555189d0f9e2a98ff50122136c2f38205041a181c74b82590272077c09c81c10426160c10285852c22063cace40dd8aae2e8a048c60701ba3b6c7f686e30c0e037474184df04b220842e9847b1f5202447458e971d0a1a0409084f7007e5982048c6e30c0e037474184df08f63ea476d88210ba618bc203809108ae3d1c781803f07fa206440d884b0efa3fec1f382791ecd0f9e26f84112b961b942728f591eae3ccc7b88f608123181c12c8e8308f63ea431783e7095a02443f78edd1de2374c27b86810242597a722c84b09851fbe2e9803f07fa2064411884b0f261fbc7388e5b1c8713dcaf94dd391863942371c60701ba3a0c23d8fa91db60964410862f0faa0ccc7f68dd30ba610447428e8d007e09e437286e29ba7181c06e8edb1d0618bc3ea83331ece11ec303882101ba3a0c7d48edb09be18bc3ea83331e8e3fb43aa87490e0e374c7788eed280614b42728efa9ba71b942e98411007e09e4371ce6d2b9512b63aa86070e921c1c7d48dd31d363bdc7af82790b06162437184ad021a39d26e9cdd30dca3b4c7464dd38b0e374c27b8ed31d2d35c618b82e497ff046c08c8f3e9713046417c94369263158c2ac8df08f770d9c0c8458f8d12134a281ce9b05423dda06ecbff02720814109818f08f6101c303845710423ea42e9803d07fa208c3c987af103218bc3a485830b0e1d542c2858917162e345c48b8f126235c42c780dd022e046c08c8fcb1e7e565c34587070d6659e206ec40b07ce15e409d80dd0ef208740d084651c86391473a8fcb00ea140c05987ba9c8715e427f84f71c864dbc299458f82720814109818f0b062e3c2c28b8d0b0e00f41fe88230f5e1a5c34484d3022e163a6b8c1390b0e16142a9855909d604ec344811709a5208623d8fa9080e084c2c18587040a16143038f931e4604e44108457031e2e2c5c68b8f09ee3e3c26b8b950aae3e52410cee51ae220847484f239f2611ec7d4862f080e181c12c8e831d223b9426f8f8f09ee13947ca8f251e46115a792c5870b0a37342968f471f153c8e7898f930e92161c3aa860703121c1c7a986e504f2337278ec68b0d6d3c6e182824a9e2701047894f159e2a3b741858f349e2b0be417a8ee09e27016c77f462f8c5e3c6a3d1c7a32a9918be3178f078b0616242554e878abe313a723c00107f918be23d862f0c0e101c22b8bff8b0616247234821821a1e362c18589096118be4108f1508f61d243aa86070c5e) (ReplayFast.packedGroup 6 0x40c2bfecca511a6331abfdd249220e0a748ef5045a08a48bc8f4826d212d4116822903704de411a822c27b20895fe6913826d23b95e76bcf979cafef328c1da8bd6a953439ca5457cd844608745ea5499843a2bba807d00f0862404a91dc6150c262f1a873d4992f9942ee150829b2175410e87391b3053a48ea803c29b200d40ce821903304de424a904d0b504da430a81dd03b2006409614f9024a077401414e903aa00b40141379012a2e742d413a90a2a2e3478c13a9170a08b45d413a91e8a07b0c941998322a04745cc81e9035204609cc814503da07a09e41359044a07b40f48305173a41209f4138827722e54826904916904ea469a904c27b04da4822bfac5d323d15fce2ea85db25f95fc633482c2afdf17f415b93b4a07b09bc81e57ed8bde5fae1379510afc700cc9e0504b84da5f8a81dd04b04de40ea354c67b0d5140febf5906f205609bc81f57ebafd646dc13a916aafd709b413d9214afd305640c757e78bba1892beed05f234609b49025791873e5f7265accbd1972146c65a4895912a5e428f8cb1f0a3e2c8a703c6150c26381a8c0d18104ea09ec8b25181a30209b48f857e5853a4932b4ad0152d2a40dabf1c05124a300c4928824aafc34714922829b257d5f7e9a48194af8f0a6c96c501d807a4f02459c5d7116538be01d901c9af341c497191b9257e00cc71794e32cc1302e6058c17075235e2bd0c63f0cd55ae6be397a0a95b1db4b5c94ac98170ed41ce8c0aafbb067cb3857a1af422dfabedd0ed24820a748dc4c11876a0e7460857d9850a0aaabebc60f0ce95d9e3a985fb2ece5e22beac223171d5bb6b768946afa71db41ed432d8d7a0cb2be8d73f29135224338550daa1a4e42be7c43321f94e4e111876f0b2e4e4ca5157cd8eda19cabe5c5631be15f261f783ed08ad5f1ebd0821b16055ece09a84eeab1f1c340d0855f0a693636ab68576982736341d083b918253636631839f1b19510e3a997b2a80b15842ca47ef8ece146ca2187eea7f7081c10780af26914bbe31e849708e507ceac981f307092236a02958f27f6120c9774803859e223440195b8af8b057c0f257c38ade3d9abe0c1ff0b395efe1d283a718495ef62b894bc8f730efc3dc57bb877e362aa20c76f288103ee07d85949cfb1d9c35d851b1cf95ee65448a8f06b62a7abc6c2d92f1a0e522f8c0550be15ede020808caf6b108403457b38936555abd8c12b09d15eb633e8ec2addb24bc1aa8928a4f306acb768394a2b7456c8f182f924f10f5e3b683d69c6b38d4bd657af8ed20f5abd6d5651c7538d6ab28e0b2aca38d2bd5cbc71782146c5d957a98bf610aabd3c47f22995e9634582e4af4703940344d6f8d761af46b757a18446087457b5155a2aa4772bcfd79f08761104833579fa57a10f4837579da5ae4aec21f906aaf3755645d857898bf6108aacacdb318420eb46bf4bb1ab2a2ec2399d7650e6529de1cd83b10766305251cc68b2f1128d651c8a352f36146c5184a39947229dabcdc51f146937963b4876d1bc94bd697a85fb08ad28e65338519147128d6531851d14695e662b3855f1bf15e5e31e8476af2b027c04e8216a5d31aec20492e90a095e4e31f8294af2333ac28c8cdcaf1f02a410b56af8e8e1d4caab859d0bf65aba6e8cdd11c5614646f24dd18a3e146c6e84147a692051c014578d840e0d12bc5c3f307da13a2067c00d019d5e26bb184eea02310fc8085787801e0a523dcc70d0abe06843dc57858ac2155c69c57758c7e0a4abb5c5732ed553862f98624828f051c0c6540b8b7a170c33547138b02538438997748f73071c3dc940aaf07576c4055781868a0d0c0bb93b4ace70e4cb398394aeff5a1c2a4577d8992144abbdc4170a1d5de60238162aeef576c38783ad118a1cb2bbac86d11195dce2f98622900f56e41d6819f100d5dc62f98620aedf18d43264fb98cca3ee2bb6c2df07295b6696796d9257d5dae2669544aed305644e857678a26143c0bc8426aecb0fcc1f7850eaec709141f986950b995d860b7836b28295d7e18791e0aebb473c21991c28e67194c28a46f189924ff2376c6f10e661bb2badc4c90a1d5d662649378ad5f1d4cb57842327fa1364ae7575786b25772baac7612ea9510611183b128815d562b08590addf1af43b396eeaea7029414a552daa5a5462ba8c70d03421cb43dc81c6ae9f1fec19757218e8e1d4cb90574d8ece165aba5c17b069151362b29569077e5132b9ec7470ea61c02a24d4490b29551e3b38cee9fcb3f94b9e974b23d541de02995fd2a8e01da0e6c1cd20ed5d2e17e831123295d2681a82fb20a95d1e0fe854c90e315941dc8870ae8b081c1a4549d843a0ea4a4e54418ac65102ba1c76f28815d063b58596ae7f1dac2c8573d9fca447a974c1f709250bbe97482eeae7710fc21c91bcae7300fc1ff5737805605f2418c4010d6a17a2221c8310885493e92790e0ae6b41ec843847f202917c62f88414ae6705ec1a35731807e092ab97d10b21f210c487f572d806200dc80a572ba216405421c90feae53425c97e8433262103ee9a680faae4f4c7c885847f25f945568aa82f924ed5c96b2b88a6ae47086c1dc88b6ae431ac438055438342550cab3571fad26423c841842f20f55a4eb4992ed086e4bdab49c433087a4c22810c43d257d0736b49902105f241620e5c1cb03d2))) (q (ReplayFast.packedGroup 6 0x29dcbdf8c089d333bcc7f483d132163a64abe8f2d05363dd2c85c2a11ee954762c3951cb2131584a6159078d1e0ba2b38c0bf2ce164165e58567160d640e15a93b4ad07089c0f04103855e5a0c03740fd81fa07b40815901840608440c7469d8d3a1ca2aecc0db2bb14ee606d93b8b1ff09c413a86eeaedb1c64bb658fd8ebe5752c7dc26304c216ecb4758f981c2541ac7bc3bd29551ffe3ff88a4b1eb5224a3d41f3874e07cac5dc77331755e3e14880a52f1d63ce1af9390b1e30da4c77c6c70e0d5e062dd85c305ce5e02c76ca13142200a249bc937126a00a213fc61104fd63ae5d0835b16815d060909740ae6f5cdc10b4797a16e0a6c86740c18f2e0302324c5dd0c9263a62dd85b30c45639e2df85b70c4563962e085b90c45638e2e385b90c9163862e285b70c91637e2d88428b083090cc2058ddaab25a8cb8558dbaa0a0772922d245238a0a7487c58d9892a5baac6bc3cd079e0c541704efb843e2a6a74ece9d1df563562c38589088e62bac69c5830b12043422a84b2b1a3037cc67c4f72bf957be2ee968a9ef31764af786a89d3b3de41508ff51d3963362ee864ab0b71d8cc2d8142b19717949cc41f386a20b3c387875d0d3e07cc462872a83e71fe440081f2b19306b4115857103c1631e362850eb18b1ac435685ccb1870f443338758b15f17dc21141b5836a62bac60c0a708ed62fe112818e903b20742b557af8e5a53d4bd758bd8bc61922c5dc3691da562e6c5485cd08da153ac5bc57f187162d60db871f072950461b99410b167234440a8d68b16317dcb0a53ab8d8a4eaac4ec3f10bc66272c57c1b1005162b61b88192b1570dc438154fda78653f2a6dc1b729b562a638b871b0b99629eb15840eb11b175cc4658a58bea1b242e658a3855e5a8ac50d87f038220dc43b856ab13f1f34434589d8c721732319c4c71bd9026e2c0857d013618cc235589b8b0215f42bf857b1c3a105c70a58998ee24ea2c4bc0a3272962560519893808e032ac48c3112cc161fe2c0857d30fd623e15482c4b11b0ff4a3e988b8cf615f42bf84beb1132144c3d58878afe15ec291987b1096217ac42d62b30f5620e432882aac2f16042bf9616b1032194291587f8132119ac3ec1c10ad561ee2be857f02361302c3cc46726ba21cac3bc053081d5d0634082d49aa701fca0a4505ae82354c28258758ee2509ac0fc0e1303d5d0e1119742b0e70f3c3638758ad0302b4b40587180ce61cabaec0130042032a9a1d34304d15ceec38973b2eb961ce3018426b0e340d48168431205d61be0398a88b0db1b3428a46278b7616cc313586b8d1e0b8a346c6910d1a1d6228bc6c90eb21a4428b58698bca1012c33c5f904cd1a1634386850eb1619610c83c1016e0722c31d3a50e3a19141cb5861843e0edc6b45485829605740774f5f81c252127adcf5f1eb6085aa86c76f2a19617e3b6950d84465432c2ec6c30d821732c2dc73b0e5561662b89426b0af1dcc1b78ed2833b087c0ce585586e218a2c29c36b298d4ea63628700833b067408042d185a20cba9d3c76b2b651f9e308876501b24ea43f393a6b0a31b1411b837302e2555cae281910086613e226982a8dcf1d94ad9887f110222d444f95ab0dcd613612382a689a31b1428a407d89a2154203dc07d000201eac25c4232f1261262ff8758b08f0384c1e5845a7f2077a974c51d25d1053e3b8859c828b053c0a283d101de085c0d494f0b087183c63e584184820afac1fd40d057d163e279858f09d5574610f8d68a93f183c32e949f2ba160f632e86730fce0ab2bebc7652fad607e32f9517303e0ab2974c65b0eca183c33a889d1146216c974583b82de0632974c84725d160e630786eeb06f60dc68d83b71a6560de1d783bd1b2d60d62e18c8cb067196ca54583182a60782c17c65b028560b69f782cab0570174047582984320f0405b9542b04f190423958258c6e192ab89c17b2ab24de4b519712b04705bc1bf58218556545cc0fc8470fd9533e04880de82871db4a6783d4827b050c001813cb03b17dc2278624b03717742dd863727aa188ac0cc45b0cb61d7c2ad870d0cda228c40488470a6e12460fa8490a6174ccc21c930aa4c7046c08c9262b02f0e845e957f597aa32bc1d68c909b671dac3b08db2af93184c3385605805e581215dc63f05755df62ed97f4aed71b24bbe575b8d925d6aa6fc65f29bd56de01995b6acc300c4b3057338e2e5daa378c6c90de15c2e3689732ad47180cb85552f88725a8a25ec3eb0979359e2be8d668a63160429855078792541a97ac3d12a5d32d6be492f4912b225465a54038936500ac0ac6110c2a377c6ec85591861489e913827904e645ba913d1dd04d6489ac09cb1717420d7c5bb5811a41a09bc8d5580f8be61784312580d8c7a11cabf2d1e92fca442ac05d217237209bc97158098be619aab9fc4172ab1594e103854c903b21d440e55218bb600fcb295165a1460a7c8b250c1a18242ac13790f6a45747c458a51718ed65484b9f5033a06645c413d826d2455601e35e86e88bfb17f4131548b8ed6522c33958059646146c58d50e7a1ce5f4ab5fc76b2d7e165215dc5fd0575600e65188d3197149462ea843900a64942823d0472352600c81b5047b00a600c1359046b00b418c136920ab00709dc1389174b00346a4870829d24715ffe846904104de) (q (ReplayFast.packedGroup 6 0x192c12391d123b213dc8ef479982023c7c2db85c50c9623b405b81bb0046005406382190aa6576c1f883f30f32296453f80db01fe1e6c3d998652822068450394db14d91e6647680b70432154caed89070f32243c52f8a0d01b6067c1d4947e921f02dc10c875f299665744fe4907931e65744cd479987e60fc4a6d88ed016e0864aed890f120e0f0452f8a7101b603fc3cc88412976116c528490791da02dcaed97db120e42a415793ef217e0db41b7826d2846639c802490f816e0864caf89d713961d7c1e08fe8920f02dc2a98907277e29b453f99691ba5241e53a8a7914d61d7cc1448f9a2e609ec90448edabb6241c476890f12263f84475891312320f0447c4fe18cb616dc01185c507da00541f88571120619440658919121a5c449f4845b0542440247cc56f1206533448648ed922623b4475821d0aa61dac2ca887d0f66527447c8fe1078224627f0c3f307e2536c48681a10aa63f84410549d8aa652747f0c0bf120523ce0fe83e091db576c48385810aa60fc41f98fe111ea0f1c47689150ece1af4489865b11e621ec3e1870b2cfe2434386891891e71d9c2c888e70a36653c48448ed91da615c47989190b6e17143259319877a45c612391b89fc33f84c5d89149fc30fbc1f9959f1212576c483851b1226196c8b84f1f8202658478f8f7511cd3c7ec73891512263c7c30888ec9e3f245448987652bb6241c32d858107da0fcc7b3890f09d21a5c78f8909329e239a78fc3f107e6146c35d93191fc23c7ccb3890cb2c365c4cb0597582a613aacb9c3d1056a5c1410b59558b9216dc1f683f309d665542745971802a008c06581e502a616dc00a8027003a008c2e283ed07e2192c4468936b2df06ac1745961804600540639960b2cb659453c596d94ea29ec3f78a64b2d7009c1f6801507e613ac27486b302c565a610c87b50f661e7443e956918fe295acb3c70b0a9165962ac8a70b2c70dbc9f75007a016401c8015961b1c2576c1f683f1111a28fc4b480db1492196caa48a50b2bf091c1dd90a8b2bb036c32d9548b2b7656c2af856514d5656e4b8855712dd656601180150195655e1f683ef261e10cc97d595582be1adaca9c5713285653e1f783f3329b05c428841018202261a50cc6c52ec90406aed8a1711fa040450c8a2514561d7c1f683f131c2284c83d90872b5211fcc2cc8a30f3e03f250cca2514561d7c08088fd2bb6285c32d83ed07de0fc41f9892f00e6283c50c84571426181cc7398190cea1dc4c3a8a1d113661642a994db115a257c9cec9f7144f0eb4aea4a19abb612c21e2c6111cf1040647e801d002a508c0478a2b144a576c50b865b0b020fbc1f883f30ebe653450e94db13ee0f14387939d02021d0451386b90d76555c50c539d8ebe4e72ca6ca252bb6285c3af865b0e1a65349ce8100b29b2894013801d00460054513861113b76064c7641018ebe01acaed8a170cb616041f9994f322e040450c836b13b60f1c35f8740abb719a4ca641018ebe0fccc8b8a190afe01ac1f8865b0202288c2c184552efa500438398730d7256a44ed8899113e0f1caed874132a327dc38694db1439040606d822102021e74440947b126255a42a98a1d3286257aca7c3f107e61d0c3a38771329a288c5158a170442036c080879d110251ec49885530a922872ca6c3ef07e203cc250594b840e07fc0f0594984020afaca3d2df328b479414d924ab28706b4aa8529f81e64a7a7efc39707221d0c7ef8ed2afdf08940a881e082ef0da436383cf068a0d0c10981772fde1d62ca0c22903c164fe8ae927b05fa4ceac9ec36b1abd64cec998cc6b2770894ac159398e721cba8ccd14923720c449735111a2220c3489a5111a332448c17b9110a3330bd41879198b26f2cfc28f8b48ad0f1254b4359358aee2232c99cbd910e23332c98c367068164be1b3970aa89308742ac9448b25b159410e94c2ac2b17fc36296148c6f18d431b8758b2570c1c17f92daab2b0c6c1bf4c1198225652b1dc5b32c7564a61829638afe705d4c8a577d8ea61d1c38351c5afe65df48e25927a3ba1b7c8f056f5adea4cc2c78c77331e105161128145032164961e880eb0156085ac02d805163d648e36286d106f5648614a82910c860e52c8fc5ff0d8a10aac8ec6c70691646e88f82f523295d661f7841b2eb21732071c0e901c611da906c6dd241964668d386dd235558e62ed9638b22f05c4c8ac6c50a2534c60d08d30b22708742ac8594b22317e4c53590f8ac6522a682c3571a095d36110974cb21b1ca4c85d3e30cdd629e0b79718a8db51b409e574b8da25d2ac1dc22f30755a3602898a6abfb5a34afe58a784e201e2c40c26d2311614e24a94a48fa759f43e988a6b073190429f8478aceb02b43228294ac6362044155603814e126423a47858a7e609a2d6c7850f7904eeb3a8495080a00340079631084d02ce08d83eb006a014c21b84f72c0616b42d38413105e1ebc3c9800b027602cc03a5603823600d402984f70986580c42a57bf892a109ab24c053086e13dcc5384c0ac071ebc3c9813b017201d2930d6490f9544ae17d830d062244aa89ad13505f20c2c9305135a2960bcc89a557d8d8e614aaa1c6bb0a3a60e2a94c2192a5150460cf83ad03913fa62af95429eeb1dcca084d31843a15649ee8d310a693cb6051877a9de713840f04a77ac06) (ReplayFast.packedGroup 6 0x16b24dbc1bf07e60a8488d488b8a3208742a98531013221b401c847f07f220649ae84690c62530c528486d87da0fbc1f9886c91130fb41f783f107e629aca6d8a03148a29e41d685310ffa11fc436d2b909ee4ada421c3b529d11ff61f783f321c613dc87247bd87720ec454089490a6f275c359815906e20c920fdc57d03f61ef4445886d11d914ce2958c488a630fbc1f883f3258613dc96644fb88b60f24a8c865f01c2210c298886d09f614ca197c3ef07e6567cbb285111432653c3a281ff13de222450c83ef07e6144410783f12eca1d4c2508a5b040e1d342a88a6f0d720594494832f0ff2202c3fe88471012154c5408a4d2a321c3422d89b70a6e04040f4876307b522261f783f32b3e2864ca797650e8a14440ff89ef041e0fc43a984a1040e1d342a885c9004e00740118015111224fc49c90cb123a07749a0893709ca0b948958926a197653c1f783f30a22083c1f897650ea6128449c82070e9a154449f86b902ca24a419787f910161ff410e81a12c4a432c49148899112653c4a1512b88b649bc92b830d23192226bb286b907de0fccacf8a19329e1d1428881ff13de0594494832f0ff60f1c10783f10ea61284103874d0aa244ac2ba896f12d625ec2be870d0eba222432d8974a257653c895912d804e00740118015126d44aebb2874507de0fcc28881ff0d72567c50c994f13de0594494832f0ffa202410783f10ea61284103874d0aa2154c49f8949114224e2865d66b0201228622d88a092530fbc1f9994f2b3e24a24f7c34b13dd3f8636387029ee30fc41f9944f038e27fca6d8a6091a31d8c1ea41c7843606840e348cb8aa65a9c78f88cb11a21fec40a954f2e46298c2ba896c9e3f1c343b1872c9ba70fbc1f9927309ee49b253dc3ef07e6463c27b918a94db0fbc1f9912f09ee44b252cca5905420a6c8654a59a1620a7c8be4a2b8aa60fb41f9896914862944277821b034252fc09c9618944f08343ac4a25807e176c23e94191ee1288e08982ca943b176cb984a178d8e0d0a509d35d1032597a507c15909dd281e0d5839093fb044ca1149f7801620ec23549ef87c25bb24f6c30d061645624f0d8750d6d276e0808294939f09ec13a916e938f175cb2749bd8cba196c4d2c9ab2bb628fa4cbc74d0e861c0a4c6c2cb058a0f4c0804987925e6384bfd80230b8a0a5415783ed07e248a484791df263609b44c6495f87a60b2a497c023002a1dea1e2c3c5145523f611080fe91db13e429a4841aa32116c421883d090d0f161e28a248f330884336d5750b290f16497884114460f142a98101134a19743b0866d12be1e64339889b115a1ca40a9869728690f164208a230cda257cca18a1d0aae23b4c708111078923b608089a50cba243c47e48418cda257c2ba8a1331c20f14058866d12be654c50e855b020226941f8931d08b6285c25384a3144a23f4507875f27c2655cc2c479987e20fcc38799508a03222c27c850126de14d2336d8e10cda21043cc8a249083288c10e87611426159c08089a507e20fcc50b859510f621f442088ad2a322874a6d939c8f3319b4511821d0ec2284c2b381bb020226941f683ef07e20fcc32e957927ba23f4b5f887d094a22b45078a2713ee536c2bb930f08624bea336ca13020226941f883f30cda0eb44fb94db0f32285c5129579094e23f23ccca1d1426159c08089a508b654b4450466d9426289408089a52af223f433684a7142d19b608089a52af223f432e875f0ace0fb41f883f3299a2874a6d89f731fa233c4668847113e537c33684a9141e10c421a92f68203576c08087990582285c4af8a2b144a196c3af88ed130e27dc509856727ca63f24c3c1010f320b045158a2507e60fc4a6d8a1d12be23b400e8015004e008caed8a17299a63b2476c1010f320b0451583c112bd1e6ecad996512f51e6608082c114562894aed8a170b6e1714325822707e20fcc4c3879b29b606ac50e8a130f3216fc1f8845b30323f148eb8279055e65cc08898008f3728ac512875f0cb627dc1d58a131f424fa444d8a1d115a650c2a995d48f3316dc2e28a2b0c96044c3cc8a1d0ae6650a3ccc987144a009c00e8023002a411430389da878b0fb41f8888d142504060808f1f0f320f143cd88ec923f44ac89a48ed91da008c00a8953018e253412385b70b8a0fb41f889690c9a5c42476c32711da154c4cb9857137a00742db85c50b7e192ca11891f04ce639c82249bd84521724013836d02a2656418e996f03b9265eaed891d12d625ec4ba836d132d241e3b2890693031e744408594920f036c32d861129050f160808f1f0f320f1447685532bb6241c4ab89e11252615c1b689ef27de27b44f4865b13021844b60490782020d843cc8f1f11da154caed890712d625ec4ba89978cb63e84451888328f64fbc4b849079e3e1e6eaed96f2878b1e6c48383c4931f0cec13349078b9216dc4c7836706d22524493891f128e1adc1de8906931f17242db89f3137a24a41de8f750d6e27bc4c089078d3e091c8dd43c591da154caed85b70b8a192c76993ef0ee60f141f783f314fe273c53a8a7b132e27b4110869f06ba567ccb643c58b9216dc35b83c5120e0ef44e389cd0cb6243e110948a878b297c53c8a81078a266a483d4ab23724b9c945830713991e6e1f783f312ae254cacf896d129a16dc2e283ef07e6))))) (q (q (q (ReplayFast.packedGroup 6 0x129c5248a3f137a1d7c20487c30e82231442294df08d226aa0fdc169078e1c340d082190d4a28fcaed89ab1492197406c875f03f51a9610c8169078e1c340d0857f01b610246b387a5119e2124a6f849313561cd4234c10107721cba197c1c708d216ac0de856f31c21a9425387bd14660cbc51747bd87de13fc389847f085e43fa389c3ed07de0fcc97884f725d91a962bf82cd11fe244c2578919121a1474aed875f0e1a245447894530792197447a86bf0f86226446a4469838e11a435281c70b8a0fb41f780b90e261ef427b90f1087643fcc6690fc8f7b0fb41f783f321f610bc8794713945e28ecaed89a92af228da352c0f7091612ba2d5c5750ade63848968945123a252449f84ff08b624e4aed84a7124655e4473453387860f2408089aa865f116c27f41c7838e653c89681c7037a0b341f797650ea60fc41f98511041e1284103874d0aa224a41e386b9329e28642a98947127e24e44a287650cb61c4c1ca892a838f29a429983c5038e0cbc4b681bd059a17242db85c50b7e290435285ab12751a9653385c90b6e0fb41f889c90d6e0efc34f82f1258211fc96845ab82b20db418e4533865e25b40e38a6714d20ee40de85530a6629842b794e914c514ce1dc821b0ed20b34299972306961b841ad9751139204e418e4533877220344569566838f0cbc4b681bd0aa614cc1e28a69059a17242db85c50b7e16ac4e481c713c6514c49d41c78ec60ee41f883f3059e0d344ff972329b6204c4068a610f6e22b438681c705fa1cb22d5c3b907da0fcc35984ef063e04e41a58f7119fa5c8a299c5c90b6e17142df8f7512750cbe0de82cd0aa6008c2e285750ae629a45318a610e1a0cbc3fe89c90a6204041e298bb13c60b3c4ff81ab052a0e42298c3b329d10cbe5348a630ec217242db85c50b7e16aa0dec5530b9216dc2e285bf065e06f4298896d14d215d42b98a6314c21d8438685330b57299c51a893b044a054c0ee9435040e4fe40d586970d6e064404489ff06960db448483c504420e84bd745338b9216dc2e283ed0b7e0fcc29984ef02a624ea299ca690b9216dc2e285bf0a6624ea2d0c3e10dfa27f422b453389ca1a5c3fe89c90ae629841128f75327a0f144f183b30b4114c62988a51037a11a4298912d0a6616ac4b8840b0a3625da2d5c1bd08d214c4896853302a61ef4a1a8a4d0d6616ac4e245338aa614cc4b8851b12ee3dd4a7483c48a67154c112857302a62914521943503ba1d84386869703561cb44fd955b118914c60de84690a6214cc3de85c90b6e21b44a38a8102a60894a1a81dd0d6e081c0d581910d4a2822436c1bd08d214c429987fd0b56249c4eb8153044a3dd40ee83c503560e844e045ab8ffa172401385ab05ca62ec1e283b31292054c112993c8b5729ec2d5830d09ca374a3fec15f0d6650d23dec5c90b6e1b5428d894314f2054c11281dd286a081c0d586b70322280c352c36d07420f12299c9710a3625dc48e840b12f513fe1f783f107e613fa234c5750ade25bc234891c89ff4c5c27b930288d325ec38689690a6215fc1f8840b12ee147435d875d12c225d4c7084a9094623ac4b580db0cb6116ca5d8fc129d9102e1f683f31eea0f141d9895307c71acc50741bd837a102c28e853307c624cc2348a3b077e0ee44e183c509f70db49f743e387c611a60de840b0ffa21b401c85310a3a0fe441187af0a661b542a985c9004e007401180150ade24dc5288a430eba068423484e502b213fc4e283c50d3e4fbc6e9836719190f8e299840b09f60f8c0df80bf004e00740118015138a24dc5288159077250d453683c5062e4fba27dc3b1077e040425484a314a2154c2b789bb1232297c5388219034213ea299c1bd081614cc29880bf07c514c629887fd08fe21b2299c51b148911a638685c90b6e50d423486970d6e1cb417588cf027e202408d8534881706f4197853314c61d9c531821d0376154c1f883f314d215dca6d89ff100e0eb4adc870f081516b618597108a6729a436a83ed07de0fc4520853312122994c7084a9146253fc30792fd2dbe5cba299ca652af2344408089ac837b0cbc0de853314ce15bc5208a6914c216b43528a53299a2992352d5db094e26b4484957914c916b61df83b91392658c1e245ab94da0c2c53d45338a661ef41e283c115023dd44a44533837a0cbc013801d0046005429887fd10da11fc2b78a4d14a2290c299869709ca1acc4e289371eea08c41e2993d13be16861a688ca88d30fbc1f984688a6715bc0dd802707da00541f984ef09fe0f149f78f7506de058a27fc1bb145511a689f84f7228106f6197855307e20fcc29981bd14c6298410e94db13fe29a438795b90ec20eb4403840b900204e446294350d2e1cb20dec533111206f43fe83e3804617141f983e309ee42bc1da829b02020a5486443e3804617141f790ad05360ed44ed90c6837b222c0de82a107de0fc41f991c909ee47520dec1bf0a320fbc0de84f707c61394150911887c713dc1f683ef07c60a848de43e381320fbc01c847f07f2206440f935d112e11a42d085a907c60a848e943e3a7820efc35241bd87de0fcc4db84e5037a0a848e541bd837e06f428c821d09fe0f041f683f307c60a848df43e3813215fc1f183f3007211fc1fc8819103e4d7444b846908ce16842d485ab0816123c35287791fb2) (ReplayFast.packedGroup 6 0x196c2c0822b12020914120824313ba23c415f82090b3a56ec7b3875b0e86293c5258a1107321af410f835507b65e0c4fc48f18e8e4dda477c26f21d5067ec71819e91db196c11194a8833f067c12197db2eba067c12181112fb5067e0cf89a3076e26e2473d2e1236a0bec92d48cb8eea4dda0cfc19f12410c860ff83e0833f0914120819f3262267a0cfc22f11ce0c8446589a111e20dcc476899d11ea26e44a7870f033e242447788f30f6e233c481490991962684476899d137223c41b988f5129e2424adc85b90042171c12085c1048625f44d9864b208e1dfc0449801134e18941948613245d242646589a113721c3c473832110022314481c9b311ff1d7c39548f3816e6194ad78553029e26ba476c8f106e6232c47689a091e323c4479897c91eb09140a8831c91e726d4473835713666394308928891e3239c46589a1048a0db44ce897d059e091c8c348e79196268447a88e71196268412288f1133a23cc18e48f587462672479c3a902be253a478c8cb07462682476c2cf12fa09141a7824723090c864dc89211eea1a5c12289b50d3e2674490815906da0c82465c2450486232c1c8839303fa1d0c1f088e786da2482465c2450486281c4a785cb0b7226741c88393137207f4104820d0e860efc1f088e711da23c446586b691e3091489a91ba91db26e4473894f133a0efc1e585cb0b72090400996fb03123dd435b897d11d748648dd826d20e5239e4ce869f136a232e1b989208b7f06dc2df488b8cc60afa0cec769033922261b08ed290db1d343a288f30729212655c8ab30a362ad2403c3950722190cb164805855e0b0a401c0a329a91ff66f18c2f0abe375a3dec03d0f791fde36186048f7b38441fe47b191a6346a3d2c045011d1e6e3b194e507a91cbe3b7819c8b930ecc62145c58aee163a2dfc24504861c7c1cc45b78b6e419c21c92bc8b6f10cc218906e8b43175c1fe4015802a263229bc2212a0114ce3b9850184660f8227fc7731da51246363834688cb0a541cb440ba51e43721f9c1a10aba0ed4b3843f1a59e4afc23e92de87df42ec8b243ed845206ac7ef43c5909657ca1c2c20f09410056089801486271d94a4f4015802a261a0fdc21d1cf9071e38783ab070906f6423880908b61244a5b4101ac724bda013c4650ef1008e3a183e0803b06acca04015804e0fb400a83ef07e20fcc0de801d2b3e5d942888a19329e1d143a681ff0b3a152427484eb0046058c18d879b020227bc94383e1076e0f12080c01d329e2522011c1bd003a2864caa401d837a007408085bf30ea29d408081bd003a16fcc3a8a79038e273427f802312e216842bf85c9004e0fc41f981fb0ebe0c4ca6d854914060b9c385945313d21afc4014313820206f400e85bf30ea29e43af81fb004625c40e389cd077e0fcc1f684e90d2e13fc2d0857f0f3629ac0d0870d27fe233c462880911da1f0a080c01d037a17242db83ed07e6040427484eb02b21ada080c023003a06f42e4802707da0fc41f9850109d213ac0e3894d0d2e04e44a9897b08160c4c08083c512a251541b9957d12ae0b941a7824f240e47d4900920323fe28948b4431387e20fcc111975706b2203cb5387f712de0c4ca6d82cd12b6514c16789568a03007428085331eea0f141d885370039140628081bd07e60fb4274869709d604e42e285590342313c3d9887d043a4f7453f45c58ab208743b097508a03007439785c50ede1402397c1bd2f1517162e281c70039171634b85a1003a06f41f683f107e613ac39794db2aa215242e2856d03321c2c2b2945313ae28344f982cf02d21afc4cd8385069e5d3c402472f94e251344e545c582721a5c1f883f329b655442a4856d03321c2ca298c4f0f621edc40088cf0e5a275c506956113e51686011801d037a0fb41f883f312da13a42758697027205644e485a114c608742df8a690aca1d841df975114c2536c4ff856d100e514c16789e28b7f00741f981bd07da13ac0ac84e90b9216dc35b45a187e606f41f684eb02b213a42e485b713c1008e00e81bd07da0fcccba401d8b4216fc0de85c532d617144a181bd1ece0f14013801d004600544a38949123a147449984a9128a239c68889368b8b06f4caa81bd2b76250a2d0c1bd07da0fcc27486970f4a24cc2df872f32d61accca18949124e24fc2ab87610b420f1411183b32aa63c7a2dfc5c90b6e17142df893a8b4308a43b983ed07de16823d2c5c90b6e17142df851912751cd627287028e5f146c4a341bd925e06f2389c3b929d11a9611281dd040e06422d5c4e50e090f8e25584b5065f03a425041c787da0fcc1f141bd837a071cc70832e8a670ee4280cf75078913fe1e183c9020226c2234c40929bd07ee32d865d14ae576c4d841bd83f6071c2bf81bd059a009c00e8023002a291428d8a4d126e514c4ef86bf149229145288761059a514c4ef83c70aa626f42348a430aee1c340a987c3286a231434b872888d3154c1f683f107e6536c2b989fb12d20b3cbbb89c50d2e283a0fdc1c731c20cbc29981c703f663841978a510952240c52489bd0ebe15bc521870d08d215fc2a9857512d208640d08d670a0111a606d80d913490cbe1f783f30e2613fc23f910309ee43fa0fdc1c70b5606f419782cd145a14742bf85530aea15bc4b48a4d14862944a29870d13be0f1c35f81fb1206)) (q (ReplayFast.packedGroup 6 0x25f60008009027d17062e085f90bee01a401441bd8ab6196c0de497b8ebe559a4bcc21d321d25de2b7859d03fe55b24bac561291525ce0178078828b17ecc244015802a05124b8c015318925be00a98b892db0054c54496b802a62920dac015036925a600a98da92cb0054a424961802a50ba4aec0152a09256e00a985c92b30054bef4957802a4fea0a3c015028d255600a8fb892a700547924951802a51924a7c0152b7d253600a94f092970054ab84949802a4e2a4a3c015280d251600a953491af005446b4943802a4f124a0c015269524fe00a93488ca700543294029802a00a22e6c0150b9924ee2ad865b0ebe1c340de88cf0e5124e62b88f66926f091c348d41713a114ee348853b09a524ce00a936d0c8663122dcc5b90b821892497c03907f124b685e826f21bd24ae1058a2692530914120991c921b16d448648d1876e2342450c55b114105de3b9817685a31d94aa1416782ce0b42484c2311211248e1b3983a923305b46a941b184463bea03ec1b100f91dbe3b78db28277111409d49178252635a077c0150552006c07740fb844203ea486c5bd14712426a2196ae91ef1d84a2648f1887241da477c3c12e35171e2b093248b7f09ec928453788b660821edc76b0a6d0f261799124868319743b5943b27d50086010824331c65f6c088975c80430d04010824504860edc1e088f1140e25721a0c021048a090c5148341073a0ed41ed8a0a86830f2448b801b0b8e090c4cc85bf049e27c44968a0b050a45ec1a0826f209248fc08598cd2fb516fe4cc83c9122e171c120824322d647bc14e90bf242e042cc66903e8793006c01082a92bd50cae47790a8833f0894c184021804216e42e389230c96006c1208243065616fc497819f049e0f222dfc32b004216e42e3864b0036090412189991416093c14291f28657008449585b90b8e192c00d82410656266412792170036008449185b90b8e192c495832b1332093c1228243140e25e412083bb07de2754085890931ca4112195c24504860e4c3858a070b7e0c9c00d865d04821d7c19588f7079345d414d91f28657006c1e4824504823dfc90b925f049e0cac4c8894b0f86157c46295668043006c495865d0b72171c32582450482090c01085bf140e24b44f2895512fe27c42af83c10ebe485c8dc826f125100862dc85c71246192c010890d125d24561228241123100862dc85c71246192c00d8241048624cc4cc8a0b050a2454bed91ef22f60d0401049159266282c122891507520d8418e815f12f124ce2dc85c71246192c122892f122a0f041d58361063a057c4ac492f8036090412197db242e46e4920810b050a41c41368982925716e42e389230c96006c121899514fa24ac12789eb125a281414283ab22f60d04bed802184d6042c010492d848a0904121839307221d34ba2492b848a0904121892b140a281c4b983c1242d24ae00d824104860a141d591ee9253642cab3492784522b2a491d88f003524661b48a16921b27c41d589d891ef006c0cf83c1049e25521edca0712f10d06120824323de09b48bd419f848a090c1e083ab1306281c4a540218b72170448c905b06d2188a00dc01b00420d04510819f004a0b04258434187b6006c0cf802500422954122824114e6196c4c9894102860d2c1a9834113cd0f6e010801b033e0f6c50088f7073a288247bc19f05822432010c19f121a0b0401083db11e20e741db8a0a8043248c486819f0482090c16081110226009412285b90042171c2e08927125210b423b8a110c9a23dc82290470c4611449d786d5248a5c44990803304da091c9e0867d23f524a62dc82410b82189481f4927833e243407398410222044c2dc89272ede23da493c19f121a528c408889f29d21dbc49180e7308219544938675148e158453e49278b72090413a827b2ede45d2491c19f121a039cc208655058226544c283db0446260c1ce94a8924309c48b7491d8c2219d248cc241207d2426122836f1211245648a89bf0756275248ac3bd0746282a489c17109a124463b5865b290256d2486c19f004a006c258490b8ec66182484c6b3063d241690592b104de46a2481d20504de4aa2480c223291523ee30794ac91ef090cb4a419d81b6067247ac21f2fa523ce69f88b891e328a41d589f487b709141218391072608243a798408037067c1ed801a91d323e4802900291c742f4853826d20111d6e10f983287b70f6c2e38025004211dc2dc975d0c9a090c471875b1221238e012824311e2238c05d9101219e42dc14d88e914ba576451448e9817600944798a150cb6036c474954912b923cea79821f01a652a432a984091d3116caec8a1b2f7a15c4479892c91c7241447d89170cb60edca6893e911d2242cbde857111c623ce3a1942691e300943ba88f1120a245c32d8fa11146226c40488ad11e64ddc47448f38ebe159c45083c12baa242c2df88f691e3090c3adc0bb219e42dc14d90ec87b7171c012802108ee04442e385b90c9a170412180130952044c202862526360f6c4c49245087a5a521edc2412089006e2dc85c70482170400d864d131612a408986252089006e480819f0036291c4b28a4f033e0094cae8a3c803700942ba801b148d009607986693081006e1ed801b30821d1ca49401b848a0904012801b0042004c10783490e8a509c49b43db947a) (q (ReplayFast.packedGroup 6 0x3a742708ee50876174c51d803d07fa20649ad89fb146918b608f8a1705d618b44db8f148c5b047c03b8e9d09c213942c486db2dd6285c0a086d91d523b2c75f8ec71d623aec217803f0bb60ff440c935b13f618b475646db823e01dc74e86db1cc2394418587a389ca393236dc11f00ee3a7436d87a309ca3ddc77b830b1d051e8e36d80df0882047ca67827513b201dc74e84e509c23a0c4b987931046230c772830b1ed91b6e08f8a170db20bac36d89b71db91b6e08f8a170dfa0bac03b8e9d0426160c2c382050db61e8c272818f126d1e8e08f80771d3a139436d8a17023e1bf410985830b0e08140c798048db7047c03b8e9d09ca3ddc1858eca898b01dc74e84e11f25047e08f84c489fb0a6c7ff95ef1e6113163278ffe823f13147bb84c509fa1b6479a8ee106223adc5138a1705d601dc74e8589023e010cb7581891d9e3dbc0ed84e31d1e3db401b842f2b5a20649ad89fb1e1a18b602d9698823f131477083111d6e01dc74e811f09c63db208fc4c51dc20c4475b84fd1cc210f4adb88230f263b8436c8f35142e0bac3a8820d0af2047c786457980620144136807889fb1b6479a8ee106223adc0948a1705d601dc74e80df04b2104474781db2ef2138c0c48f771eda398436e95b72a6e13f2262c30d0c9e3c0a08fc333282618b4aae411d9c7e19ec03b8579098a28ac02993070986103c29180750db6047408f80db04421e8a513c1411de23f6c1868f72828301dc74e84b709ae13640a04a17944e285c7b48f4f061a3b7a3eec7dd07f928a600f8296942f289450b46d98db20bdc17a82f31e0a01dc5148e9c947701dc74e8a3989ca3a0a36cc2cd1e2a1b6251bc4e11ed928d67d58ee894672a6c54b851b153d1b6616686d894630034aa54a2f80ee138c74e46d9945e1b647704a2f944a3ada516c28b072d28ae77884f7098928a62728ea8944f0d2c50b8a25144e289478283031dc1289e18382ff1f05289603b84e51d3928865d88f5a943b0bf4a2f49af935e15942ab8bf89437286c01e80331c99286e75d802f1cc92866b6396c4942f285c50c8eb505fe3ada50cc30506163d3a50bcedf1d520c047704a159de259547544a1182265ba2507c4f713f658acaf94a0d962a0d645ba41638086058a36cc6d91f060bcc7a54a0b8bf2189230bc4110c2d28262c38589315d281637e862894073ea42c385891f263e1c22096a51cc928062ab8bde93ff00f4a3649fd93f627e477449fb89ee4a6211dc189012505062c2858702825acc11d8ec693f3161c2c485f713f127be33d867d13de3bc24fcc44b084527d62c385851e7a5acc7da49f38daa18a24f8c5870b0a3d24b598fd693df5b3c76e49eb803e134a4f4c60f0c262f924f3c1191e95279608882c493c728742ed94e32e712786126964104ea39424efc03b2fd52776c758b7693b7057cca049c98426081437e819091e333342ab8cc48dc7005c047452d86be2f6203bc0770aa608141068ff503c5037606e8b9a80ef01dc2c18585095a38146fc855f187912b622e8c430aae30ea22ec5590aca37fa11fc9b11a8108ee7ed83111de105060a08ed91d520bec75841418dc63d2c17c8f0480ef050425689dd00ee114478341418b061624255847d090205047fa8e908283114403bc4ad13b612044e48141095a276c24080770b06162425584451fea3a4a03bc4ad13b612042c1858900ee12ac2298ff51c9101de4e484ad13b6120406f823f299e3b6c0178275047610e402983e90b06162425880f700ee1e249ad967d08ba1de47fa96b4847f12b44ed848101be1d242c187550b1208fc74184dd0e0212c407b89df0a5a09ec01888f11fea13dc74b452d8b0e16147828ef10dba14b49bf423f895a276c240823f13bf3fd474d423f805e04e406f843900a601ac1f4855304261d242c18587040a1d542c28701031e5eacb1484ed0dba1844b6789731e961e2411f811926b61de422e967c93932724256c5850b125aa4256847293b7276c4eecf8b09063fd474a49db8b06162425585530426160c102820d0b0a114c7fa8e9504b2070409c818f03be2c0c2aa8b009393160c2c48fd313912766028805308f5275e4d78d6093ab0034b3249bb80a626ea4e6c67b0cfa272e7c796cf1e71272675184811f8912b62d985bb0b0a1624b6493c908ea27240078017080a4f5c25689c90aa63a8c2288259027213b2256c9c90aa6081410684e703be3fb476b8fd71d463ec427b81c1095927267ce84831d4521b62b088d287df0fbc8f790bf053a45aa1a2d69f15ea0e8457b432186c221b4bc683450e860c824e2c0412a35270e0448159315927062b09742937f5a8caac49bd9756146c5d249bb89ee046c291885f26b6212cb1749b981da03c44a546c98d9205d428849b78bbe1bf478e49b5836e1c7cb5083952cea26ce0f394da93635e1469d855b1aa926be5fd855f1aa926b61109908935702dcabb49a9b0460d224d3c56129d12696362870293471c342af879a8f7308643dc49a1898e14424cfc7b330c9267649f818e933701948c849998c3e18742e649958abe60a24c9c76b295d264605c93ac8e571d7c34f835b0e5653d4b5e498d8ac24f724a2c94503bd262e17382ec931346ec17e9186930f12f4b25498581e200a24c1c3631abd067e2b981ad033d25fe11094468d93143caac86c905c9) (ReplayFast.packedGroup 6 0x1d477b811d027e037c772802f0272085408f8ef1142a046ca3589f90f4e168c5158e44823b39440178ef7042a01d408f80771d3a292477896550f4e1ea49ad884b0f162184b46811d09c23c1227ec9ef2039063621f8a46827f047c03b8e9d1dca174c21f946b1de2135cb678f05143a3b7203ac0750f1a3bdc088850280eb063403a813e878b3944732803f146904fe728811f00ee3a7409f86970bb208540a08e65007e56b4b1c8819103e1fc444b820d09b239c433d86a9146a0f1418a8e611cb60eac76143c58daa394408f82130b06161c49b93b109fa146c1e28bfa89fb047c2c38bf7078b0f04730420d8d2e08540a08e651c9a13bc25b8a1d144d0506728811f00ee3a7427184d51c9a39c401d867b0236050426184f71cd23954c6a80df08221b744f095108283047c03b8e9d0b06161442a87af18924dea09fc0771d3a3a0427284e11c9a399409f842f13f904fe72885db00ee3a7474084d71ce2047ca354075842a3c1c0c68075028228bc08f80771d3a0f1409f831b09c63e0c7828f9f2c7209ec27e80de827f085403a8a2f1482161c5da821500ea28bc520811f00ee3a7409f8a1b104a01dc74e8751041a279c26b83171796292c1ca83ab16e104fe08f8077027e3a721e2c2151e0e063403a8141145e047c03b8e9d078a280c522813f89aa13847ed8f051db2046c27b8031027e3e643d4878b0af129160c6821502823c1c03a8a2f078a280c520851b023e01dc74e8a1b148a20967828ea91dca135c18b8bff1de228ac50a94370f4e174c9ad8824948b01dc74e87510b0608344f384d7062e2f14525839507562db2501c0771d3a136418d84e31fb63c1427b8a02878b085403a8a2f1482047c03b8e9d0b06161c2c28589175e2e941e284e309aa13847ed96351e0a3b6408d845b006204fc7e387a7027611449ad98d11f650f1610a8075145e290408f80771d3a291450d8a4d1e0a135c18b8ef1142a3b741e287a6949b01dc74e87510b0e08344f384d7062e2edc1ca8b6b0756292e08f8f6d1ee63adc2ed946a93cf047c7cf8ed909de176ca1b96cf13cd29163a88587041a0c5418d815f1f060e5457f83a916d5290610982052fd128be08f80771d3a084c2c18587040a16144e89417031e04e426c93b109ca138c7828fdb1406101c27b84571a9a353c5fb84fd0ece0684a2441418b0e160c0a0811f031a3c1c03a89d1282e084c9d88a2e82830634783814102be28be2c1807727ea3a720a0c141145e160c03a8587042608140c7869709de290452298049483047c7548ef1005e046c50a87a70f5a212c45784c32c1e13dc77498d501bd28be34b80771d3a1364b678322945b3b747548a1d1dc9219e2da8622828301d410a811f00ee3a742c385850b4619e44f7867d0cf628845178a3f0282134c26a8117286e27320a0ca2100621a5c78b8fa509de1004a1f80df04f6589a03ac215023e1d443a4820d0eaa01d41b288670d2e050438085a30cf227bc33e867b0c3a28fc5208f3f1e2e0914b3d93d11332006451682e89483161c2c296cf09a65b547844a2f8b0e16147de4a2180ee3a7426c83151e7d219e03a88670dfa290478248678e921d54b11414180ea0dbc36a87490eaa1a5c3808451042a047cbf18ee50062176435388b10f9a092c1368f11059620147948111053a3a4203ac6d5042a047c03b8e9d0282181c37e8a2f0062114452085d91496273435388af11621eb43c888670f9a092c136848d00a6288403a8ebb09b24c1c7c74a4b8daa1bf45208031023e4f0433e867b13e3193c4f84a4189fa3e0a03ac11f00ee160c2c4897d16862d245a58e7900e928be10a811f1e0a27bc5208ea92fc628bc7724a4193de085408f901d08a23b920a0c2150e921d540a08700947700c4a88414180ee3a7426b80df023e05042708ee51de228ec2e9946a947b0dc41b78b7494430dcc03a80f705952826696851b13a108562c18589085a12aa0c6c21504261d242c18587040a08343aa8e5f147a04e40c68a21085a3d6c5d884370e0e28247aa4a21840a084c51e8139031a397c76f80771d3a08542c3820d14823d6c51084d702822e2c7ac8a091c81290651e8e5f14823b7a523c27b2c712906018811f14823d4c523878f26e22924b2a8f58949301dc26a8e9c948f00c42bc8f0b2c7e291613d8a4388a2037a520c11f00ee3a742ed946b1eb2135cb678f69143a3cca51ec215042608141068eb5147a3d6a51fc03104da51820a0c11f01be533c0a09660947b084c102819500ee3a7426c8f591dbe397c018811f0b06161c2c284e509c628847b48f53085a19ec9e0941702be15da50ec5d71439288610a82130e92160c2c38205041a1d543818a2093f3047cb4687890f1e4d6c9b889fb2caa27e475f4a37a87e0d2251ac11f1cca4f047404409823e160c2c385891a8e10246a74a278b0e161472d96b31ce1285e79c96991e21280e7cf8e810c5a3e624fec42d0db2037c5048e69087a3e1a412c9fd01bd18b6018862d2b591b66216843b140518b69e78578828320942bc411f80ee3a7408f862d02821b641858a388db31b647c046db80ee138474e46d9828218b408f80771d3a28ec1858a37028200fc08f85e30c5a533c06f826f0baa104436c82eb1e6a3ddc78e843b0daa54e41fe4141823e1b6c77b862d299e050477880df00ee)))) (q (q (ReplayFast.packedGroup 6 0x3e0c013805507ce207c44b804f09ee58844f8414181be01dc74e84d7299e0244778411d80ee3a7474b84d72d9e3a94b108e8a80ab015403a8fab01be009c21d847b1dd20246013811f04de58e202ac58900ea11542c185ae809f009c03a85830b0e10bc08e8055009e373c22a8583004e10bc2c383f50e921d5406f80911e8e5b240a0870109de389c09c86dd04b23a920a0c0df004e01dc0a08e9c8123037c013842f00ee3a740488141a99e4a649ad881907ce28e2048c0df0e92160c2c387550e023f1c36e8e26809f009c217811d00aa0fd403a85830b0e013c0a0819d01be0814c028eed04de00fcad6862f0122207c089943d09de3f1c44b8e83096e58844fa42058b1216140a08475002e003cb5b8074833b161c2c1804f028208345d84141809e009c217811d00aa01d40a08455004e10bc08e8055009e05041028213033a06441a5811f00ee161c694836d11a636420cec027085e047c2c3820d02b234a20a0c07501be0504741825903121044372819c88233d5c7a38e8c833b047cbb44141804e174c208842f023e0f9ca1b95c71031013e013842f023a01d408f8587028203ec6948089009d0506013842f00ea047c3a485870eaa0504381870708aa1acc6944141804e10bc08e8055023e161c0a0819d1a3e0da463b8d0b081233e4160804f9aa2013c5614409849e607a0cec34b00ee234a08ec11f00ee1d242c185870eaa16246a18e0f1b8a0474359870306960dbc4698da2823b161c2c485831c1e047c6a1807500ee084c1028e13023a1d9c0448ae9199e056411081910b2a0db44438da3102a63ca02ac027085e160c2c3848f00aa1024b1a8027085e131403a82130b06161c10285031c4e373c0448aed2bc201d403585830b0e0d2c1b6819d1b51140e013842f098a01d403582130b0e08146dc808915ba05640c8834b06da1cbc6cc44c5823e161c69b4409804e10bc2478055023e161c20480fb1a6d102608f85871a6e050603a87490eaa1acc508870081f7084c10295e280ab009c08f82130b0e08142c2847f08b637346a680551c42578c5d740558b0e16142c18e1d00ea01ac03b876701f62ebc0448aea804f0154013411d8b06161c2c4811d1c1d015603a85830b12114c2d740279f26009c03a811f00ee1d242c387550b12015421696a51f0e050420485190a3e27445a2870306e60d2c4698d1e8283015403a842d004e05042628371290d131602a86d901be0fae21686288283084c3a485830b0e08143aa87032bc22ec202ac0270e92160c2c3875500aa05045d88703078a0fac3a480270eaa161c2c1805502822ec438080752c1a1624b528f870b0a373c27b8f8f09a612362de85b50c490fae1a5807711a628f21e2c11f167d0b5e696851b1a5105060138f9f02821b7406f805513e50506013811f04261d24102875502821c0cbb481908283009c02a813f00ea3e7c4e6811f069606242778ebb096e272c16b89d106e6050468d42d7804e01d40c484ef096e272c75d834b00aa04fc7cf89cd023e084c10295e306da36540a0c1410232047c03b88a9115e1fc43d682d7027a0e7cba1413f823e1d242c187551bc262ac696405580aa009c7cf89cd023e04fc29488611156050635385d91dc904fe0138f9f00ea1b7422a80de80ab009c03a87490eaa015422a870080ab01d422a8054823b161c2c489bc80ab009c7cf89cd023e162406f85d10dba1a9c455877d0c2e01545d580271f3e037c36e8075009e044c54f404f80ea01ac03b804e80ab01d42c18589011212c2027c0db12fd009e013811d00ee3a74109820509ca0642013c11d00ee3a7426b86db1f1e01d408f81891dca3aec08d803b2d8a4dc43e480550db601d47c9811d03123aec772811f00ee3a7426b8f8f02365b143d3884b007608e409f8e911e8e3e2c1f585870b125bac7c384f71c86130479c83171a86013c013411d8db601d42c185871f2604745d884550db63b9403b8e9d09ca3aec26b8f8f0236047c06f94cf0baa09bcafd411d8db601dc74e814109ca3aec37e811c8283131436d8f530b06161c0a08bb1041a037ca6782733009083622a807482831acc36d80771d3a135c7c78075023e1d242c387550b1250844e887072dd63e1c27b8b44827f1b6c70c405581be533c1378884809f013c26280771d3a135c36d8f8f00ea1624b758f871c86015450b411d8db63e4c06f86d90822533c08f86d513be3b9203ac0771d3a04fc03a81411cc901d609f8e7500ea01dc74e83f5023a3a0437083c509b2083208ec11d007e04fc10a811f00ee3a7426b8e712b5a208c3d796550f450506270813f1cea08540a08e80878b04fc74082151ce219ec1e2413f8eaa01d41a58749027e1c0c1098205032a047413b811f00ee3a742c185870a0608545d89639091a3e7c2718ed91e56290a246c075023a09dc08f963900ee3a742ec95c9147e00244ec80532bf6037c24698d509c63afa281c13f00ea047413b8031023e01dc74e8fef042a1764b1c824b1f261f2c27187ad1d9625f4ae4413f80ee3a7426b8075023a09dc018811f042a28942709639023e3e3c09f8ebb0f1e4dc4b2a413fad1a58fc246411d80ee3a7408e8ea909ca04747548e511dee085403a811f00ee3a7478289ef0dc2138cbf18ee4823b085403b8e9d0272047409f84d72d9e28b4782413f9ca2) (q (ReplayFast.packedGroup 6 0x5ec368811f071e04fa1adcb0d16260d6c5914e5fa3ba09f48184d05a11e4cc48ef85bf26111aae13186ab04c11e3e3c789d106be341272dcdbd1b86309c2b28dbd29d2363a53bce4914ed142e28584ee9cab05ec36882d9069114ee29d84ee9ca317d43694c15873a0edc60a4e4d868a2c22724c3b507820ea46c14e4580d22572720c5af098a0c8a71fc3af07760ef46124e338d8a05f2713c51f17053886b0a84a09c33083c1008190942f2c7c50b8b1a9c2713f43124e1181520a5a265c4cb0a211c7638e87191331383e27e93ae9bff011c0c94dd38eca1bba6d9c7670eba38e26d4c5d70bb647b20aac0a30941051e0aa81469b4716bc30b84ee98af38cc2b2855718ad36563a987470e0505360a680288fe75eb43f995f29b234a5c83184332535359e4ad87009abf18e44ab4961818625826a9c11f1a9b04b45044d438e3e5c3269bc5e32c76192a694c7730f4d29fe00b8a7e9a3f009c2154d0b8d3e31ca03bc14500ed29f620b8a7c99fb009c2144cf980c60982667c4950955077e11381de8b0f08542c34c499892403c21f97ce98b35964bbc4c4f842a099a624d0f121ee10e48064bff867604fa364c1e70d912fdea8e86cd0b992ebe2b28bf2974b1d744ca4b89971246f421a91c2971310ec21791ce80f3595c03c4ab38b762aca5b5d5a52de92c06bd3915095eb051421346cb8d9e1b2c2e6454f836a153a576c2970b860ba2574c2a90036199c33189712e792b76320813e9567170c3694a818dea1bec09f4a7f803e05f253ecf67096129ee2628c8c94f30f045c24a6d94da29e497286e125ad29e636f86e525b529d611281dc94e712549e34a71ae525be483d8431210500be017928a94bf425c21a90828b6f16dc52f92b694df441480890f494db4a3494486dd2509194631b8650900f0284403829094d7027c0634a53aa5e230a4c7c601131d00be01792e292e7082410081e09047208c5298c1690470edc1da8c348f7b32b428d8ca683b307640e9811e8f2758143de882300121e4c4b94a69ad2e0ed41db8be694cf0c14afd4a6580925b5a531c17d023d29862f7921094bf4b2421f906894bb08944484a5ba51a0c4489b4a578bca582252ac4a10961032e02480ca94a70f046cb4a518316060c3174a4f8316060c08f4309861246ea526c62f0195292e4ae811e949304a40144a47821e041408f4a2fa16e17548854173ac660b8c0b98a2e948b18bc0144a43927e4e7a520d93713a128f60da854c947325b42a44a35860a0c248f04a2f89220d1c2fa8620945b176401d96ac945719ecaf84a27b1061482512c8650a4128863ab874b0e050b5e16b89d0943725c406f4a178a322c5250ac31125b5282626282e49407474487f829d248d27f61c7829693f325b42a749f1871e0a6216bc9f105ad27d6150910693e3147c28e8d4e93df15942ab8c2c93cf06cc4f0c1af0051266e023817f030a18bc4cd80c9039e08ea4efc0ab08f127661e7816f023d273611680e7023d262648f89892229272e359832486430b6419049c983421d7c1e0855f2ace52d4a3949c585125a824cdc0210c5e011c4a680c892fb1d142ce494982e2064239cc75d0e721c9437449458bb65ce2077c0ef057d1e2615796748d2b1254a2b406380c6017c08f4135826a1a54b3c402fa2924b2c83889450f26208c01783e7257d00be4a2878926b609f401792d9319e589c96984db25cd2516029827d087225ca499d07108824b8a457c0590102015c10b48ab8bb62e22412c5d728dd1f260e7811e8f6302a408f47af8452518a3d4c11f12ba1d223d3c6c50e0d1e8e22685148f1f320c63689d106aa31ba013c02713351e36013951a8f17009c4e24145804e05123acc02712891d5601389328ea3009cc354749804e5bea397c027324918de01386368db7009cc9d4015804e005236cc0272e6d1a3e013978e8d1b009cc834685804e630a28bc0270a2d19f60138fbe8c5f009cbca4617804e1a322d7c0270d091626013984a8b0f009c9a14585804e523a2c1c027303515e601398728a53009c9c04503804e3f3a27ec0272b391316013868e895b009cac1448f804e252223dc0272b191046013952a878b009c97a4259804e545211dc0272849085e013938e842b009ca0e4213804e4f52106c02726d908160139382833b009c9b34141804e4d92015c027005504fe0138758823f009c10b411d804e1a34b7840df92b61c0a048c027039e5bea03bc0271336109a03ac0270c7e24ca02acc590959013e2e983fc804f085402780751e0e115406f80551f9601dc01394cf01223bda03bc07500ee3a7476582591d3604343ca4055809e01dc74e84d900aa3b2a07dc1130475009e013813907ea526a02ac02700ee3a7426b96cf1fde28747a1404f80ea0474508811d00ea1d543a480771d3a009c02a842f009e13dc0a084d7033a1c0c1a586d508aa047c07d813f06e61ec20ced58700e905060a0807508aa009c74b8039033a3b1c0138075023e01dc74e87490eaa13947ed82050daa1c0c9e081890cfa28841e24205823e160c2c38bb102b228220cec07508aa04e40ce95870d6627241e2419d804e0fd474f4141b1a601d208ecff500aa013c27b80771d3a0474741825909b23a5a08ec02700aa10bc02784f70282037c08f83e7103e225c08e819d1e0a1b7427e419d8542) (ReplayFast.packedGroup 6 0x3476b408d1ca0ef49d48a982f923b5363e6e18d8f0772309a839c3b3076230d2821d043085135f66be83a71b5d304e6c28c110c22304a3c6c04303ae07443c6506f84de442a834c7010c2e2662826c5d9267934762dd941f111517262e48d1d17e60ee46a04da19b420c3417992669b43471c17b9188931344444c445c98b9236841df8c188b930ec42e450499f2646da821d3f10289410633497a89f1702fc1524f43840e3e2a29ec4f30a7a13ba3d4c5b128cd19de4e88677161904b60968f428eaf090419c87a88e971d5c3a58706a077562c3a6954ca03b1dc4c77501b86fe0dd43b886c70e013f6e5fc8c0117ea2ff4c0c8bf29fb32c3c1a68b129f9f3f6c4b8440ba51e102c7ec847d21ad38267048fce96032c0485048f791ee2bba12ec25d0fed18de31b98bca0232b74239500f98de543463d5005af4a1a2c641c131025a320c1714fab93a23eac63886111a5d3eae30a98429c0f3eac7038cc90c1e332a29ec53d09a53ffe56e84789feb0d3c5b04f598c222e825a8c359069e2d4231ec63d0c82084cc744b839eb2348256ec63d15b928365068b3e86b72e0c1ad4fef8af2313a7f6c3c1076a34927efc1292f653f6e321863f150119de1ab8b388a2f19dc28b4fd9a51e43527ebc5752f8900de01f80369fa7158c61a4e098c2a38246d84fcf9c1232aa7e5c60f193d3f1e39d94f89f8b3ee4c664fc18ee21c027dfd79708ee11d438d8a808b07160cc664fbd8712594417447339eda1cca7dcc5bb0b661892782cf0517393c563218f15052d3a6e01c8e9a806f00dc01d909e9f6b1d343a1870095672acc09f48678b7a219a266c4cd14713ece29d82129e7b3cf458b4fb1a53e12c262fc9e918be18545f14fab996237043088dbe93df27bc58a4e098c26183c6564871987e367470088711c113ea661f861118813e967058d9f077231027cfc4f309de15bc2694f9daeb255627ccd40913a13e4e7c9830b05e644ca7c9d25d05f2451a7c7d189222e0bd48d64f8b83fe077262bc58b18ad1e4e21e8792915f005c4574a3b84f628ea4b4c02112d13e1e2ff935097db0ebc5f64d4d8422353222ec56308b925ee2ad897a9b670f04a4a490d8b86243216fc71905bd35c63b28db2939b1a2c6b843d187a227324dbc317136d3ac63498eb094af113cc58471788a6295a03ec71700f927de1f489f69f071d7cc864f81876e616a480c65b12013dde3b2948c8d3b1d9434e4f738da25c4a31ac2253089160e31a85829ee34e3412e97629edf0c2c186913c9edb003c9e64f53814a02a429446e3801e1b8a685cccb1a1633327a7cf4f1ea60ecc1dc8bfa9ed30c3417b91929eb70d645c24f5996920d6458f4f579b42159460c47798ef2592a7aac5bb002e4ed27a9cd21077e307a7a7cc5d1b5e0ec46b04f4b8aa213644fc4f498aa213544fc4f47998e5bdc6524f438262047a79fcecf19725d0c65142df85be0e4a79ecb7706a62d5279cc0552e853cd6010894e9807308c1ab8c029b0b3ce479a41f39a4e37046c28dc303e635aa79cd7f507720e7c6504f3597ce605c5ea4f33ad265cd2798d1311e57450c8d982f924b13ca696b91b320d616fc9624f258ec65b4445b4f178eba1a7c3744f1587160c8a788c2270ae6078a713ce2716e93c262b08f08853302a414c4d7b9af630641d68da09e1b2f741dc8cde88f713ac23d858e8a7714ec2794d1b97e2346c1dc8d329e1715842b18c249e131d84a2d97549e0f1d84ae64f05970e14645cc4f03922605c4b75819497ef2fdc09f4efbb14e08b403189cd27693bdebd1894a9de302ac23a4eed818603140144ee982f225824e7d7ff139e5fe2772cee51dd246dc13b906e9dd309e413e902a9dcb4a248cd827b20b53b2e765919b22d609cc8db4ecb9d9609e413592149dc3406c893826d22290f563b483d49dbf41bc21a90689dbb468c954827b20bd3b6e13b826b20813b661318215ac8e08523cdc70d0f353b5e0a28cfc937f26fcba549ef96ea0d7c5c947fd8ffa27bc61a85591bb93b3e65f8cb90aca2f5a765d1fd04de4a22763c1b50a953b0e8da906d04f64b7275fc29d20913aee859829f22fd24be150829b2199030601c80c1125d2fbe71f8bef076e300275bc3a917dd30361ce83b518193a8e2b08ea29d6b40fc47cd03b23020a7c47c4eb1871a04c41744bed873a0ed45f641af872e06bc50483929d5b48f4874829d2369296652c904293bf06d44ef4ea99662093c5ae4a638476298a752cca919d6326c5f087692f213a8e2b38be08a2f145cc3685cc9d3f48dc86f829d234d3a6e01e909c97073a6c1ac835d17053a6e74d89d089971b34302417582ea132a74ec27904d648c274dc35f167924b649690a69d2364cc6524c83879a047a3c7cc830f1d2f46748903686ab2f945e8835517a93a0e74191749d233a448264e97805611ec2774e958b7610aa749c393037125064a0893f06f91e5ebed8797053e0a848c1432b865642fa6ffcdff12b13a4614d90709d1f176c13697089d1b5f1c9244e518ca625047284e8ba4720a6c9454e83a3e60a6c90b4e4998125f6a60ac93f005200ac0c84c099c92305460483ab18493a060298051242139f625384229ceb423c13b91de93eb4b644fa91de9ce30a848704e699946543465c4c8598e2328c1a68c849aa70f341c48d529ccb09f4bf24e61879e))) (q (ReplayFast.packedGroup 6 0x102c2a982710d0a2d2430385532fa22d2a373c5dd1ce91a165a490d70d8a1c0c3b98b4f167a0edca744271869a1c145108d95132e13c41eb840b048e1b9c51a90a9223a09c426c84e322de1a14b8046e7941a1dcc3734a0d827e15e486f46e79f72091c7ad98cd06b30ef48dc434d89e20f5c3738359161a0f5c27886e706b2102c1a68b1f1642154c5068b13219614cc542474b819a27d21a6c359069a42f21acd0cf06b22e22373c6e7161a1b9c278874b219128361d7942c8e97177c2058b1f0a322c6c26b8d91318d1b9e86a83d68d0b1804a5c44f187ae28343b9868531e21b1c27887028d0b2cfc58a834f16a513c61eb8a0d09e20f2c86644f189e2433c1eb44f187ae28343b98bb3132e365438185790d8a2cfc5ac8b1487af0f5c3a5905f07ae1c243738e990816154c34289970d5631ec2788c6f0ee6384a3a5c3d7162a1b9e38497dd14163b721ebc40b0aa60f5c3738b83132e36545108b1f0a322c6c362874b027d2e0e37383d70816154c3428b1f0a322c6c36287070e97234c3b98b128dcf0f5c20585530dce265c6ca8a211e7a091c5a490d70d8a04fc3b988d316791b9e1eb840b0d0a42cc811824716921b9c86b43d7962a2cfc1eb840b048e00843828fb90e961dcc381895b0bba46a23a5cb8f0aa6234c5ba43d78816154c5d990231fde0f5a373c4d70c010f5e34b874b17221dcc5ba9837172a5f541eb94f50e61102e6a1840b20ba418486390db219e0c4e586835b0d2e0c4c5918b1f16420d4430786e7161e2e0c542431386b62c8c58f8b211636183c3738313150a0b0458550db976248ac520902306ba091c7728601178e0c0426f8613223d431e830905d1a86417c9158a41048e42ca830cd4320c242ee58a8b9306ba2cfa830cd4320ba41848148b14a0c32ec49158a41048e408c30084c717262e3c5c6835d234a15545c34601a6f24d1c28785110c025c6282ec6291a87418482e90bb1a863b7458a4d43a0ba2c5482e8d431fdf091c59f4d43a0c2102c811905d21761a5c5c78b910e961dcc5ba8b9517174e44a7a8f808e972cfc3a594012efa1c1c2d785791fde08543628b5304c64d1c00c8b8b055e467cbd284f7230a468416784d31a862d9a830d05d08162ece5d98b14a0bb102c85d868520ba417e384905f23464aa421f929126d644e486d505d881642ec34286b120ba110421e929526d63a7cb4592b0a0bb418421d905d26d64022342cbb3161a177ca7086250d0a181c3858697218d1a1637986f9041a1a14b224b89a1c60b2c3b987070d8a2e22871c2cb0ee663c438390df8d8a2d6286bc519168942ee20590bb21ab12d41acd0cf06b2435276cd02328023b6286ac5331419433e86a8edb04ee09e4867908ca1ab40c413e827123ba45bc867c5df14152e0e16098dc86b30d645d9902328023b645c18b4b167a5f245a788a5102a0f625d9d6470bbe1be437986250bf218dc823435986b2408ca008bb31db31dccc7882c11db12ece7ad83bd1dc90d6612383592c8e181c2ef94e10c4a08342fb870b2e022ecc2998b7e97671a5c28c84db318e2ecc85f8bb6a19b177c3038c710d2e538465d820d0e1642fc65f50cb8d2e4e9c43e8881115a227c59288ff877a23fc7d050bb961a42ec2058697163e2c9459083bd11de4e4c57784ff162523fe39d88fea1933a6434b86070bbe1be437994e1027e1c2c863cb21164a42fe1de88ff27c619c285dc40b069a2c5458690bb217b500458f8a850a322c6c59283bd16425374a558aef0aae553458e50bb961a2c7c5428b250a322c6c37985df077a189459085f72956562c9f6434d869a2c52325c5e31f72192a1a6cb0d217614cc58f8b130a320d341d78b1b161e5e7c26d9378a1772c342ef86250bee14cc58f8b130a320d3458d9559161d40a63848edd288a5f7279ed0291e7a42ce8148441234d42a684883072061416e314824706ba2e4c5e3861323b93cf621e8437233a467c713c5e11b2317dc3124b89ada62d125acc34f16a62d6428c8b5c92432484818413182620e5a52dd92b23660c0c8f048e394b6466a355d1a3250a0c34956440b881612d2173c12d05cd124629984ff0199102e08884b50d5614cc3828fb9319a1e5c40284910816178495181e5251617245348bef017e238a205c4910d561c1425a8fb9319a1e5c2998805091a2e245a0840b251612ac24a8d91306d2e263cb89f50a660bb45c48f052e160b940f397f29713102c9458115281a503c71f44918d561c1425a8fb9319a1e5c29988050922178495181e51712411c5864b899c7e4662248c4b50d5614cc50687051f7263343cb880513ea2e24b8584911e0a4a4c4469853208e5a4c534907097133cf44469681281a570c0f398b48d571aac1ad8629058642a45c4922b14823b941d78e2716fd2e26384968b14b11aae25a86290582193c4fa8bb12456290482d98dd1dca411412383bd268e1aacc8c8b891bd1416e5d8922b148263747fac35d1fe94026814905b05424022854c9f50f2e48ac15790469b0342dc0df912093c3428c0df910e872727841c94c1389520b2a4f0c39505122782608cd851822304c3088d80a13f11cc29cc4ef0a7213ca839c54509d90e8668a83a11ac136d638e83929b0350cc6c083ad1b69365e8398d97077e305a08cc119023649c284ed3570f2d420e0108fcf0f2d) (q (ReplayFast.packedGroup 6 0x25ae082810f00551ed61c481b886270b2c3da82c2839707b40e583130c9e25ac5e08bc30c22425c13b91e892d707b418989318c9e102a47fc601176123be8f5827721311ed608482be8c13207c36e8a24862707b430481cb06261e4e2ef86e6862718240e581ed17860c4c370909b04ee47b2189c60900ea0c945e2815f06262c0a373d43f208d1a1608882ca8cdf138c19246098c92072e03a81cb1d09102e958906304f646a20e5cbc50396272c03a41cb9782181c03a813902be2c0c5ce83c10ebe02fc2b381cb0f6a1edc44f88cf2a7619ba189c3c1251507b61898b2303da2c7c59091f100ea0bac5928b170c9e1584ad2869711de2bbc0af840b0dca63d484b915f00f65b1c09e440bab4a4ac483192af227618242708793252d07b61898b1f03da2c8c37098e90c0e2c84c02922b0c922c942058b170ac223bc99d98f508a22bbc5428573094a0444239932088172c94c7298e90bbe188c4b58f9d0bee50c4287958b117e081c25b84d709be2c74ca089c915dd07b61898b230c0e2c7c590876b300a47c49158649164a2c5c2b0867131ea112c228889d2ab207b445a8b0f0d2e601a068d5a901a23e52189c0751d0a2c843038b1f00ea19c445188a511062054592956907b22bbcc2b8b1284e31d7c4ca41eda0c64a6c94b92b500a6271a0a6c161029901d603a81ed13a21a145a58611169209c4189835b0cee102c3738f9923ba1cb613b908c8dcf6374b9f955905822d0c20393b91511102e20580f90dce50fa205c67708161a42189c07503da27443428b4b0c2224943428075062601d4c7481ed16921a1413886910e5a19245a090470c0211442528111098e11cc927472d951227445a586110c922d3c82398f50c02155c2638b4686271c24a1f97dc83db1a1403a81ed06260d745e341ed8d0a0c4c03a824703da40c407c827d23ba50fc2ef8a5a83db01d4342831306ba2f0c3b5834f16c20d6c5e5872d11fe408c160824d166a637432e9635307a07b44ba48ff8c924c62396c35d17960ef454f94ab0ac22e82189c3130d0b2c3403a868516462c941de869f25b634dc96c468580ea09c4c028b0d0d0a0d6c3ff8b1f2e7e6374aac8b21080e0b045918b19150a1b949dc468580ea1a145868d370e5a2c92342c075161a193c34247ff96460d4458746858d0a1cb46794685964a1a7c95a407580ea2c3403a86850e0a1a5c3ff8b1f16422c4c59283d9101a2044456889f11fd1ffe3ff8704924b193c95847ff8d2e1dcc3ff49218c9e4aaa48ac0a111ef0accbc9468580ea1a145868607163e2c8458983af069a528a342c60700ea1a123ffcb1f164a3b4c47b472d877a4a2a342c773163e2c8459286711146220cab486848a630d34be943d7a9124e9a1accb51167a0d4c59c40f99db6248203ac5310ee60f2c03a827101f25004c7887070d86408c76c9347189e098c22b8017055e032c32781779cca5a5207cc0f90a620f2c3b982710c3e0f5c379817716962d243038651169e411c3ff941282ef03e41eb86f304e2187430f85310ee60f2c48a8b4b16921dac3568a1b0ca22d3c823824d02ee08344aa89471686611c59341779692245430e861f0e161c744b68b3b141a2d1c1d582c10aae539c54440f987ae1bcc138861f0a6201d41a780f9048e1dcc1e5865106b22d8a07cc3d70a622454138861f01f21d3c0bb868b128e069629982c481f30f2c37982710c3e245434b861d0c0e0834385871d12da249407c8bc916de2eec1de8761034a155c39688cf118a220c40094ef16660b044988a9c81f30f2c138861f0ee6194448a861d01f2286a510c20f111503e630389250af6091c8239037141a0b0433890bf1132226c5b98bbf15421f841d181a50442613407c953e941b530400c9780924b2f0485f8bc487af14c403a89971b2a24941eb46aba9124f721ebcb4b16921dcc2bc8607169e0f5c35549258ee615e41a78b5d069e1dcc2bc8b5f0c0e2d8c1eb8a8b31ea15845aa43d78582504c1eb4531924a14c459e8b4f076e3b92492c6070a622d245a58b3d169e0d341ec4531848e01d47ad83bd02d10f5e327904682d3193c8dc407586262d2c5a483d7169e01d476c8a8929ba13fc579407586260f5c0b4964704e2187c30e87730de619448d48925143601d474543d787ae05a434b831316962cf45c58b4e87af05a41898d211ac2234440688ad1aba1a5c7c08d6082d30c4c4cb8d950e0a181c1eb87730e0615e435c86c516962d2459c8b4502d21dac5a78531164e1ffe16086ab951263d42b08b408a631974127866f0ffe0cc21ebc7050c0e0c4c5a48b4b07ae2cf2278d3472e321342205c44b2ab10f5e9c8834d9a7e2042189c2470c9e46a2138c34d161a0f5c138834d24560c4c52d43d784e20d3491583130d550d361898271069a290481489d1217618545208629211a09dcc93434d84e20d3482d9028869b091c189827108162ec41a68f3d06ba0d3c5b0937909aa13641ae8629178e5e7c3098303060245821a6c271048e0c4c5c990bb0c526462189c271069a48ac58a83130c52417a1a6c27108160d341eb8a41219d0f5e1ae834f16c2416cb8e8bb0869b09c420590291762135c3008629204509c61388b0d04e20d3427883d70816154c2988a5a8d0b3b4c5774531963e146458d86c50e061dcc5928531162509c61a6870509e2) (ReplayFast.packedGroup 6 0xb2c162822f270e06540b6986711160afc6ca85f312e108462fb84a082a301bc9fb8203051a08b41088151096619ac1f683991232064c121848f05da12820a3c24305120e540a382e4891f054425542ed815a252a0a8c28d00de0e6411689190406064c247866b2ec2090c07393f70c3a12947ba82c305661d544778151129a0a24aae82ed03c631ec63a8c7d18de154c48048ef8cd601bc101819301ce0e64146822d1232123c25284511eea4d5c21697610f2603dc3c7ca6920e246e490b92cf257e43b423f8e8e8eab090c3aa428d896a01bc165822f032a19ac16282af0ee6090c1468192842301bc0b893bd282a0b2a101c2030422065210bc243008e0284b00893f042d19ae03781930732219cc72866b05860b2c48c941502de619c3c782bf12a20444477478f80de19ac165941502de08b448c964703260e6424786490d2b05643c78a348cd718a4c7486950be623fc160866a92b3146c1a88c8691ff1a54162872d8cd212c234ac69500de4e1c117819502da619cb23864903260e6401593bd01ce0afc16281112ff6219c0ac946905ca0bb41a3466b894a19aa34ac06f045e591c0c9839910ce4e1c01598e927ee1a54160829307c21d0c1ca815905c91a56037822f032606540b682c50c52112cc72869512950e661009470868f31dc4e8851b18f5039e03794eb0e5a0b0c073806f03260d1c3829023055e50049fb82cb2ec21f541cc8c091dc9039e0738fc500de1cb4b2393f711fe411a498c3ed14c91cb63968346896717dc67e43ed9b2a177ca70434780de4fdcb2383ed068e12ccb218efa896712cc165434780de064c1a384b305860fb40a982af143612cc16183ed055e0d1c4ac44b380420d1c073964700de4fdc1179387032a0fb43c9934719f25c641609643021e37fc051929f09650fb681183478c52039e49880e7068e591c03793f705860abc1f68919282a3bec0b785bb253a57e450dc111021d2566066810e9263039c81148ff8bf23bec16546639b2a198c4b848ef8fa26002073c0e700de17e49fb96471df60fb61a382ca81cf0d1c1f682c30c3e0b2c0738269208d1f460ac878e868f0d1c396cf7500dd0a3630e861f02da083c50d894b0cc60a3415f4695815a3ec21a3c34700de064c1179387032a05b4010964727ee408c3c9929d268e5c6467c804b0b760b044ac95f9021e028c7d843ed8c92411a1a3c06f045e19240ca816d270e619c82340f98cd24a7c079983e80eb1114aac406f81f201d4742834700ea0fb407c806f03961a5452c43ed80de03e41f683468d2b3a645128d95132e0fb459d868487db3a645128d952bde29921a3c06f13ea290407c433dae16108ca5285ff068d0c76abd8a5884d35a2cbb782be820302fc05d8aa281f3193c03789f501f2044403780750202072c1344101858a0aa403a806f05d64cc4847922923be59843e888a681f318a4228864900de27d4088807500de4aac18e8e8d0c5210b4175936301f2040218ec06f23bd07b633481ec85b73b7472f82790e5909a674691de84cb40c421c91cc83db03cc15f41cb855e1e4c161832105263d541484177855e1e5a087c1773001032e1db839d16e501be065807511de1ad4359833d00de07b401082690396591c8118ee5063a0b6416d83ed021e556430098dd1ee2019cc51826509ae07943278eed05963b4cca0874314e6191a087c0750d5e1ad43598bb10c9e043c22b94592d46180ca2b904131461a542e684a50c8e0b2c3a18ed2821f0b6c35984e108060794087994103521dea1f6d4390dca146c1f686012a7a135ca93909304ee478a1f6caff07822eda065c06f03da408c9a3826900ea23bc35988bf0d5e0cf403781ed00421e4c0658457176218040ba84c709ae3b9418e82e907da549cca29643313a098c94f82c10965032e270864f02ee044406680cb0352650219ec8ef00ea01bc0f6902304d2057c47f864f31460cf247fc6b309ce137c22b88fe91df01d419281ed04d201bc477893100ea0c7c16c8ee50e0a057ca1c48ef8dc21b94477493180de07b48118075064a01d43c9815f2cde235e32787968f270abcc7d440b827e051436943c5802e06e4031433dacde05da037c1ed0c9e24c43c9806f0c9e411c0f6406f80ea09a43278931167a17e4c7298e92c8e01bc2058325063e011c09488d7021e0444162833d1da608a40e79345078a099a19ec075126209a43278b3d2c8e639418f8325008e04a459c810f917e0b2c161825b067a043c5224b3db1d21e5cacb82af2d1d24c603a86b300ea24c46ca8b3d14ca2d14c2b8684968b50a41924b3d80ea24c46ca899716761a144984b3b8ee6615c2bc986728260b04b0d4b39819a033c16094c0964f0b1429982c294cb0c4c3b9853307c26524162493183da193c0d2c797208e201415781a484d307b4134893094b7044453246e78c9e28d2134c64f04d2177c0f686e704d21acc03a4a258bbe1bcc37c865084d309a4192807493cb2e443088b929183044425a463b8bbe188a205c2b713c909a652d81ed0816296c0f6902300ea09a451285b182be59ba134c63b2d125a2c4608805055e005c2d8832104d1296e03a815f14b61924b378a3494b7193c52d4b0f9d1646a252dca35148312443424a35a51639c48d44a259dca3a7c804827b214e0a7c8bc4a0d825a0ba24e5c1b9004d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c2c8484a55888a295272fd4cd18f11b2e36583769cb704cc0144e4d879a0b82715c05d089a500a67ed0a52be642ba1d8c3b119f9134e2748d8f09a519de0ea86769c270dcc3144e019c0a15747184b2d96622cb459a49b393660b8a6ffc2e10d260e5a6cbc71d0729364628d8d509b1f5ec42794d8bae1e380249fc93f005135f639d948a967308a44b443a596720e94bdd4d7b8eca19ca596c51b16591bae3b386ea9aeb2f9405c8ab89acf1dc46b3429983c6503c14c4d718dba40e26b7c033007a405a4b5d77912d60d126a1cf0b1ead1b2e36589a89a7f082410081dc9a43183c33896e71ba50e3619a8337071a24ac08f48f38eca184447986e8981f33cc1df8be48ea3303c3a882f716a2459c13a91949a372c0c28c8afe8bfb5a8c13085fd00be128267ec3bf195d26166b887610ed638f2076c0ed1309322628d8cc2990f04b4346495792ae063a4d4c9a906ed32166b78d750d7e38aa265c41f099531a632e865b18d1303e81f875116a527be7b089ee80fb01f41704b73980e2dcc17b8c0e990746548b38275204d17762ee8d9083af075c0e8811e981f413cc4091f8981b590c9cc8354980f46b492a82fb2581300e3499580871b047c1c682e68ea30bcc186905904f64a0224fc2e10ea20b8c096849f281528dead08cf087431b2c51b42c994e60b221cdc3a11afa0ecc1cd8d8a97ef645c9bc837696df1d145b743a18742348228bd3472c8e14543a28516976709b413d8b8ba65650fc9124b898c2219c25c1c9b11ac12dd60d6854a96b358dc5ac4b73a38e41f4136921c96df1d343a98bf696cb51641304b63991a0b940b5818e95c35bf46a6818e91cf2b844734b5984c633e4758821496a740e48f5827522ed2d4681c82f7204d2d1e05c80fc968b2d14171940b0ea12d161cb81af0412502c0a84b3da816390259dd2c904de48424d0c51513421d347494b3998ba0e9c6074b2789de079c4c44ae19ed2479c179927c9563320c1724a7986c2288a539c1ed268e4a7a537d73d14122622532cd8f1cb529860ea8a4c948b4fcc83d4a29815227f22a8c643071628a4346435592da15421a9c35306a929066068d7a86bf5fdc79f435398060d7c1a98c069397410c00b8019139528d657080b7187928965128daf0782307a512c3b7076a31724d5c221135524fe49f80688f6302943d84a1b8c5e535233ec1290cf9254650d895115ed286e1da8a78940329bc500901308764032500c43d088243da4f7c499023d256e1f683bd199925662f68a6092a30edc584468587161a12080c10117b202dc5584931878232fa078c17901e1055604e815481e303c4bda48ff9b2e346a45fc5611e0d0fb61f68c808fff33b4a868cae8b7316e465783af19011d565f083c119d91c1e83f92be8cef052c0e78027005116e61de83b718dd16ae10c8a9a841b08347fa867689671c3c78443ed87822f3a1e2c56514010e7e5ba8b7f0a322dea1cccbb7178a146c5e540cb81962e141d58b6486b32e5ca6f8b28868b598cbbc431f998e32945ec8cc50ab2234a10bc62f019108363ff8676834b0d647ec95e6828f0d147268b85073e2dca087c0190789039ea158259281901be32780e700de051c38281a5021e1384c3a410f80de22fc07381470e0a069410195d3203a0b0c0878a351fb21accaf3420389c23d9a0d2c1a500de039c0c99875028e16aa0d2c75501ce01bc3b881470e0e1b14361901d117e4fbc0d282cb1cfa29c20d2d3ef283628d20a3c0e700de06940c9987509c622fc073806f034a12341f685b907324fdc11889d9032a05b4c3382032b8a12cc0c9802b30ea3dd45938a650596085c2539047146a4d5c2728997028e0ba4abf831f18e63ccc64241a5917e01bc0738771034a17842dc8fb912b657042708f67292e0b2a0d2c8ff2c8e22fc03780e70ee20b2c1f68111094e525c51a81a5041a57044cb86c50d8e1624a0d97012d2641c4480c2a1202908362a986070d2e08343858900923341c4a99901492032c845928b190cb63e0a47fd3ef00dd22fe03787d1a7de304a3c7caaf016e2f5a342c6430e41123e65f94cd196d039e327806f27de039c1cc823127ee27640c987d10eaa28d219ed3ef0d09039e03793ef0eaa039c3738fd706b5039e32780e700de1d5425393ef058612a43c788bf067a604c4f7848f2e5602fc0878c5f11df29a4971433db0e20cf23c7c6e70eab0444073448f81ce01bc254862882a304b4172410fa0460abc08740e7b05a01be327806f29d623bc33188ef0eaa039c03793f70326054424787052ec21f54a0083951b0a0e64bbe82c33082085ca06880501ee139cbce878e91df0b2c3aac06f1eea123a34ac44120e9123e247866bacde1e5a331c1110f2d123e0378021042e064c24782cb282a05bc34a448f80de4ef49c38021042e039c0c989f5146a05641a3848f12b20d44644448f99d62f946778cf319960eecaa042178732064c10b80a1045a37fa176c1712ab261b41334151891e05442ee866b00de064c1cc93f7051a2464b4593a131c60bb2247c1110cd601bc146cf75059505460a8866b00de0a3424797611232619c2528930891f0e6416582c5045e19a40ca9911057d0a36255828d00de19acbb0891930ce054430e8021091e0b0c3318312891f01bc7ba866a85db02bc4a5428d82a219ac03783990042) (ReplayFast.packedGroup 6 0x4caa2e3cddf1c4a147471b44438c26378208ccdd1112a184430982471f0630ca056c60f08861bb2044c4e109ce08b404493f9031e05ac0b6887109c2139c116808927f2100c26d81192746570c2a6854b0e36632c2e3836d0042267405180ad1c91171ec6585e70d6e0dcc25293b326ae392208cc4e10952046402a85c706da193c51292de8b8f138425480550232139c04494c9045a4fe44ec818f02d62734c8085c706e651a43d48d371df640cc37545c789c212a402a811909ce0224a64822d27f227640c7816b139a640420183770dfa1bec37a86370b8e1bae63d91e522ba0be493d4593843660ca08cc4e701124fe4270968309ce02249fc840309c2136c11681190a96632c0108b8b1339046608c85930b16139c04484030696138434b80550dd6270c1b986fd0df6171c3cd83b118e6331465296a719991e6e6718c7d19565a9c67843b1af9a4f74443881507622f3c5f395dd17a90ec61d88c6f2e4632021d8d4410761171ea64822d27f227640c7816b139a05b4c80802120662674c53850304c24fc41448390876332bc1d885c68dd7162c02a8089045a4fe4ae7990106961a5c375836d1432367c6fe8e0b1f4a1e6a50cc58b00aa28642c58055147636c471e83b91e7128ee10e83f527ba21f441e864f22ba4b7c0df84888dd7162c04486970f522744a348efb206639d46078cf319de171c66545eb848e0eeca4a41198b26162c2738089299208b49fc89d9031e05ac4e68403085a138426d85e70bd60bac35997ef18ba03dc84591db176604622f5c089299208b49fc89d9031e05ac4e685eb06e61adc4e885cb274641dc4ce8f991c6917ae04494c9045a4fe44ec818f02d627340b6842d0dd617ac438d4b300423bb22f5d3f900aa4e8cae1854d0d6e29dc38d86fd004241ac2e692d70bd63cac51d91b28dd70224a64822d27f227640c7816b139a10b407b908b06ee1bf483b91db265609ec08c45938b16139c1168089031e05b49fc95cf080610b41a584e109b6179c34b86d50b26146c375836d2fde00844ce88711b56336c6c58e2d18a21584761943f242521c60108871181a3b1c5c5c0a3132702b43cb48718a36162c02a88710a361d9c36a858b17164f744c9822318392e2e3088f8090e35f346538cdf19ae3c34acd46eb8bce139c26d84e1085a022420185930a361b542c593f9045a573cc8086970d6e1ea42e593a3133a3e6402a94691df640cc66d8cdf18ee39d466183bf0b8d164e36a858b299208b49fc89d9031e05ac4e6990101ee164c1b686b70f5251a42e593a31df626744e78f9900aa41dc08c45938ece1b542c594c9045a4fe44ec95cf06961a5c5c58c850dd622ec4418f9d2fde21c42c985610ac631822c9d4510b2608746104b8b8b16532411693f913b2063c0b589cd02da3e7417597ef004226745c58055181a3b1c05189f497171b5407b908b23b60464136861117153e7636a94c9045a4fe44ec83769433234c60e4119a2a6422c8ed8119143201ea7ccc0c329653e0e1dd91b49327264cc8997ca9f0321fc44088b5113e56ac3744f718abe15946704f6f98de53a463d4f698d1e1e5a3c6c78d28ed3d6ec8f8a3103a2009a7a4d2a7066e62d20d8c1b11e922dfa650c39d076e32826c4c3a9078236227abd60b06453d568f69197143a44827a9d08f245209d49984f4b94720152364d5590d9136867ef8a08980f36846034f4984422a3a4f5c9eb08f13cf61db94f89c9b38fc5f74137804200a409b80c6941339345044a61819a011c5304d5b86de0b2a611c36d059530766118c1f0a36307207ac09d01e9350e1dd83bd17cd314e81988e9207e1d444d781c318012e0e62989d0847f08fc5c14c5daaca350c7054c55810626724d8c75d0e5108fe11f89b10aaa356a22ecea31e7a2f9a02ac45d00aa30f462e855b18a91ef6ba187bc9a87559463185631c75314e563851b158527062b18d430a3627046294f3f8ac2159c5fd4605827e18144b64f3d8ac633b2799cf53129538062b997c484175624581413792ba04da048c20b01212d363af8b4c88bb11747004f1181523ef212ec66704b93a660d68f108d9b1b3474c44cb8cca132a4c2c58b13091e9e3b887a6857b18fc15e4a498aa62232122c245149105ce34581729e5f25b47a54ebb92da3d22048c1fd01211cae1d9872a96d70d2c5b547c18cae19643e04eada1de490c14e91ba91c7238c75d8eac9e1740948154ed992ba078a5f7cfed17dd360e0078f2e87470ebc1d183bd1b050b8e0ae814b005104c6172813105c5300e09496fd18060b8275bd9011a3d1436286811e9c8b4a7c16245518aa204fa68fd3f908ae573c68f4bed97da3adc689492f81762a9215ec2bd2ea51b4e2dd86d291c724bc7564309a1a24a4c72281e2860715545df430191c63b64180830922290c0618183012245238e4718f6f23560c3c8894f09810e3b9604180289dbb12c476dc44b09413b6618282ff060e452a74fc7452f81285609682e093db28544f6975f22393806bcc8e008ea31d4481f4e998836143a749c73b02852cee59d91ae98a338b41dc8c50815f06a40574e8fa5aa4cbc18691da9d173a2cb714a15a28628548d94e8d91a61ef2745c5550ac62fe268dcd1b15f139f602d87a494ab295425a4e7597c22f9428d8bdc8bfb4d1c94f85fc9ce3317c2b38a369ccb)) (q (ReplayFast.packedGroup 6 0x524010894f02b208b41a389170282138c0bb84a909ba06240c0808902221144252844507621b2c37585e526fa2324bbf868c8dd71e6c5f6838911c51b2e0c08021129e245c116814107620624365802105860154ae181b52a3e5572365c11103123a3c38d8e3f0d950ec6116836705820f7c1d846cba1d24b1c970906d1d8600b4b13434780f6138c0bb840102b213740448021095206240c0822d08a2111436595e5068e179446486eb0d1b04443464347b29a04441a3968b11c50d1e088932d0f220d9c1b98269068d1e6e7618f6e8f232fbc96f46cb8042060447395e50d961baeb2198cb1e951b2e4738111045a1b2a326ce031eee37ba2f2ce8b13ad05de03d815909ba138c0a48157045a19347b398750b3a1d143a398690222042416185e502ee26a22f2c5e5298a0c4a2f2c9170bca1bb40a0464d80f6138c0ab9869022204240ac84dd031205241169647028218d432686eb0bca1bb43cb471ba3c64ce418692dc8ddb02a43da464d8f2e193405486868c9b591c3cb80a911ee06e41c786f10dda26bc326826919011bb637693368de3084c31446ed8c0e3eac1b9836b17de09a47b746eb811201ec0ab84e309ba0444116964730d2060447386cb80aa2324346c7970d0f570ca0682970e361522326c36b26f21baa31ad86913e91796ae18fad0b6a10122e3d7492131140e8e7931305f649aa221c4350882099482882fb21090ed617d927687630d8c7588b4485bf0b7c2e6438798de32041dc838686e3361496c8e7506e231741d88cc70ace33b21b8c7bd195233a41afd82f19a10b5e2b782d680f7044403d431f9bfe2d8a03dc22d0226063ca64802127f2276403d831f0802100c22882690c9a5a2c6af431f863e01ec1168113031e53249fc89d9320202241af85e11c263ee4a70848d141657e40a8831313124004202800f052e0e045f788eb1dc24f6492f435f84d21794b459643314e3ad218fc07b045a044ca6493f913b20d7c228831e86bf044ca64822d27f2276403d9855063f193c134c7970f26411203dc22d022653249fc89d93202022403d860708a2384c246985502a226246378c7d179e0d34b0f407b82265324116818f00424fe44ec9901011201ec13484010806129422284a9133a0c7c16083df0b8e262431a431f86ee193c3cb82c315d200843c9935705121fdc75d8a77142a01542bb850284d301ec08994c9045a4fe44ec95cf069602241348373063e22544f689d118da2f3c7d58c712dde31ea18fc22d031e0f7c16094c927f22764be184a70b8e26245e783ed070d09a6116864f29924fe44ec83771f6a063c0b6816b2b9e64041a589f504d229bc4c4877116c629a41af85bd08520462134cc6f18ee2f3c63883b50a32046463d87711dad01ee1168113031e5324010816d02d64fe44ec95cf32020d2c044837106da0c8c03d84031826267432782c313ea1e5c73a82b305121a34b05874309da568c2a9831f017e3a34752407b845a044c0c7836d05860dc41759001299205b4ae7834b00f6629c40285bb2bf21e5a03dc2a9011209a403d88ee84d31794134407b8f2e29a403d43b19382322203dc28301ee381c03d88850762129c44a8e690d9642c21d8c42522ea099465e8687076109961328441086a40ba03dce070f961e4403d8e0918be28dca5f880d0fc23e2a03dc0f7197a01ec22146cb817e317a343d72500f518d66328c7318fa2f3c63d86058cba25e22e3cb6328163532247d04d0495110e84786dd21350ec66b89030870f31d46398c811cbe31f21b1c11f025a3c42098c1512ea604c216bccb319762f5c2478cb0815b382462f8a37043622dc405880129f60e1c7e5408989ce02240898192811313842738089015a18d404485e72c1102b608980ad09c261d41b586ad0d661bd437d86fd06e602241a584db09ce179c34b822d32024fe40c78b6302da4dac2028637001e004c255895505ae01547ff85030bfa3d3c2e4903306c50b5eae1854b02760b5a1b1c3b10f35046676f8441086e4b22056c08909c2139c2f3822d015a0bac18b836d30aa04642ce84a726d6582420287432b9e4fe40068425072a0d8c22185031822302c84984372619140e76191b524b645149b992dc8887193c60492e31c0e110c81f88051c91110e7388cbf0ace2f5a1b1c0f718123ca208cc113015a0db43bb808930aa0d8c18b84e109b6139c2f3822d3202573c9fc818f2ba605b408c889508861bac81998a70a0609849f882af0721110e3bb80212b86152c2a698cb30a61d343a782d78c0a09841578e48823302240569855062e138426d84e70232171c8ed932b04f6422a08cc4e7045a0224056818f27f2573cc2a82eb09c2136c07b80550a96632cc298d04815b179c35b86f10112138426d84e7045a02b410186ec815b179c3d486210d6e172cb1d8f1d06961a5c1fa822d02320ddc36583cf02de3bec0c7820900d6254c05641198bce1ea431086b70d0e172c78e834b0d2e0fd44e1806b00fe021451e80ad815a0b5c375915b0232110a375c7fd1c6a375428e8e291d0e3872056c6eb0ffa38d405689d722aa6054acc40ad815a315a4e1c5e70d6e1a1cb1d8f1d27f2574c16095f9072a21c614987968c6b574c31a46ed86ee05bcb04818e8b8f454c99191db265641dc08d95fe888722542e3861108851bae31490771f56) (q (ReplayFast.packedGroup 6 0xc8c1608775094e2cf40848235022212a40a38f6709aa5d9c3cb83631f0e15420a3c2eb101902b6088801b06fa12a4253834b064640f416c80ad104640fc2c940ad828e40fc97180ad05061e5a0a3c01b028d270eb9a827b2e2127069898437213126be26380549353373cb818d6c9343212c260499d80961c624adc6430529255e2b3855b1859254e949940f0d1d24ae8109070921b62d42bb47198bc21012376ca15156206ac38c86ed072d23e6c6f840491df46b4907904b20cd23ae032817c91c742548f2904b245923261998ab0916f5f94220969490a73d0c3478f430959181619a8605023d203607b880d10a5225653f88f715660a52429ca5f1a0920366828441086e4c42403c437239d039600d8b8081c703940748e9501c51a162628685027d1ff625284572c8610aa3fbcf3503ad1a4e1b682c288cb2854b7e86930b8611920e6c1cd1fca09ec13a970716a510a6134957b11f10f461e88c70828b051421447e58152047a3dec05520651ed630e97a104251e6e6ed86111bb11e4624b85478156151c49540a9815224ac32189f08ea3317c5eb8c330c2230c22c9cbd7196632ec65197f70b251c6e3f282a48ddb58b440385c31561065e6d481968dd759dc9ba40678482019c014468d815611da2a3c54708f116fe2df91d8871302a4096838915d9194615b8bfe8c0b02a41c4885305cd054609681508037044c08895250035179621095588b8b0d9ca63874507c116e61f7902a85bf0e2450a407180e20b7a281d19722424f648f643ef96a20bcc186905887a30eec5eb434787a23cfc1a343d19a822ebc69d422d9b22274200dc111003505460a8940b1411006e089801b00dd05b66338bd71976181465c41419f26646c824407b849e0fba00dc11300360dcc1b383cb02da05240ab815900f608b41e88f670952129c3148021129e193c0a085410a0614e613486d28a075e74b6c830e87a3006c160837306ce0f2c0b6814902ae06040ac822d0042253c0a083d11c26504cc74844b319a5e8c29c43d18c9e05b403d815902ae052400d83d103020f2c1b3837305820084116894f02825dac646850309b21804272868d0b721d446a145b984d20fb2281c0210292055c03d8503111a59d40558029134210746674503804201ec2818457083a14e64a580a90f2d140e0ab802102b201ec2558e070b72140c07881b50a7116e627484c70a73015499b43d180360f2c0b68159045a0b041b3818107a214e42dc8f688a83150477845b9936a15da29cc07b111a59d43cb43d1803605b40ac837306ce0f44134895a87a30b0403d979d061e2d9481f8cc3198e332c28d89f4861f09a4658401b861e129c0b681590302193c25483d10c5261d426c8bf7315e006c3cb43d182da01ec327815907a2102e402879687a3193c205430f8c9e01ec0b68159061e060411683d105862fdcb2384d9098e015429c888d0b924b7a29cc72f0c7a11e21e8c07b02da05640a4830f03020b0c5fb83d109be13642638797100a1bb462985b90d190c3e29c830f02da0604b23844b003616de2c1879680370b0c154801b0b8a0f4229cc64f11ae0c3c252807b02da115ca2b842d0302056416183d10b6e14e481f45b78b7216da1bbd6d926420c34b88430f861e05b40c0802105860f441bb85c5900a02a477b437780f605b40ac8181061e08b401082c307a2591c0a484ab2fe24a7c0f6872f1296096c1bb85e508f260d42e245e58a8215142a38a8109d1171623c88c7037114ee2f186fb0dea1942187c16d03020424161964707a20c3c15980a90a763ee44fe86f08a7705b40ac818105860f44084830f00f6193ca5c868d0a7329dc1c498b500aa16e42bb903288173934346430fa9720afc0f6978883f74b8c8af830f267905b6116818f02de05b40b595cf00f60134010899d03f60db4161840b085a304c94e85c5138a302432785b6881701ec11681fb0c9e0db4161804d00422674c2a879703960a24604868c83f708b40c7816b27f2573c03d85e506e60b041ef81fb0a721bac252840b31d20a4c1ca94690a75102e0c7816f02da05acc8095cf196a115c2058d1e8dd708b403d818f02de1794c8093f9058233e41b986290c9e1a3482286d39a860fb229cc18f02de24345b141fb845a063c2f283df06e601ec0268021133a05bc0b6816b27f26404ae7831f12ae1b4c0fd84a50dd663a423994690a711bae65a933f08ae102e6d1840b0f5214ea0fdc34b0c5207ea369c22d031e05bcc8095cf00f65f0c25392ef202211cc6d186d283f712ac0fd846f2cb634dcb6d45e5845a01ec0268021133a063c0b7816b3202573c1bb82c30bca201414482b30c9e29dc34686cb8dfa3eca346d79d0b6d17960c7816f06ee0084c80804d12ae179437e93690dee1bfc29c81ed202117960b7837729922ba415f98a70b8f590c3cb45b7a3724afc838862d242d07ee0fd8269112907ee79881fa8a071ea413141fb9f5627441348c7b179e07ec63b43b5900a41120bbd73b18920a842db407b822601ea044c177011101ee03d806e810b5f94b4a8439140501fe94f968103d901ee1da810b076a021403f807b02a608b44b44443ac8e047a1dac1112a4a01ea1d8c5d50ba247b21a3cc010ac635820bbc4430b8e10dc28140899cca02241da91dc8113099417d9053087249a203dc07b02ae) (ReplayFast.packedGroup 6 0x1b848f545bb9b3602fc60f41458796006c0a287488b73006c1ba4583822601ba19fc33f190d15e67b384b482b7056c026438d871a2ac2208c20704520f2c20881dd02161e2a208c059041e081c11483cb0db2025c2084429889a52e2210c5791c650cee00d82ca863b116ca5042d78cb6439a0a5c1bd2abd04ae035806e823b18e4c5e40c19ece051411983cb003604243a48081828a00840a5894f012e058411983cb0036020400b81a91db21b6427183690c9e27d4b1a893713265c42040c2c1063a0b0411983cb0102138c4a988d6810300840a2814b0052025c1ef82c102c208cc1e580c109ca254c08e801b0e9a1bd4707837b17620cec04089d6818300840a2814b129e03041ef82c104660f2c27487f70852235a08ec6370f2d030604b83df058200840a28233079604ac26f894f09ba136474c84d312a604742da976f0f2d025e08981450042052c4a783df058206ec0b08233079603dc16b8097002e030c0d481e3023e05ec67c842106de1b1426c850f09c613943808583101a201c24d8da113ea14ec2db824716e616e421e80c1216d16de00d8b408a775cd4b8896d904da119615090c4884305ec00d815f06f50b5e0a280210296253c16082330ca612b416b815f00363dcc1bd42d784660f2c0a280210296253c329894307be4ddc268841d084212aa0b0c01b028a0f2c16b823302121d24160816102224a4ca89868f11ad0b5e0af81611ece006c5778111162e02fc327910921da158c3aa42998222075e32789f482c3075c0af816105ae129c254829912622f5a1d4c3a90ed6551a1d4cce90eca33aa16bc1d705ae0c5400d890d075110ae00d8b2087532bbc1d48b1085af075c18d836f05d6058407b82d709c61364300811305d610ac81591bb22d646b402889c6885758e496085d911dd0b5e00d98052366138cb1c92ba853312a416b41d78036051426c816104660f2c1b1829906f61dcc16081090e92075c0e884e50c9e10acc6393a908962c52215c2330796006c53f846532421e5a14cc36907960d8c00d84d926f20a642ba864f300a27d214cc14504660f2c00d829886c7006c0ed896a81531a3c1c780a90c7e59ca0b0c42d02c2137427384e31ece10ac08883628857006c9158a170ee64ea471398c686c710b40a2863502c105b608889f482c310b40a282330796006c0b0862906de05b414cc1090e9105b6088842d02c218a4ade8113058208cc1e5801b02da285c4f895bd085a3ee414c84d91f8a12acc63892b083e18941b182a127b610f481b4363a1f210f480a416d8b0627d20b0c1132f3a044450082a1029b193cb8b41458796003400780470096010c16083df02c205b425381450c9e10acb8f414582da3d9c253814d02c205140ae83d105ad05b6007804700860b0418e814d02c205141ef804b001a0f2c00d922b142e0da436282610b6e31c40ae816d07a20d8c38084e50a763b3c96f436381ee3ee424686fd052a32343cb83631d5a301c2ee8e81116516de00d8145001e011c02182c102c2053402583cb161a057457783bb2f3a3ee414a85b688572bd4213895b0b8d10a610382912f26648412c8315066a2ac20b0c4a5112a003c023804b0086112c160800d021212940b0842b0ffa16ec4a3416187be011c16082330796006c46b800f05225e4c4ad8e61027e1b140b041458086011c160800f001a238cb5181450896275a0a2c2c12d4605144ad8eb50bba1e5a0a2c2c12d460f7c1e5814515ea126c378813f207e1b44214414d8026003c006814c82c305841bd48e39382011c02184a5094e0b04009800f001a006c4bb88e32f360c7618e89f492ef0b041b4826113fa25da4e0c0470582003c44a89c113fb3ee414a89f19f7263343cb49c18086011c160800f1382275e75a957b2089270602382c1001e0034b4285c7276925de214903e912b010c0258457008e0b0400783cb0b0622541b498e9128f0a543cb48e3829a0dea44ac3cb0b06011c160800f003605841bd8797052a190c3da480d88965a4201bc0371d351566979880d25ed0f161e28be119da33642638f70878b0f142b2855919be131c67343c597ba2f9c26383c490634d3407e480d8906441a403c5f708965efa2b8c57129251c7e2b784c712ee16743a697468bd30bf4b4d408f8022006404743b186da024a1b8c43d06e10e2e61a8957184d0dc6217908084c70cec1314363a00e3c2c1508ebe861f30a40708be885bb4d1c67c820709a10b664e08435088242120bbc265100e40d203bc077022205dc7eb836105865b2c0d68d3f0eee0084191903d05ba0cdc16c82bf03da251c41884aa85b30acc342417780ee044400d837d058234fc11388530f2d051e201804c825b006c58b40ad88fe486a03bc07705d6006c07b8323015a08cc1b082c1028e10b4252810907be04b459e8b5905d205dc02a8577266e0ec44714177ad421c7c0db967506c6536444a4147815a0d8403b8111003609a491589f4815b0c8c03b80210696006c1be8777207a0b7416c8335066e051c1618109022a047c0bb85e9128e02b20bbc4a500ea0dc4604903e828f0c8c16c903d0eee12ac07497f1022a047c056c313027e190c7084077815a0d8408481110eea0b0425484a7046a0c8c59e812d16b20ba418781470f2e05dc1c4838b00ed0c3e1879045197e2f5c05f9502828f)))) (q (q (ReplayFast.packedGroup 6 0x27a22ffc775143233cca488c9e8a6f381c3ba80bf1082339429b82ab0fda211c234c4690e3e337229bc283050a5a8464f430f855a05b409882c1061e17fc703879b017e196c4fe8c67197a21046bd85371146226442393c32a2e0aac22c8285192615bca5849fd8bfe006c4f249538226254a2ffc30f055a04443148131058219c444c93c30bfe274e05f849e8bff36dc3278cff2216274c155430f822218a41878e070ae3193c265430f855a044c31481310582193c2ff85710ea22fa45eb830f212e60f413691e88ae30ab42ff811102da193c3ba862902620b04265879b0cb619cc45188470ae234043088c668ae354642b885368f37372c3088cb28a6f1e6c65b44cba5c60cbe88582a123d10ab6088816d0c5204c4160832f099636fc6e482ad13fa30c4327910b1ab214dc97149fd817e27f487542ad8582044c088816d065e04c42658dc901c2197c65d8dbf16b209ec13a82ad303e1fa422d87e11bb224e46188db31bcd2d666df8b591862193c80a8d5920e214de6ec829f0a6d2d6605f900b13fb0f046f344cb80362f1c088862902da006c590861500362e7c3ba849f017e4ddc582449f8c9e442a197c01b16650b76bec8b1082db12ac098c64f094e044c160823300360f2c037832f06d205b40988a170226044400d879704d21b0c4fe4131858204c4327816d022601bc197836907be0084088823307960b743cb84cb0d8a01bc3cb9675093e14ea197c6290226193c253810902220b04119801b065e05b25a9cbb102d9286676981610f5d26fe1b785328f270da413445b78c26425a197d22b176201bc1e58797065e09a430289be89970b04b3a811300de0da43c9836f00420f7c09884a70222006c1e58161142e648c24f96d92e222c041858b0c893f127c7dc97870e31127e2658a18826304b432781110226160c19781310b6d0cbe1b783610c5209a2098c2c102120444089823300360f2c3cb832f02622c5a197c2c12cea04240888233065e2d4c24f814482631e5c3a797750cc259cc3028131091a09a25a9c3df094e042408882c10466006c1e596a309360e344c48b530dfa3cc478284cb0c9e420a5a9c6291c0e0502376c2c104660f2c69f885311ad127e06080818aea0202082c2eb07be0b0411983cb06d256f437e810502220202082c2eb13120414a31849e820b04143764b5180362db248ec765123918d60228634968b17b421a861a80330064008844d2711029e05380ed08ed2cf608680cc824f04344cd8b3c824b049c0929662967b114cab1961d02be08ea53dc7cb00760c44b704917922e29ea51ec63f14790d8eb2383628477591c11d45c5845e171259cc3c11f1513362de84cc9337591c4cd4091841202424ddc43713752c9e00d9850840b591c10243378ea60cda3d2c1130f492bb602f9902806f0fd401b45ab843a16aa3e4c047018e1d5e0ea96470f9119de1e787568a2f0bac59341738bbe05ca1e6c0470ced09061208516835f0f340d74961844e2582574c0211b2d13362da84cc9437591c50d44b3875612ca1c9c02107252ace0108db4956308d4537c56f029d2986118856f0b39297e1e3875d0d7a1d024d9cd33157a2fc45d28d2a8bff1d943af8de8884f144c28885ff084d25be4e883571a19251e327916291f34e8c4b748df81ee12d2457c10d0042011402e88f9128e12740b882311122257410b471184fa1b9446f463580b64e22310c21300dd01f60f389b329b601f227fc4ff0ace158461744ff9fa6378a181c41f318d08469f784b481bb5dc41088620811703742b083028087010c08980930116591c457804302263db47be943d09ca18d4165951309fe0a5a31ac2cb1da61d1c31a44ff89fe5f14b1d41a38e220b4c0d148e3802e1b0cb48850e8d4b064c47186a494a33cec70881dc874708940108a752b223c249fc439d874629441ce41a7844a00840f081e527f2027c0d380411dc90e76692839d1a3129461d583b71a25238e00d88e28f4b114c3d248f191e233b42ad8cc691e315544784a4786e60cea15ec0a5057a256c1094a3d85666022286c50d027d0de61bc806e8d231a444fa4a3b80360dfa518c26f067d28667e7870093c327848b540978796025c429446586d25564b1a438d898a0e3219fc465242d047e08f8397067e04fa50ac32513e30c044e849d784ce16f450649c7b0ae31f2367c01b26ee1dd416546c394fe1ec2131c6c30d9e0dea10ac74d0e8a085413140699a7e2ce47a18068866f1d1419b8a0893831dcc1b48fe09327083c5308a4d00825322420c55d108125de5b7850e81df007c007828901dd25ae228980e92a70d2c03745e38bc66094bb78a811a6d253e17c9740928f0174224808c889f044c227982a926309ac78d492b8c9e4a0a477c7552729238e02096d69167016cb724895837659ba3fec0a32d0d04de02d824100823c4c0858ffb0306062c3aa81371cb6047a3fbc43d13fd1d565288f6c8763044c1d8423b9462015c006809103aa08ea3a4c749213241f421d90908e931d2421e843f26651d2697f844125f11bd637a83bf077231ba37acbcf07662f5236cc06330cd1b4638783ad32591a3e24a84568c733244a868c9a8b8308240d385c08c6f15fc2be8df08c6b03bc162430980420c22092c125148d17760108ee925250bee90c916b05f647da2e3d9190dca) (q (ReplayFast.packedGroup 6 0xaf414b96470c0a63a4a2e42bd87ba061c1bf4081ac8e1bfc18a82c3057a0204162429790ce3232075d647052e0a4c708800f003e03ac0ce44478432086c5bb801b15a510269bb84b087db591c1128a4a802b05bc00a43e5ac8e011422996110dc616142d985e708f23d8483943cf808a03821e5c95d1de50e96112896886b3193c8a4432d8dfa51a2187c5e10bee111c3124075ac8e01d2146c11314220a34ac342dd858601a416242cfa21a4b9c15091ec85832e6c5cf8afb152609c45d142bb816e2f8a156c5c7324e468a10bd6470092085a155d5592d46395214fc22504520dd214ad63d087639b2134d095266e11049964233970e01cc54941d787ca014c219877880ef006c03b83cb079e0df20b6ca37197d058608d86ea82a308a40ee4145930a1652096d681316a5032070c05d08924e2203ac10b11dd01a6327807b09520444089801b00d21144222806f00ea27d42328269162d01d6096811102120514089807b00d201bc1ef808108a2058425284a9058208cc00d83cb0f2e27d43c9826900ea18143488937165a5eac4de8141206e03843b58275307904b60888109028a044c03d806f07be02040b084a5058208cc00d812c812f338cb508c9c80d3006c11982c1022201ec25281610b0604240a283df010201a404b812d96422c2c58c876b18d225e43398aef1132518c9e182dc812f04b4034c145003601a45a0807b094a0b04034858302a20da404b8111021205141ef8081022608cc1e582470f2e40dc3768605028209d47d489e1042a0aec19c87e482a3160c034830f012f0f7c0b0814500f6129408482c10466006c1e5829506f6054437e80971a7a34d467b8d090ed663e2034c111021205142c183df010201ec25284a902260b0400d83cb02da112c0268295282601a40eb4295828a01ec225811102120f7c04084a509520b04119801b07960da4aac98e90d2260241c694691311075e010837b0c3e18740eb87b50f2d075e4b68879326905b603d81130582115cb51904482c3044c037807b0952006c58f807b09520b0400d8b3100f61294254801b174e0444084814507be020403d84a50952044c1608233079605b4127816103ae0da41568151131234320ebc65f03ae0aac9e188991eee3e8471d41d7849a0a0c75a86490f2d05b632f8f5f303e1fa49e187e1113201ec25481611eee3e840b68e0508b638c20b6c111021205141ef8081046605b40d681dc82db051403d84a5095205b4327807b09520b040a28369136a2d441e5823307be129408481511ae635841d282cf24bd05b64e8864d0bd6316a0b0c01b1781051603d84a9003605b45e08113028a05843b2816d00f6129425482c100362c7c5d38b311d52611a0b6c16100f6129408882c1003605b419081d7162e2c845858b19164a31a446a8975114652640de8e011639075e00d81d71712228c44c8883108e0a54594813116a90a56308801b052a2cdc59598192ad22cbc74c8af0852b4f0c0988b572a320aac5ad828585065a820ebc01b16662e7c5d48b5f06ae093c2048f5f08b61fac5dd87fb316a0b34196416d858205b400d8b2116162c94a488b1082db193c0b086d50222044c160806f06c20c3cc74887082c301ec25284a90582006c4df8b3517562f0c5e38b2301c21daca838b6106422dc4a488bca828b0d840374131a7861fe446c407b80f626fc0b6407b8b060a7c03d816103ae0b041e5823302da1dcc098810906d2054408881131f72504c0409001020a193c149829513ea0e0400b9691050a10dc0a2921e850b40dc4808d62828b09b428141058222235a040c233028a020414240978466041203dc16103ae0b041e5823302da1dcc098810906d20544088829f2826025c03d8105931204140a2407b99ea01ec683409782da0a7c37b8fb903ae0b041e582330ee604c4084836902a2044400d8293052a26d447186c3096e025c0a289891a5e34cc69589c917e10a7e0b0829f02d905860b081d705820f2c119816d0ee604c4084836902a2006c4c48b0c83af0b041e5823302da1dcc098810906d20544088811300361bf42f1835902c22c540eb879710a611a41f6893288d305046a1844120e10d661e585e302da1bf41b4830f8222044c13442ad8dfa0a7e08881130c9e1e4a142c0c10a0105b609881110226006c314816d055a0c3c29b8469050a19c45d5864f0bfd0a1615681310c5205b41878537050a11a432e82c10036247444e88a311321fec42393c311b20a7c5cb835916aa4ba4203955917310a7e14282ad026218a40b6830f0a6e11a432e891d11324f0c44e87fb11b2044c088889b115a228c42388b50eca1dd400d864f093e16dc14f85ff16ae2eb44448b43077a4b8a2ffc8992786228c42394df0556101c1418084853f02fc57e8b092a2e537c1558f5f090210dc14f993931fd11a608882c100362ca446589d315e10a161608131055a31a429b830f02da1dd408884692fae228c44c8847278617fc3cd884105561fb41428bd914323252420c77517b6286466a9491192d1fb6155951905060a143f68bd3127232623f6c77502222864b508bde8f371dd41609377179917fe00d8b170a6e044431489d288d31dd408882c119a631ac66585ff17ca19c405f88a31082211c2348ce48a6f0c3c156816d022204c416086130c1e334c63585ff0a6e) (ReplayFast.packedGroup 6 0x1d5c41585a30cf23abc43287110a423acc36a83170d6d070e07085e709c2101426d8013083e169476681c306b11d5e2c0857d024259b4b24884f1d7a20d409d8ec1090261fa2d2c1c11fba621c7e6441f81c213842f385810afa15fc2bd8c29185e30ac61685a5083e04ec51c461b81c2218c27389108be3139c7c245cfac2e15a473d43e789ca0382135c681024259720b0c11d01c1013e21d804e824f10c447183e681c305843278ea10c9e3fac30d81270c9e038476a87810be221a43e6864f31223c02070c7810c36173c393864f1cfe09ac02480e08e4f193c7d7461b84d651e41ffc64f1fed049e13594790c9e049c7fb40c9819206040c385e2824f09ac09383ff122e193c3c0988b109a21847f585f18afe15ec2f845698b0215fcc3b43ff8c9e3f5426e826b84d624b432788ef006621d43ab8569312a3f0c23e83fe8ad3186c3278ff287ff1e042eb83ff103e21dc327857d0af615a43938f7e91df193c7cd47578c3613ca135c64f04d63e6a304c05900ae1d5a135c61b0c9e3fcc43a864f04d600f473f80410c123fdc7f5894311dd18263c0803d127909ae43a888f0c9e1e0476a8e7f1e0200fc3048ff708aa22cc07d89431e423d947d7826b060e63644f1847d1f8524b60888874923b028c050891c8c37193c7cd861b111d1e56019803d1c95186e3ca87810c36245e3278e7e921716042bf857b085e148c42f886526b6207c48b479590ea1e54447843b085e01043278ff711df113c7d7488f8c9e3faa3cac64f1fd621d40868795111e224e3278ed4911f1e042bf857b188a209243ac16110c7193c750461b8afe15ecadb843d188917c636e84410a411696ac587450e3d119e2c0857f0be1026604c85810afa119a0b0c64f02c23faa233c48130f2242a0b0c64f11de3e6c3c081611f5e169473f85cf1fee178423345cf8afe15ec21a892c8b4b193c0b08faf00a716042bf857b086e014cb18840e82c3193c4778f9b02763f0c0b083cf1cfd119e32788ef2c223e6a0b0c0990c9e23bc7cd888f0f0216042be816108ce20dc428887731163f5426e89691da9058632785a508823fdc2f0802d0f0215f424092a31fe63c0476a84d5062205847ea45a58132193c3c085810afa15fc2bd88630b9e17847fb8f010dba09ec290885f10ca4d74449846b0b4a186a431c64f0afe15ec4b08fd509ba3b54291886310ea25a648584d51fe52586327988725463b52477c88f0c9e1e042eb80391fd618244778ff71f86250c7d798d9126e39fc7ea843d3119250e3c0857f0af610bc62285a0926f16042be98d90bee125473f8423087a131c6e3488f926e10b432787811fd63e6c222845108a63ebc7fb8e7f2c2e174436e935b111e2d1413d8f00926f193c3c08039126e250c01c842d0c9e1e042d0881926b63fdc7d784550eaa39fa319c5810afa15fc3198dea9287193c2258ff70f0200e449ec64f126f18247f549338c9e3f52496c6dd144e585a48ecf2701363e2246cc8d91dc5245e723840e8c1315fc2bd860892233dac1508ee2921715f42bd848130f924062be857b1cd639dc24098a091df11fc509987e91c748d4b0b4609887618242d048d99e4e0a6c7b548af8862585a3c0c64f1ff91d562c0857f00a610cc207471586460c941b287f88d43021c041894d14851a6697196dd24990b9e25682e68d2b011c0ed80948b0b003400b8c548a5f054c0d343a3844a006cc5f8083010e1d541d2437194ea06a41d1434d8082074c2c242ef85de0d3421d8370869b0d3421b843520f10d3634a92ea82cf0d34485406d8d7a0f1c30882210af61d9432d89111eee241c73c9361005a2274451806d0ff622d442381670dd23c5ca5086a10d320264297863104a21e04aeb87149123009cb484889867e428a43cd15f0882455a247c885091d21c6b30803124c1214e429892c84e709cc1358279245d214e429826b04f2430a139d1e904e645d2429d0b504e6428a420d647149d0496b2381248ff3591c506411fac8e047a3f6d64713ad1faeb2388ae8a1b591c28640a9ac8e02a23d8d6470f611fa6b2389928fcb591c4bb4137ac8e04da36cd6470db11776b2385dc8c0b591c302438dac8e0e3216fd64705bd0e26b2383888f6b591c7e74651ac8e19423c6d6470f191e6eb238f5a8d97591c36546f1ac8e1bc23c9d6471e651546b238550879b591c1e6478bac8e321a3bcd64713dd1d66b2389ca83b3591c0ec4755ac8e2932173d64705cd043eb23810e8e6b591c7ff46edac8e3a5a375d64712c118f6b23863c8d87591c56e4691ac8e3efa342d64720d111eeb23847a8cfb591c531465fac8e3902326d64718291926b238af48b0f591c2c3462fac8e313a310d6471501185eb238a5c80c7591c0314027ac8e009a2ffd6470f1517aeb2387588bc7591c31745c7ac8e185a2d7d6470b5d1626b2385888b0b591c2c245b7ac8e24f229bd647112114a6b23852889fb591c27e44c5ac8e1312109d6470425140eb238942833b591c0ce402bac8e00aa09fd647027d14060899476893f55b4263965288d30174b724465816e30c222dcf750675112621d992886d70dac363877130ea08c439a993c866f600c65f8cb10ac232e215ed6470c410a5eb2387552add020614b82bd052e18fc159962d01010af637f9647062a04a419b89170cfa3d243424297862a))) (q (ReplayFast.packedGroup 6 0x264058873f0afa07c40fc87370afe09ec49984c1097e00242d3964f27be1862029c053022e0384093811d1fa2137c768411d823a22bc9ad881903be10bc08b82032bee3bba101c11d03be10bc457935b1032049c07084df2bee3a9a0efc127022e03847e4817389be3b22093c11d00a605cc0938fe282e7047402981271dfa04742ed890a823b04747c88173023a3e440298f97086a585c0ef809880a70384101864b0406014a122c1110131014e7f5811d1f3610bc04c857f0af6014c73f88b31e4258c4233405380a63faa101c4550c9e3fac0298e7e83bf20a441a891d272905ce0298e62823b047407085e726d6026208ec45301c2045c26d8fc900a639ba08bc09901c212dc08b811d0bce139c9b58ec92c2210b42b48e72823b045c08e8f90822f04742bf857b022e2134413886108ce077c78781730a45077e08b884d104e026407085e728f24dacb08842d0b9d05ce04c842d086e22cc7314117823a16042be857f30f609ac26084bf0012045c2d38679082a20bc41588290f0e219441a81df086a080c04c8047086e038427386b71e6e24740b98e628407026475c94791da1077e04c80e10afe15ec29081df1d723abc2f394791da258443728e4b1d66273418b9679064e55ac75541df81c2139c79b81618faa080c2b6411d8b0215f42bf811d085e058426084bf00060f9a0b0c5810afe21344288827103e1034207859f1c8d04760b0881926b604720b0c57d0afe0584c3d826b098212fc00185a307fa10b4219809901c23b247398f41021a011c10281738632266c11d824482c32134413811d8eaa119c45780991ce63c647f18455116502660b98161013204740ef83431d9261ec093884d1fc6209c3aa84671ce63c647f584550bf10d0e0ef8099023a218c0b980390b0215f42bf842f0686130425f83e78012168cb26840e868705cc04c811d085e218c01c85810afe21344288827103e5a7420641df81320474070834309ae05840b98ec51f92014c093842f1cde3f4422a83e6813303841a184d70c9e3f543278feb0c9e058476a81df013212541a187850b32166c2a080270c9210b4c43411d8132038408e8fae87cf077c1a1859910c64ddc20f4343813205840b983eb1d920d0c21d842f087a3b4475e98d91c950d0e1f3886302e605841f58ecd09060d0c2be8dba87cf05841f5809907ce3b449d08ed487cf218c0b9816107d63b342418ec9068602640ef85810afe10ec1f38ebd093e12546e243eb87d60d0e04c81df01c216042bf84a3023a0d0c31986f91bd50fae1fd83eb01c2047404c43eb90c605cc01c857d0af60d0c7f98feb1fee0fac40e804e87f702640b9857d0af64e841a18ff31fd60fac2b5887310ee212c40f987b102e3f5421789371f5d0f9e0b985d310c600e421888e307f50266431847f07ce186cc3f935d103205840b9894501323a9a30dc47f07ce05840b988630afa15ec7dd8ec1038215ac43b881f128a3baa23fc1df0ade218c0b9888f0c3611fc3278fc28c37077c0b988630e7e16042be81f103f21cdc6f685750946129c20f8dfb15be10ec21e948283bf077c43185810af6186c6f78711094a28d2388c57b0c3612d400d8b9c8c37186c05f88628c37077c2bd861b1552006c581461b90c615ec0ef80bb18790fae0b088631daa07047f941df82c2079432781df07d615cc0b988630afa15ec6fc8dd708fe3f0c24a8faf085e3faa1f5c573313615ec2be857f1c3a038426b994d1771077e2c0857d0af638542b985810af615f470a81ad02c2077c25841618c360fac0b080e10afe15ec27284df07ce15242a5874d040e55b46f9461b87d60584070857d0af613941f38df88a9b21441354477a6aa09aa1f5c16101c211dc27284df07ce0faa23bc4770d9e08c400d886301c2137c30d93fd0e8a57a223bc16101c215f427284df07ce2e6c1f5c549093e1d0c23b43e782e6218c23f84831f7505861f38161068603842be857b09be0fac37c8711092a143c288874d040e15346fc471187ce05841a180e109be0fac37c85810af637ba37cc5810afa1bcc24a8ded093f1c7c3a2849e8de7143c74f851087d71cfc2c0857f07d63d9c6f58df50c6e366425195c31b7211dc3a187712a8a37dcc5b8a4111f511de2bf863714c22e621f5c57f0af637ca1a1c17310c6120c7f9420381c216042be857f0af6139426f95c326f2387470684a31b99070e02e956281333be404c8eea82e705cc07088ef0bce070c21688632c12138410183431dfa0a847bd434381c2139c22084351c96399c09d8900840703842f3842d09c258242738ec91ce63f747f1809908723edc09d8fa682e7038447785e7038610b4273857f0af61c44c65935309b61c64270800f00260fac35986fd0df21bcc0c987350d86570c4b88477141605cc18183430406411c66c420381c2080cadd81a514ee3d321f5c3eb03851c4607088ef09ce218c270864f1daa3f0c04c8ff28bf317e4bf3449f8e86127a35bc4370226398a30dc57d0afe313431b80b915d5070e0e188ee883f16042be856f185a371c6dd84a701722b5a0e1c61b01c213840f280e10bce218cb0881c3088a114427084db083e392c7338e6f310a173a20fc41f0ad23e9c2d2d8871f4515a62b48053105662247e4441f805a03842f3857d0afe15ec7648ebd1da23b3476285692bfa) (q (ReplayFast.packedGroup 6 0x7ac098400381a2000c61e82db154e0a0436a896312ce30fc57d817100fe08bc5ec93872776063c7d48c0506960db49af8bf317d601b461b841701e64a7cca685370e5e13742a2845731d211e2001c00318850b6e00d8afa85032bec22d8c4084ff128c61b42538e7652a2124c51b274d000e61f800301a304c457d4003894630dc32d875f049212a4be18c41154e30ecad480d10e1a227c20380032ab23012127c24918821dd40f584a3284e30dc2a9865b09f62fcc34f8fa1077a4f8c39842498c9e09245ec996322e22fca124c3bd32c62fca0f5cc27049e07ac1248c3c849f309c61f860f0daa093c6138c3f0c1e006c553836706da30145f98bd90d7a01cc12988bd0fb6091c14042538c1e3c5c621424f8c522492124c34b27dd07ae61f876700362a9c28f95b31102227c307867082630b5460c407f810601fc22682ec80ff30fc1248c4117b201acc978c0500fe0d5c5f58131049e1f5c13f407f845e01fc61f824918822f6400d8aa700d60d5c0f582db12fe30f2124c22f02e20dcc9d58f031a5107ae1e38c3f17b2006c553896312ce01ac216817109ea128c59387a3186e31047d486b90cb61d944838f7700ca07ac44e88a30fb21fec423827f0502564c7ca94a12532094c124867f0c6220b203fc01b154e020c043802101a6036c29b8c37036a105c03f42db988208bc5ec801b154e020c043806b0042154c7b38c3d044230fc7d48907186e105cb9f82ed180a4d7c5f580f3253e07b429b81b52d010b5600d895e852313841488e9d05a90a4681184e105b60c6448182910e2e4ac218cc6e1244d0b6e34b87050d2e3b2c186866f13a10b56c0892b2852309bc906426b979e2aac63e8c8104e231e2122c22f02de1eea11dc407253d08166798c8f06a23202101c20300f65fc2101c5f32fce28f433141f990625d320f8c56119c103d627485c709a5017e02f82b501e9077e0ef843d0876425a0efd2fd088241ea0b9c0570941032602380c9068900c60188e2e82c300ec51687cb0f5a1f1442583111ef24dd42af937a824b3cbc744412181f20b1208ec4a900f5045e2409086821b0ac414840fba69a4e9a070c49b0845037600d82c481330accbba408d830205fc03740038006297a033c0030c550196001936080a7000c3a0404f80061f0a021c427084900261c6898880070374001844b0bee03842ef86248007000c0298fa70086000c02780651fc6002477a406580063bd4070804300ca01ac00182db00ce135c7ee406780ca000c7ae804f0086000c0708fe3087e019ca90830502e5019e001809908fa3edc3fe8fea80cb013c02180031fc63bd40328009887e0022032c00301c205cc00188c3031a206417582f90f9e3d040f38135064e55ac78c4043800639cc06e80430131013e00180e11f22179c001805301323e9c0468f908007000c3278f008007013c07d80dd0006019c070857f0af6176c08b8e7b0896177c0868e5d1416019472986d51262627c292410d821a045e033843d02c1043602780fb01ba038473d844b140903ee08680fb1dfa013e0018067007a15fc2bd843b188a013a086c0fb00ce058421d83fe81f703743c1809881bb014c39340678006014c04c80e100ce3e142f3936b085a136c2d24043821a010a033c06711dd026e11795ce80cf026404d80e08007014c04c80e10006019c75c8ebd0137179c046c44526d5019e001808d01ba02640ea80e100ce02640ea801b29a90236001808d0132026c01080fb022e073c013894c822f000c04d801b0132535407dc09901c20274051809f13b214dc3ea84df01f6045c270891d1f1a11dc79b4117803615f42bf857b0a9631345758e1d1ece387c6d386371a22388a07dc0e109be02642be857f0af6076c3678b751c39026e04d80dd8132028407084e711b1026e070809b00cf139c07084df01ba3e34175831906363cdc7a8808d0132011c090868104d621543fa82d5065204940338f0e81bb316404c409b811a026401083cc811b014c2f880e08007038400184df1125010e020984e8007014c04c857d0afe15ec0218ec51d7a091404d808d01ba3b4421d811d0a46000c4d0885e81bb014c75e844d0bee295cc8b944b1da9026e0218ec500a63af42bf857b0f2a392c04d843d1da2045c22589f30a41026e02187951d8a10ec08e408d889a0174bdb40658bbe17dcb334043808603ec216843d013202340328e7b021a077a032c0990222014c04c80e103be399c032801701460284afa8e6b1cae4de404d87d5106e153472c406580a6399c01080e10bbe02640238065100e57d44068653322a127406e406580ca01843e441df8132070e102899b2ade1824ab1408d8132011c0298fa31cde044c02e82050042252c04640fb81f605862bf857b188a57da08ec57f0af6045c29140fb8086014c2bf857b1dfa3b9c777844b0bee03ec7278033087a045c29086d528963c0208bc57d0afe217c432884b103e12fc2d183fc81f7014c773844b0132011c08b80fb00ba5bac1028021030a1274326411780a602640868ee7089a070a021c117013203840b0811d0636042c02193d282c3045c04c81278036266a08ec1170132011c11d8eff0131045e21d80e1022e39bc72795f71032212c13581611cb1045e21d85d30afe15ec0198c4507f900262e9803307fa206c3be88191096) (ReplayFast.packedGroup 6 0x5ce0348a22808b114c022802103224d4cb0485b30b6a179ca438261029226e4294815903121c1453689d1038206cc0db89e708f205ca130d4872c12179c9a9826103220114155818b00360f920c8d6110cd21d1c38b80450bce17849c481130126016425a94270b365c84271819125c646643498faa84c30c9417341758106062c13082b5108205d43f642e794da1c144f842c1945628b2108c01b04210aae9c4817380ba05ca145c9b91c31083615782dc834b10bc721947d2bed05e611782451c3240120bac083010e279a0b8c6710f422d1a08fc92f0005032e02d87a480e364449b4805f942201ba01bc4a3006e107420d805f029e1ac435686c50042135c2e68513101a4de410787a70f6a4d1c44582dc80bf01c402f83cd09ca0d62038c037070e128c09c8071304e3bc4c0696030a1a110c2cc8509071501c60658071006e111402f84a90c9e0fc42ba80cc819700dc02f84450c9e5b64038c139006e11340d2405f806e1114327841d094620348e2844d070e10b406580710eea3d9c9bb84e5268e017cb37811f16025c44b9a830b147e0cfa08fc7851de26034b01850c81a300fc6b7403b807a00ecb7f40718fa200dc22684a90042106c20e80d1019a393435a86af062e0c6c2e6814700e1034606587d10d9e0df2065c037089a4de426f84d72b9e3d9c06881e10356032a068d37909ae16743a18f6709be1f4401b844d095210740668e4d1812051c18b8393055501c660480d100e2231c4f39920806f0f8c2548021041a1ad43f2850f0ea61d34379859906f2083c10395592eb605d401b831705d2047c9f782e6806f0f8c254820d0d6a1bcc27284e10aea631c1bc9559070e05c4b37800300421f94175850f0ea61d3435c86f30b321b340bc82070946193c27a842d0582191c01b914d24c60a2c01d926507ce0fac87943e7acee57ca145c3e7055e161a01bc03707f220649ad884b051633f41fd911b037e46c21fdd5f3232d0fae05b8ae315ca2b7c5738adb159e1d94386865b078e019a145c2eb2c72099c31182c50516362419f929916750b06251864f213905c61f1837902e20e1c25182c108ea1b34c6386f309c212a431d8f6d08ad0b061f184a90042083435a87e50a1e1d4c3a686f309c215d4c6386cd2ab2193c323863b05810f9e1f591c0858310b422b939b283e5c4417582c12e225b64150906f11110b06080963921f108361f186f309c215d4c63837902e212a4aac8387094658ec23982c1041a193c06683e687d746fc8de9189141e45b21f3c37b249d0b061f186f30aea0de40b884a9070e0b021f1c4d7079b3d9c60943798a22145426b897c85cf0a2c16341a589520b2c02fc1a500be1acc35786b50c9e1dd47b384a926ee138426b802100061b342e693ef05ce0b1418b88c71b110b9e17586231af1069611895ce80bf0e1c02f877509524ddc160405f8946069411595bd0aea12a41e684db0d1251d422b850906f20dfc9c6970b03ca017c17343cd8aea0e2eb6686f2834b0f3426b9379034a17240018697070e0e2a1e6c5c900061a5c1c384a3079a053c36281ff0a2a107440687a706960e2a1e6c5c900061a5c1c389dd07172ddc5d189a317350e1e2b7849e846708cc58b4225844a054cae7434582e254221a1d3f109f90bb62f0845105da58240374329976e14645e2430fa142448414e912885db114431484510bc2282c18786ff0dfa0bb4202800f2c124a8c4b58fb905ba0af419484793072150c34388da86530af416e860707c64a7cade84af022a042403d8ab100120afc78a8e4d1fb6358c1c34319b0de2c32176c4511f89010e24e8042855b042c2ff41f191e233140f88ce680130bac004830085230f7c3bb428fa60a4ca421c908884ff09fc1c5855f0aba370a13fcdbb12ae3772127c30b061a251a0f5c9850b2d0706175898a82c33284b5d413d9156251a087c10f04cd00d601a813d214e04f49a984532ba61c141568a14827b00d408993530e2e114c022824f027a138413f84d5051e28b453d81eb21b104f6229813d02c2574c2764161827a093c01a8453022639f49a9885321ba43640b09613051d04f6127803b006a114c0898e7d26a6136c14785d90622114c26d871721c24ac4482936b110a1f1c384877d2b4a2d1494d87ab0fd612d201ac24f08a60a4426d828f05da13540898e7d26a61c5c188803525622414957888503821f2c3d6813c85db1c5c8d442db88a6521a148c453022639f49a98717049e4a94b09828f2352241453d8a2c851f04ac832871725690a060888a6a84ff18d4148424f8c9e44ea124c0a300921dea0f5d6d7161d04c601c8033007e400a068cc091c9a06ccbb685cd051e542a036c2cb0006111c5bb83c100da01fea7c873b29a101b6a5f8811113e15942af8b9d17362ac45d084a90ce2183c5c3400397b201fc0018c3905021b5461f8fa900da147428d8c2715f630f400d8aa71886093c60c96c304fd01b614086d517b23ea461f807f000630e435d8dd3117622f445c8883102a227c0368c1901a22a9c1248afb187a07ac2518f77186d034661f807f0502000c61c86bb0daa2f647d48dd3117a20540368069183101b603f88f500d901fe068807f18090346140835717b101fe03f8c1905022bec5ec835d17e60564122407f8a5a0a02036c2db154d000e0018afb0502))))) (q (q (q (ReplayFast.packedGroup 6 0x4c0209ed33d06624ad42138189128e0084216813d125610dc0ba923286630d2c22a933d04f20cc2213c453059e3c4c9198455267a09bc2169301088e109c4a34447a602115499e826f022610b4b1c82eb28ee02741674437885a06241378427ac720c2c8cc435b85424b9a198c4110e0a01fa18cc01d013a544a13ec567132107e603581f8843f26045a341f18d8a5dea095c27d04ea0cc208fc11f02560c620cfd48700dd05b62a9819f1ece05b20cfc21f059505b60b681f1033e0d6a16bc229035a0b5c4934387855a01ba1adc21f0aa605b40f882cb035a08a41a9c927055a08a403782d7813a078210fc01b164a087c2b0825380362c7a10fc01b164a05b42ad801b163a56f403f84a9023a006c1c38b1b162a1aec28e821f06b6057cc64421f9a4210aa0b6c16d0036087c2b38aee843f05b400d8b2482db11742a9816d17ce156c5ef8f67043d05b622e85530ace2aec05c816d30ea2c920b6c55300fe2aec7b38caf14d21da4a6995d101b6204466a889f094633c40b68670843f2a8c5778bd5043e14ac2139875046201fc5f1825302b2260c1a982d72fa62f6c40784a3116a0b445eb425397aa2f3c37a82530e5510ce22c83f5090910c62a981a6884f2f741c38bde848316d42e185bd2e320902212c3df14450af638e82bc830f006c0c381811435108e9c292a112f5069e0a9801b03ca652c0d389d52dca62fa20fc111094e006c32789510c52107c2c992e320e209ec8dc441f8c524b8c2208918874363a41d043cd948a425204ec111312602740ea85e3079a4da406180a103b656ec21084b0879b030c0ea85e3014200840ed841f013a56ec258826102aa1064b828420813b0f3406181d50142027400b8153008e12c40af837b0cee10860f682dc879b107c0ed83cc883f076c20f80c302a6057c2bc837e883f030cadd84b4883702046014415804216121d1c15303060e8a145c28b0c510a7614e91e4882356945b58920881b13840f2428b88aa0a2a1e1c27908910a5e08582968403006c10041a9840e06a20ffc1ff07850ffe3618546821b042c9e940e18bf60382052c0a5021900c601f803087f7044cc2742df84120b7a1c4c20907110fe62e584cc8123011c04843f180d25c52054c1fd01510fae2628ae087cf108409f43e59aa61e2a1f1c2731209080610087e8835306a42e043d5830610421e1c20f0bb90e4e361879085b30b6473242df83fa0b7a1c4c1fd0711090e12187b48717090c3c943798ff20c8a1b5c01b06f90c6605b8abe825702fc08f407f964633cc0958be519de0f0403f412b82560c64675407f8ebe04ac67586cf17ca006c55c821900fe1dd45308ccb19ca35d47f443419f8e52a203fc12b19d601fc18cc6cf16450ba64d5956903ea267c43e412b825632b467983b729d21584665412b99e60ba41de89d102560db4591412b999615843b0812b00362c8a095cab902564d3a174cccb0ac233bc03494ab15710b9e3b0940485c70ef4acd407f99de33cc6568be50772086c665856700fd0b265908b230c1e2c52144d23b13c9087618c8b3e8407080c257406d974601b45ce821d16ee0a2400195890e250a260368b9d05920a2411382e30aa62b2c04542e3851201b410e8b77173a254c46942c982220a26165821d80da2e745d18b9f0c9e01a454994dd000608745b4870f0756539c2a9808b035a276c5a09171162d087610e8b2900da2e745d18b9f00d22a4ca6e8003126a0b2414482e70aa60074a8989d505c50b9e0368b9d17462e7c0348a9329ba000c17398b5059a08745948229044251ecc7b98f5291621fc5a0873b0cb61fecc2b83211e0e2e5c5d08b5501e61b7cac9816509590b9e164821d165201b45ce8ba3173e01a454994dd000608a41108b9b01165a0438698f729163c1c5a086550cb61a5c1908b9701e64a7c25684b514aa105c37688ea859301b45ce8ba3173e01a454994dd00065a8404598f731ea2d0458b98571eb108760368b9d17462e7c0348a930cba0d04a48890f05062da4b50808a82cf0f0410e856529161cecc96407b8ade4422036c07b000601b45c38ba3173e12a42518a9332ba2e5a03dc07b11962dda03dc06d170e2e7c5d183b700f62a4c3ad84a3172d01ee03684a9170d01b65d18b9f00f62a4c1648b7702ce183c5d095bd00d90b263ba82c926ee000a164c07b15262e8c0dd83c1016e070632782c880f710b40e0807b16ed07065cf84a7172e196c1e982e70382000cade8ba12fae229440a981307a9070617383c307a62e7c2538b970cb62e8c3af8447297e52b440586070c1e2e843b88ab1292e2e6c2a9870d0382013c34b86b90e010b9e1db8ba2859303348764027892a12ac2a087850b3616640138648813f027404f8840852b174c14a429da2120a7492542ab8c7e190c109428b85161dcc511428b8226024c1648fb90dc6008453084af08f20aac35886fd29c2607414584a085570b24089809314c23ee43718479095e00841558d950e060a2c71042ab8226023c246809305920dac5308fb90dc611e4257935303125c547cf891312121274109884105561c82164c11309690aae1c782c8826306040c38442805b04c4ae5902d005a42aa130d73d0cc219944b841c18ec662cc78f41b38c1e4cda0c8c441263505ce9ab86450ef101160b98453008a12ba0bac33302e9) (ReplayFast.packedGroup 6 0x160c7eb837e824b0494089811109520474253812f046a01bc3b893770c9e04ccc388313028e04fc0a68a0105425e720a3c6f103162242099c77126ee193c46b88052e3e208c6b18592825f044c11a811100de193c0a787710daa12a408e84a70b16006c07b82ed09c2138c80d8fb531324004175858926ee13540978805026604fc16c867b028e09940bb91dc828f1764353904511621f34247413fa08a164a099d1d9051e4ca4bf69222825f280cbf2830f2ff65a544dd85be824b0acc08240f5812e05b40d9807e81d702749f740e78c062bb2050c0a1122a0b0c4ad83df027d037e19995de8193125c10140c787020a1a060c43910e102a600d8153030a05fc50d818901520cec108808307161e5a054c45b1a6d020676e84b480bf017c03480c10dee0dbc1b48081012a0bb43b9802109de079c05480c705560a4c1598684818f03241768081012a030427984ef06d2193c7ba802107ba0b1436c81ed01be039c063844305721b2cb7996630f2d031e01084ef01ce07b4279812f14fe05f400696f3018e1e5a073c4c909a228844cc40df88960302064c36906de020404a82ed018213bc0f380a90c3a082409982c50192037c2e1888b09e214f206fc2ed012a02041b4836f0182193c27781e701521dcc06482c50dee0084342866909624ddc33540c985563842054c0c10dee1dcc0108ab315d21c7410380a90566084a060c3690102025417685170c9e0bb404a819700d23dd4a43836f06d2020436a821d09de079c5e8891905563cec1c0901f2136415c2f490b92bda415a040c08100bf3dd402f408181820dbc040809d06c60322040c0c1012a01a47ba8a110dee0dbc32782ed0ee6037c9bb856f1b061cd407380810f2d039e6c1864f123203ac0738021057a23dc55940eb843a0ddc11940e78c9e1e5c15580ea81bf030404a89c105ba01a41ee836f0ee6008406f841b2de607442b98965096a1cb406686d915d20d0c30f80e7057d037e1b780c10c9e1e5c1558081121a03aa060c0df06de3dd404a82ed1b1e03d4060836909d2079c7b3864f14221bdc3b980210c0e049425a84b10c3a112c0ae888d0bfa4a7c0a381a911ce01541fc896d12aa084a0d4cd0919ee34f455f8c7326be34ea0a3c29f028d057636184970d0904967b3861f00d212d207ac09d2ef1037e9f7853301be187c25a40df8ee60f840fe853327de02541768021134a265c6ca870301be13a407a84fd0d82049423684b082a30acc2a8414782ba0c22007c017001e5ada066c0f31db502560668a11012a0a2c066c03700dd025622d809502b251a204ac03708aa064a01bc0370036308c1964037806e025414c40378c9e00dc3a580958dfa51a45028451028e025403680370c9e054403480cd111905460a3831b09d61bf404a863b0bee17d4c7486af136e28140d4943102a2562c1039681072106a64f5854303f1051e37e80950c76177ca1f806d051a051c502803709ae13842bb86cd035214fc0fcc3df09f906a6c02864f2cde14ea0a3c09500da281421680370dfa193c2ef8f670952128c2288a110ade50fcc748473019a5cd4b6c971105420cfc31690f8812b0b2c4db85df0dfa50fc511806d140a008401b959506fa5dcc1d084a5028e0c4c9ab82c30042193c4a0809501de302422896d882a300842ef86af0b9a17dc2fa958b07be0d0a0a3c111028d00de19686fd0c520c6c01b8f4300420c5c37e85df05da28440268623074206a40a8837c8093008402483ca806f0bb418d81f9045663242ba803712e611ea0fcc1110dfa63a42ef977308960c6c18b84b103f210bc2b993a51c8910be010994b32820e841be44278cb6109a215c65b276e52ea01dc03b222d109e3b2867486f30d841bc43a5837a228cad4437182a60dc21adc561269d0d363b085610cd90d161cf8f2506530ca45ca433182a60e9204fd61b2f6e027cab742e9813a061c62c42bbae0a0762152c5770f7907e6104950e826b0c5c09a410b82160104aab873283870f741c64097838633a42158ab719e20b3c67881c319d2025c65596ab0549025e59081f917c608a415d815f012e01fc0e18ce906da252466d851b124107e615d8be305d208a40af809700fe070c674842b156e0d2c590894919b6146c0fc819285d310ac55b80bb19910aee5f1809700fe31f415d82e906a22c84645815304890ba65908cf118fa0ef42158ab7038633a41748ce30e1a26b466442e9812e01fc6788c7d0d3e2f8c2158ab7038633a411081ad0ae60d143f78cda857733c463e83bd038633a465582a5934e332204bc1c319d233c43b0842b156e0884664816d01760b9c167887d17c61f8445682bb054a559caea8283012d0b3e2b282e8857733c41de89c72d55070e15d857503862f8a15dcf6708560b2a0e1c1bb19e20f042158ab7057607020c5c643145104f609e818b05164cf20c5d1ed031604f4137923311660d6c886418ba66a0b3c9a9933d031610d41e793148317062c886813d290e006c55780bb1961062e167813d031632c49a9933d266a04f421a84692629062e1679353027a042c8f681c3128e062c95a84110e0a0c1419289d08317042c09e809303162cf40b6834d26750b3e8f6813d26020b3c020810b0662070c4a3992900ea4ad2198d335087610bc99e844f262905d60da8344827b47b422a813d08a6)) (q (ReplayFast.packedGroup 6 0x21608380c501860764010865280ef5a040824071805e0044327800d00ee1584088888d010a01c4b40829c810b00343278069005e1584088888d024a006c1cf84a526ae0a72038c01f001a006c36284c700e2562c27584e9092a360c348407780d2006c5c2402f8696007c00d886d005e0ebc5a7402f8696234c2b185550c9e00bc2a9950d10da088c008800d022601dc0a1982f0a62195430381df010a02bc70b84a51bb902be36280712b1612546254085801a0494089801b0652129422b808526ae515c07182be80e31b140ff956c8023007c008405587663a4a019c00d02224c6a017c00d0222292200fc125003601545e08055003e00cc0348125144a006cb5c8b9d16fe1db46b494a910221cec44f802f2f9233b475183408067015400f800d024a044c00d864f094a01a408896b9173a289403880af1b4a307c50f85bb0cb6159c80a90f91f4200cc451889b0f6e211c3f081c9016a36cc0fa819b0bb6075c24940af868260cc2b38c4680e336bcc198e1a80ab01a402a801f024a006cb5c802502ce0f04ab485650da221f44218d7f0fc23674acd8b39050a36b2012c01b024a5ae40128bd51842000c4ba898d0cb6220460d889f094a5f2460b4025876e0094a744055803e01a400d8951170a5624a74402f9b7a378c27f8f3c804b1584001401f80d200bc16e8055094a160c1a5801f024a006c0b08337004a285c3ff8f470c7212cc58f40258b06044c00684a50222056c327802501d20d2c00f8227024a006c03880f901e212544ae81e30aa65b64bfe4071855e01c412d825f09e20df2038c15b0c9e140c4ae80af03c6110c013936914e101562c1834b003e049404b816100aa0d7c654405580362c4c04b88d311da05b4660402f8222089c0d59340803f044c037801b00da057c327822703760bac0068113003e00dc0cb811128c6042416e802f2e6a2c04b88931b0fee09b490d81cb248900be01b800d044e503431e9253088601c40f6909e803f04443278227001a044c00f9463281a198a009c45709550036006829900aa160a006c2ed0c9e003438280690696044c009802e810b049400d8077010a439c1118bc4810b196c32e8d0280ef006c5e4402f824a006c58b8b1302da234c58f401180d228ea006c01100d2139c00684450c9e0bb4089801b00ee25440174077822201a400684450c9e0bb400d89f505860154359837504ba090c331405580d20034222864f05da0494089801b06fa5564c028013876a198a008c11109ce1032006c2ed0b0601dc04295d309c2136c2f384e70d66101400680110026079409284ab04c21bec0748115071a188438586970c9e0534103815d318e0c0c24a824306aa0154ca3415d80d20d2c0928113003605f419c817f139e403c83b845d1d210536034801b024a5ae4327834b322a39344fa812500360d12042c14d02ba160c00d806905da044c04283750c9e0d2c09284ab022204540c2818b02ee3c141cf832910da5f5469683b3208a561419c8dd7035a16da0c5c185029a057403b801b0b0601a4089808506ea1b1c176834b024a23fc0bf8a6502f613fc6c68ec2830b057403b801b0b0601a4089808506ea1b1c176864f069604940c2817f02f64de46c689af04d105fe092801b1e0a05fc1944185829a160c00d806905da044c04283750c9e061419c9044830b049400d84ab01d2160c0348113010a0dd41768111022a05dc0ae83291e0a0d2c1cf886d029a12b41cd8119297240fa0bbd37909ba13540f2414d82ba160c00d806905da01dc089808506ea193c1a58125095603a450b817b0bca4de4494814d044e1bac25693972e960cdc40288b6829b05340aec58300d20214327834b024a05dc04b900f02ba05b48ef9335265a0c44271915682ef01a41768113139e04444028a58810b160c08980770c9e0bb407b82eb06ca02140bb89cf268e34120bbc5830226025c1768077010a049417586d500d2193c1a58e6902ba05b41349331211e477c99a84e30c1621e416084d5264d0576663985f194902160ae811100ee160c1b282ed022601a4327834b024a006c0bb8f05073e0ca443688d1208a0214407824d13510216034864f05da044c8229347100a02120bfc01b024a0e7c43696b91a36159c1dc8341178105de0ae80770b060d9408982ed024a1b140bb817f09a264546c69347135e40ca0bfc17702ba045403b858306ca0bb47da811300d2049425580e9040e05fc26e84d5135e40cc1208805072e1c520bfd8c70c021254a6c82a482ef057408a81110226193c1768177040e078c26a8601208905de2c182ed00ee05741b281130c9e13449a3904482bb045409280770222160c1b282ed1f6a006c50b814d24f20574c8a84dd1ead057610381e309c63d0a0a6c583069601a4092811300ee0bb400d8a17066e1b1427a8fb50c9e05740bb850f09aa05320bbc20709561254a6c857700aa09a20aec6c509ea64546c6814d878a09a203bc58300d2193c17681250226006c0a6815d147601dc26e937916a505760a6864f024a006cae984db26f22ec44fa414d8b0601a41b541478ade005a09fc60f0c2601fa099d01d0d8e0254ae0412f85da1384c4c401f93865c9a00bc7850a8211d497796030886005c00f83e6824b0474161812f0222044c08e81250952193c20f89f4825f006c088811d024a) (q (ReplayFast.packedGroup 6 0x4cdc240931e8087193c98d9735087a0644b8f888d0086242407040438302136402199150c51010e32785990462136402181310d9e15bc3ac862904260e3c9224011832a0604367822b0056031c14f823100224a8c271815909ce012c4ce813b029216cc2da8f6701a2029c0558479051e06dc4648a7702d202d404481030232030496240118272193c118801102e604141e684952d250046c3a80110192084a0b9c0110c4e07ca09cc2310e8619040f99426805706540ac82e90c9e0a7c11886cf00564a8c27184dd009605242da9427020a3d9c47f80ed0e8604c409c813b01560a3c464812d0f2d04e62a4827f25bd00ae0ca815905d2031c32781fd06ce3d9c3ba8105005604e4b6c402b830208c4367817303e6126424b864108e211b40158131035e06e209cc3730272193c36797271f560eec3a841fd832a031c0ac82e9030208c436788ff0c9e5b6438381730f2d07ce7b087793182110a09cce1301c5031e0ac80e32f8604e415586cf0006065414f823103e6038c7098f670eea381c27184e5020a0a940fe874909360e34685979d077e0bdc063807320a907ce3678003026a34f46a0816d84e234e209cc19505561b3c0018139006605b46e080e306ce32c46b581050fce33fc07981311a4e0a840db81f28557291c0ca42a58c520bba150cdc302da37043dc8dba832b08c414f808d032906460c89726853f038c0c493ee853b156c24340fb8a361aec28281f701f50a6639d8d30852b0e9c211428985120b22062c55d018901c610c807080371b0c00d42938bae1aa213dc76106b5010e1078042830f054c35240cd8cd20332030c153030d010e0308042818309ec060419183225cd207dc0fb11f9096e12d89d084cb183cbe8421d84ca0b720cec0412d6d0346053819c80ef25ec9f18b8880771944317403181a200c401d400d801a01da040c00d0101042e006821c80430084085409f801a027a0bac02102e90a3e010893e84c30084130411f801a047a145c00d1ab50486006812084d70034135428580421a8213cc02107d90056010801484cb0034396425d801a102210bc00d042d029e01080a684b700344d94255804223e2047c00d011d094e006878c836300340d8424d801a16aa125c00d1705090e0068a5481db008407642418042359a080c00d020108d6006878e8467003450d422b801a200a113c00d13a9088e0068232843700347be42158042277a104c0211ca1081e0068a32840700844fc41ff801a29f20fec021137107e6010899883cf00842f541e5801a21220dac0210369078e00697b883bf003416341d7801a2a720eac00d11c9074600688e0839f003456641c9801a2af20e0c00d158506ce0068ac6835300345444029804200a20d2c00d1555066e0068aac832f0034546418b801a2a520c2c00d154105fe0068aae82ef0034548416d801a2b520b0c00d158105760068ac882b7003455a414d801a2a120a1c00d150d04d60068abe824f00345524125801a2a6a08ec00d152d04560068a8a8227003454f4111801a2a0a084c00d15a103a60068a8e81bf003425840c7801a2b9a061c00d1589024e0068a98808b15cc16b403f820602d413d8168807b5cb412540199462132a003c103000e05a41ac8019016a011432792bf07864a2a00cc0b5008a003432780e9257e46e401f843b07fa20643e78019242e602c2f7963905d60be4162925f055209540f340198c9e46e402292bf026a22ac92f400786b202d408180450212046c01e864f01d24afc8dc803f08760ff440c935926b61fc4425801901864b2c2f681a509ee497c20984c3062e1a2c06f8463000e16a47fc82a9018e490200cc0b5008a193c95f843b2372003490b980b13f658e496582f9089a38ac00c8a2324be02bc04940c38c9e4f2c9a380c324bd00f61ac8103008a02d4084811b02221b9408991ad0ba600f414a916b08760ff440f8865260e149c8d784f50851044e2ea827914cd0446327928a8213193c9694107855e0852082c00d095d040e327907081ef18a402f80e281e3043403740eba3a245d48ec8a0f232d03a62ea91b881cb02ec1a640e3801a0b2a019c03300d3003425a40339b7e038c0198d931bca01a46ec80e507e630c2072c6cf172100ce0348dd9006615d408e8ad91bce36fc327855b01764424075801d1b0e0eac96f40e3ab7a00ce61880331bcd031610d83b929ed01a65c880692f860b546c9406991be01a2061c327129d02d632792e280c7018c08140a1855e085405040af87be0db41b38a08810b049c0ea81cf055901de010854f297a586a038c0b918fd00ce0198069801a2b62019c3c1037603dc23281c0805f0edc4d340278ace01ea012cd7d1e0d007e19a900480370e4c346400d801a006c036400d801a160a008c42d004e0bba006c069003e16e4008803302220094327800d02261b1c017807106721e5c096853a80e301a4327840b069100ce08a810900d2193c00f801b06ea1814331402f824a094a012c111004a01c4327800d0ab10096017802500e2193c2b9811100665a04bfd4071805e0094038857300ed0096034864f003e393408890ed017e0094612407780e201a4017876f024a006c03b8b85073e03942528b790cb619cc45181bd16f901de092857700ee0424042822700d2193c00f800d2db20e74256817b0b71) (ReplayFast.packedGroup 6 0x2d3c04a862931d2219c22888a314c24e1c037910d094611cc5b18a4921f21edc3cf90d3143a0712061c0c3001a03b601f80e28187030c2a981190019030e00680e30186345c0d440c38186038c00693ef01da0dea061c1a5001a038c9f7864f069608dc3ba89d102ba073c3088107039204c4be49337113a228c44d81050aea15bc45a8809115a049c06182d10e7226c41d6958f038206a425b87f31212653493f849d0719041e071813502ba00340e7867111463d9c2b780c3094606f40b040ed801a1b3c327811f019759bc876405787a6038a006c0e3001a015c4e88f751695015e006815d1a7a02ec04b80571696032c5fe82cf1ac9032e3b386d502ba08840a980cb10fe22043fd88b50f3a03f407f806b03ee248c68782250d7a0d5c095822d0ddd032e3b3822108621652006c0cb0aa603b41a3852f001a2d3a076c00d00ae073c07a80ed13a2183c28f83d681db003407a864f1902038c08b86131eea017c072d487212d032e065800d1a81032e00680570016073a053c51f04c9011e14c897880171daca3d890f31ea02ec9a7887f10f621f444395230e7a1cec32d86590cae1e64400886b0fc220f40fa81f701aa035c002848709120fa421f85d300fa026c29a846b13ee20ec41c80470f7e0b4c0d1800b0d05026e4c3883308d501f611c823d0545002e2e9843f07d201f43e680472cc20a8c11e83830016026c235883726ba225c40c8293104a048a04dc535097a22a4149407d907622c423582930a69011e3ef87cd050e5984151400d80ae1dac03e822101c60034a3d94ab121e63d4012887d1102548c1d586570ba21f8441e889f008e02ec13d80e509120354002843f01360634151409b8fba0a1a023cc73171227447ba806c801b154c1a3823f045206b449382d703c20f8402387431e5a003203ec0e300ae04d403e8167024e06a40d38f7513a2092c28f809b03a60dc40e4409b9a46080430b407daeaa220444f80e3034a2e244e88f75035101963098073016a0a34081405781c6015c67d80651eea2d2202bcd6100ae0d2c6ae81b30cba036446a94912a92226468a8bfb27863b4c0d593eb0e86352a032c9d11aba358402b834b036631ec4b78b8916922264117816f10020f843a294c729ae0ad415782cd088606640e38d150db65a845fd82711aa9015e6ae81b318f600d407182dd16920dcc1b389d11a1a1d9430883c70d7a015c6a3865b01b63ddc2158065113a226c22c88b5115a1ba46b095490e4a1c8cab38bfb00fa355202bcd5d006a2d241b989d10c220f741ef80570366193c07986691a760e3405d809b09961e5c09680cc813700d45a4837313a235741b38d0d03662e2444e88a30f3e03f441f87fb0d7a23cc34b8d3b014e015c216864f05d259bc04d852f1a9e154cad8848904da3d52053cb49006a288c63d805700d635740d9864f06e60b744e88611014e351c2138907114608643cf8bfb01fa02c41b840a78106021c0c180f3108209e414084550995015e01a80a71a5a357463d86130c9e038c098909701c604c46968d5d18f6184c05a81b30c9e0fc4a438183065e274405896e508d2027c45980fd00ae1b6c3cf81211146109c6a340a79a5a06cc0398c7a80fb01f4c5a8d150e1e343405385530ebe4f9a053cb750ebe0f1c03386bf098e353a01fd3ef002f005c1b9806c802f005cade966e802f032c7b384a306e60dbc32786d5046e1dd407682ed2b7a29bc27084e309aa100400b8fc12e7a3ed41208647020e114c8008445085a029c0b4803f016a25648cc9510814f1114229810b021e0c2c053410fa08a2c32085d121049e2bcc1e08b4e81db032c7b384a306e60dbc11b80ed04a6017c22b84e50f363f02076c0cb1ece128c1b982370eea051c3278b012db216b41b9836f1696193cb6c8b010196128c1b9836f2b7a06a45a18af3169e08640df8b4c8197032c098813306e604e4ade8237020a29bc087836f2cde521c32784212d025cd40c896d902162be41df80ec821f193c2fe96810cd5032e11b810500be0984537814f2b7a0dcc1b781330eea13847e08fb504c6032cb408495035e043c09040cb846e04cc1b995bd029e04bc09d84e109c6017c082836f0c9e17f4a439045161a466412789ed03f640dc6c080ca8277033cb2c817d042d04e61b98223290e0dbc08195bd01830304001413386d204ca03cc8a700a201e2053d12123be40dc05390b68263017c31440d18c2a034208ccf6701c5007e107801e806b00d43734117839e01cc64040f581c603b60198cbf172a00ac1b98de90c22384c0768d3301c2378c3678c35077602d2076c0e11bc613ec5ca40e18b1601a2068c13f012d032e2208af881930bcc49540c784da0cfa056c0ad244103061e083bb1a8102ce0ca819281570fbc08140a7a3a202cc8ec40898ac6087a02cc65f06f100ee01d82be80973d9c2ba966e806b01bc59e806f006a0fd402083fb067a037c034804b050a08740aa404b8082003c10d819d1e263fc43bf80ed00b207b404281d903be08a476982ad0e8a06b4010847a806b00d43279296806b01bc38b803509ce4d4c06587050822010e1f1807e805708440cf4011853e065432780c700560044030804309c61374025899d029261d4a1381050e8a1d1c07693fd094252e404480a70882273c07a40a7a02a045c1344089a216)))) (q (q (ReplayFast.packedGroup 6 0x122434e832100e611641fa89ff14e62e3c06693372e4e1a548af40278ab6193c00e86d509460a24053401d800a000407182dd045200743278027178601fc3ba83e112722ef401483ab077a2dc400181ab0642011c5d580f30886128c1ea82890c522e4c0399096808f1d7c1d24029800a2f0c000806527d22e4c32d84a31755009e00280e3003a000405d803f30ae2c7c0018247077a0a9c3f188cd12f600e45dc401d979600fc5e2400b9196038a002c00101760b742c580df001600140708417253e1164000801d28f640ec045401d800221f4440883d0f3a227c24280fd0ce20fd4035860708ad00160058005176e000411082e70ac263dc017888100062dec44f985716362e245da40058016000411080e1000a216442e8857107a1e7444f887b01fa19c4a3d8f23131a01ac3038553003a10cc347400580020f6cab9800b0b16193c21680050aa615842aa801d08b22efcb99804f00520e645e593a710fa220441e8027090900a6b99846f08da06b40fc8047220e13dc88184cf0052079c11480e28053442c237868f202a100420187d304aa00a412f90c4809f11b43278001044203ec5e581f9092a43fc023d89704921a3a00ec00104424a7c0668407083203ec5df81ad297a080c5e586b11f690016ab982210ed651ec355934f0f32243c43e81f701aa035c002873d0cb2195c3f0883d00fa122424385d30136116411d85068017000405d8001003a158ca6e93bf0776002a00ec58b00d2037c105801c804f08843ce889f01fe03f43388b89000a294a00ec00107b62bc448d842d091608843b5947b0d564d3c487879910fe21f439e86590cae07dc06a80d7000a216c41e8489090e174c22c809b253e101c20b850715fd00060eb80010222007404981a1009e01b40138125049a1dac9ee887d0f6620f405f80470d56237441084890ba6046c1dd8f6300d1009e0c2802700da0074049800102220314074404f803a024c00081110abe0612013c18503ae1d7c000811107820074049855f2ace233444f803f02262e240a6401d803a0614000811100da59bc32780bf004d00760c28001022204940b381d68003000400e8039845206b42b98352803b061402a812501d20f64409888300a601b2000c18500aa049404985570e1a02cc0eb804f0d2e00e43b9801d2752000430397d0803b024c027869701661c3402a81250aae00e44e08115078e075c3b5811d0d7e019c3868055024a155c01c8229009e1a5c059801d0006270408a877303ae01b414a819703563b4c02f82591f6a0e541728c8d2cd25642033c65500cd00e602a8125003a000c07481b10766530a000c0b300e200740018093009e1a8c34d8055024a155c36a842d0c9e07440ea81d709ea149c42f886526b61f0440f80ad091607c420b86c90172168441280010072103c87f930f03b6453a05cc6970172135426c926505fa453205cd93f09ba4bea056c18b00aa049404981d70ed6052c036404f80aa04942ab870d1e0e07a40eb876b0e52233c4049473096e220c2c8955508b223343f181b103de231405980710c9e007400181d500da24ec230845f031607c408e84f9097212ec02786550cba050c07980cd029a090cc7883bd217e613408a85fd0c1a02f412880ac816701c40eb8055024a1dac00e80030226061434f806d0ac202cc049870d127622fc4d8818b03d2233c44188092aaa1644a398459040e12dc20b977b0a221d4c1c240b380aa04940c2806d0ac2075c00e800302261a7c32797330ae64ceca3a93370c220532038c06900ab232c02a8185003a000c0eb80e92b7a1cac0894055830a075c386809312720074ade81e300060154074401d80da075c00e81850c9e01c449c98570126044c0a6855b0c2260640c584a3014f18a42ba933680e30074327818500da03a41db815f0aea632496f855b012500760c2815f03ae01b4092876b0ac200bc074822930ae044c053817700e20eac0cb8321035600743d781150ae659a411383c70d7a024cc31870d00ce196c32e818b02864a7c079841702fa12b2038c12503ae158432792df0ae6024c03b814c80a7075c09281b11319003603887a11eed000e00680c3000603943678bfd0432014c6a484a3006602cc03980968167000c00680c301ca1b3c5fe821900a6352425180e31a7a02e4327803f01660a349f782971f56442a059c00d01ca000c06186cf17fa08640298d490946004401980e3007e274411b80b32b9e384c6a88fab0a3a4232072c0031695014e0018d3d020a003407187750186122c12e8f6717fa15bc05c8d57114221bc3ce8c7e8007003402980c3020a000c0718f670ade05b2029c003001a03940718f670ade128c01f89d1020a1d740618053132a3512029c0c3000602e408282191699000e00680e501c63d9c2b7877526ee128c327803f13a204143ae80c300062fd45fc865b12761c3418e98190dba211436b8fe700a5039600680e32f86039400680e3119609aa072c00d0c9e0414071803f13a2184431480e51a4e34ac2ad93370aea096a072c0c3001a038c01f862913a21844327807301ca030c039800d01c600fc4e8861127de038c00686cf007e18a432780b5212e0a5c1974105801a038c3ba9377001a038c01f89d11aca32043088c01018602dc10c82370eea193c6a0966f02e2442c5c4953100d6) (q (ReplayFast.packedGroup 6 0xa00bc0df01c6004c05b8895002e00343278027005a28bc47484cb05ba2464006888900a20aa412b87cf21da42dc3e283bb007900b600682ed00be112c16e80f30cd24a7c077806f31d2219c23c83dd07be06dc7a492a7316a110c646802b809a0822013c013112a0034013844b0241009e00b80b7001a193c47488890f2e246426580a501325034121802d05ba004c21682a900f1005e00980b7001a009c00b8e3907822254015401780d602dc07e879f1146009c0dd966f001a193c33890c5216e09bc00b402b88aa0cac04b4017802e33b2013c0e300d6004c05b821901fa0b3c3ce8881007e26140f58145004e644c216800d0c9e06ec025844d00720e6408684f508a628448e290c107ee132c444881904de00aa01cc1bb2cde0034ac3885306da00e2025c55300fe339c28d83c519be2c94ca6841d010e05d201fc0e31eea038c02f80b7059e00340dd810d164a214c1b78039807e0caa019c153007500ae7a290ac802300440344029885a004a013c2210111008e1ef81c2802f056c0138cc68027038c00980290daa18a4027857100962302009c0e300521b540118017006600ac1ef80130c9e00e41e88235019500ce00b802301c6014c01486d507be0db4009d22b26ee004a00bc0290daa038c31480330c9e003430882732562015400183b1002d0156327824723d1004e07a817f002600ca011c0230696014e01580e28047038c07a864f1242008c96c89f507560014649404f8daa0342021c64f001a24648008079067e45d201fc3bb000500a601480e3007e01a2014c02901c500e636780688053193c01c80f70052010c1d8809f00fe000c26582470ea20eec0b44043802e01fa014c07f002e00e407b8029001a521c1d8808f05ba01fc367836702a6000c01d824705c23cc4255814101f210ec1e78f8e807700143d7402980d200a4071803f0073193c0068629008500a603480f501c600fc03f802381ee193c006801730160ec40114025860a0d62011c3bd0005005e327800d02624112009cbd7004e32c2006c20d0c9e1e5c012800d012a00a432780e307be0f7416e80a1000a0adc15a85af007604dc01c801306de0d841b6934708ae0a2434c8b66802700a416e82b5001a038c1ee83df056e16bc01d8137004a0254011804f268e17f4009837b00a6033c3d482668027005c00940538d9e004a027c02901c60d9c005403b862e2322014c0e327de008cb37822700763c4c16e8015005100ee00e8193001500e65e897e1087e02d4926829b2e2d00960718039004a3c4c0374025807200940c98453042100e600684e10046038c7b3800b06ce00a62fe80de804b139c006c0e305ba007400282b7056a00341ef83dd00120164001402385ba0ad415b80e30c9e1e243cb80a3312e59bc113801d00de08a44c783df00760ffcc1c81e0803b16c4174801d012231641148386803b054c117808d0465001600281ab2cdd0016002806f003a08a476982ad0e86061c1cb401d800a01bc078939b045e008c1cb4005acde007432780b104520c6404e855300520a0c01c8003000a1b3c1b383df00c62454023800907ca14dc4208697006e0e54798870b208a01fc1d481e5004a33b439483bd0e35009604b851b0442009466f40058072000c014809d063208a400e837b008e0764302817b1e62232c0029634808f0ac416e403980520b74158802907be0c640ec836d06c20274b34822702fa00e41ca83230e9a135c023937700d1011ebbd825c807359a41b68361044e05f452d83df05ba054418b850a805300a41b095810e860b74b50937730c600be53980de805356043a182290e9e281c1c6937705ba03cc06f401d89220dcc005400d86020c94001400b80da00160028bc9000200140058bc10442193c05d82e7059e1584017827b069a21f45828b8100d6034c06c80db107a2ccc5d484870cd2116404b929f010201a420c806f082e0034bd5803930ae2eec1718002801b3d4c88382bb2659002e00080050176193c5e480ed178e1d740058b052cde159c4ca91090ade2eea002c001003a015c0028af7004e2e12002c005000200740068b03178a009e3af8567078209f445188cf294d0036006801d2cde000405d803f0c9e2c1cc828bcb22121d7c4ca856f1779003602b87650002007405d966f000a00a4006864f1606037ca948b310cd203cc58f8611221605c404090b704da1e5c3c48888801b3d9c00e80010176193c2b7800d0002009c58e827115dd009e36a966f0c22442cac38095202a443485b869f04da1e5c00181cb111100360008b0904322c940069531004e2eb2014c765003a59bc00080bb000a2bdc5bf864f170a26542b3807b16f9007600e80e2804f128c07a401d919600740028bc4803b007400080bb000a193c01381ad127200a45988b1f17122274451889b0ff61e7c3f088ad01fa011c5b683ab31fa61342a989db0005011e0358b1f04521b544e296a111ee0a0c15882af054612b413b826d02ca411cad382911e922d72014c001292223545b6889929fa5a82013c005004e013c0238029174d013e0138005177200a63ba825c804f007400080bb000a009c5dc8b1d1712228c3cf80fd00e6128c5c640278e1a156c327801d000202ec0dd800505ba009c58f8611171201dc451889b07560ef43cf883f115a2db400180fd053a) (ReplayFast.packedGroup 5 0x140754009831e05ac9fc94c900220bac4c48009063e0acc16e401980160064071836700220bac00f80610a71006600580e3001a004416e82eb003e1b4c00294c905d617141ee8029200a050464182f5003100a61ee818f02d64fe4a6482eb0b8a0f7c0e6800905660c7a00fc00502d10076b6c806c8033405c13a910e802301340014007889a4a7a002c64f003200440718005000e003401d8037007a00140018323003a013a008c00b0096004401b800b003e00a2008c007001600a4030802b2b96004416e80e300260aa41b38457268e0102015c00b009600a4273800b003f01840a98005003e04041784029801600a401b804b000a247a014c00b0086012c00380310016001416e80e30552248c0158f930052004c03c802d268e115a021c00b0086012e02580028087001c00593f9000a0b7407182a907ba3e4c48f8ef3005259bc021404f800e031c48c40419232132c03c833e807b007c055826d05f500b6002802d06160f22016c005005900ae002800702060c2c1799018802310b4008401f800a0c34064400580560014071803d09ce007c0bc800a803f001c002802b01c600f427383dd003e063c005403d800e01bc0718005007a138c7b3812900160874057403d8c9e0104015c0e3003200961b6800a800b001c01e80050016038c037805f045e0d9c4338b62800b00f404a82dd000e00643278315001a004c071842d05160d841ee83df004a219c15882b3071205441bc844301de0014015404d8016012e1b680e2807b0b74003864f0026038c03783dd07be002c1b6836707d60acc33386690f2e0ba475b403b8c9e00340039044804b001cbf08e830c5a2f4200cc06f000f009403a80190016004c01e8083010e0cc4369803d0006009400c800b0312012c01d8f31012a01ac003403b8016062432782dd1446091401796070076001436997da8097009400581890c9e00f4020c003049e4662012c03d000600d41838025001602a4327813c807b00f4005836d144500fe079929f108206d468e8214807b014c2298053006a0a3400c800b0c9e10b4175845b00fe58e497b86e525f9006600c80e2805f0ac416f8840805b00bc1ac4019848e0062012c2ff00490066006801900060db4327828d07c5006616d803d2d62193c016828d003100f6327802d007a02540068018807b00f4327821b005a0c941918a23084a29e41ee879705ba05441c482b10cfa142c221403d848e000a01cca23084a086cb5881630b1a094c02e831902420972017c2f923ed00b60168075006900b6146834b0c9e00b478983e2805b038c0208b3d010a3fc4367824505ba625c01740279d0a))) (q (ReplayFast.packedGroup 4 0xd40718009001a000c007845b00fe0d3c2e28108801f0004004c0e327de005c00480130006003c36a806f006a0d740058083001600540088be6801f005c00480130006002c03780350106116c03f834f18c600446bb40098c9e0024001400581ee001a001c0e3000601bc146800d006a193c01383e30c9e01fc00786e50009003e327800e80130ef40044003804a000a00ac2eb0409004600a82dc800b00148f4400f800a477a004c0052371001e009800900220bac00c800f074600e41d1821b008a0f741758007033a0ab402e81d308a6163cc918020800f0f7c9bb83dd0f5e077469f82dd0036503400380de80370b7406f84210cd2113402d898f00361282007c00900220bac00781890a01003e004801f001e1dfc16e80090052007c007801900220bac3cb82b111ee008c00282eb025a5c44060801c803f002414b80dd0022002400c836705d6007c0178796803f0064008800906ce00a428b800d010e0f7420a8f31003e037c226803e803f10b47b384d7089a007a014c45300110066511800980220bac00c80e300520274004802b0016232c1ee837301be58ec06e803314a207b2015c045013a0f74015845728b24a74073833903b207fc23d402b844e0122004c00b01c600a400c809d07be0f741b38008805300641b8800a803f) (q (ReplayFast.packedGroup 1 0x1c04a800300160d9c17683dd001a145c03081890302235c0a481570f62011c225828e8003003c01a80e300120034001835106ba00042e2819a801f) (ReplayFast.packedGroup 0 0x38c3278001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36833 : (runProg 6 (evenMask 217) (s36833,get4 s36833 0) p36833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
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
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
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
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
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
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5971 := (m.poolC false [3, 20] [46] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6621 := (m.poolC false [36, 53] [30] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 51] [30] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h22 h54 h82 h84 h86 h88 h94 h102 h104 h106 h108 h120 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36833 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3589,Z6713,(R u1 Z3 1)⟩,⟨(R u79 Z744 79),Z4498,Z7335,(R u79 Z744 79)⟩,⟨(R u106 Z1752 106),(R Z5114 u126 126),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2635 113),(R (R Z5811 u102 102) u120 120),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z174,Z3761,Z6853,Z174⟩,⟨(R Z996 u24 24),(R Z4732 u126 126),Z7631,(R Z996 u24 24)⟩,⟨Z1933,(R (R Z5234 u84 84) u126 126),Z1933,Z1933⟩,⟨(R u49 Z2932 49),Z6028,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4014 u102 102),(R Z7014 u54 54),(R (R Z378 u24 24) u40 40)⟩,⟨Z1300,(R Z4916 u12 12),(R Z7768 u54 54),Z1300⟩,⟨Z2199,Z5471,Z2199,Z2199⟩,⟨(R Z3118 u108 108),(R (R Z6227 u54 54) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z594,(R Z4204 u84 84),(R Z7199 u82 82),Z594⟩,⟨Z1447,(R (R Z5009 u12 12) u120 120),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5661,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3325,(R (R Z6528 u54 54) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z6747,(R u65 Z29 65)⟩,⟨(R u15 Z767 15),Z4538,(R Z7375 u54 54),(R u15 Z767 15)⟩,⟨Z1809,(R Z5145 u120 120),Z1809,Z1809⟩,⟨(R Z2694 u120 120),Z5855,(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z6899 u54 54),(R u65 Z226 65)⟩,⟨(R u22 Z1093 22),(R (R Z4750 u12 12) u126 126),(R Z7665 u54 54),(R u22 Z1093 22)⟩,⟨Z2029,(R (R Z5257 u84 84) u126 126),Z2029,Z2029⟩,⟨Z2980,(R Z6095 u54 54),Z2980,Z2980⟩⟩,⟨⟨(R u1 Z426 1),(R Z4062 u12 12),(R (R Z7051 u54 54) u82 82),(R u1 Z426 1)⟩,⟨(R Z1338 u82 82),(R (R (R Z4934 u12 12) u84 84) u120 120),(R Z7817 u54 54),(R Z1338 u82 82)⟩,⟨(R Z2263 u42 42),Z5538,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R Z3175 u126 126),(R Z6287 u54 54),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z622 15),Z4322,(R Z7232 u82 82),(R u15 Z622 15)⟩,⟨Z1504,(R (R Z5027 u12 12) u102 102),Z1504,Z1504⟩,⟨(R u49 Z2510 49),(R (R Z5724 u102 102) u126 126),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,Z6572,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3680,(R Z6774 u108 108),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4600 u102 102),(R (R Z7442 u54 54) u94 94),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1838,(R Z5163 u102 102),Z1838,Z1838⟩,⟨(R u113 Z2743 113),Z5914,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z269,Z3868,Z6922,Z269⟩,⟨(R u88 Z1216 88),Z4818,(R Z7696 u94 94),(R u88 Z1216 88)⟩,⟨(R Z2105 u42 42),(R (R Z5277 u84 84) u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3045 127),Z6139,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4106 u12 12),(R Z7122 u94 94),(R Z484 u42 42)⟩,⟨Z1388,(R (R Z4970 u12 12) u102 102),Z1388,Z1388⟩,⟨Z2330,(R (R Z5558 u102 102) u126 126),Z2330,Z2330⟩,⟨(R u63 Z3247 63),(R Z6431 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z689,Z4376,(R (R Z7252 u82 82) u108 108),Z689⟩,⟨(R u22 Z1520 22),(R (R Z5051 u12 12) u120 120),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2533 113),(R Z5759 u102 102),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3465,(R Z6621 u54 54),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,Z6826,(R u65 Z127 65)⟩,⟨(R Z964 u84 84),Z4676,(R Z7587 u94 94),(R Z964 u84 84)⟩,⟨Z1880,(R (R Z5191 u120 120) u126 126),Z1880,Z1880⟩,⟨(R u127 Z2846 127),(R Z5988 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z3973 u12 12),(R Z6980 u54 54),(R u15 Z320 15)⟩,⟨Z1282,(R Z4872 u102 102),(R Z7729 u94 94),Z1282⟩,⟨(R u106 Z2179 106),(R Z5303 u84 84),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3087,(R (R Z6192 u82 82) u94 94),Z3087,Z3087⟩⟩,⟨⟨(R u106 Z505 106),Z4152,Z7171,(R u106 Z505 106)⟩,⟨Z1421,(R Z4989 u12 12),Z1421,Z1421⟩,⟨Z2362,(R Z5583 u126 126),Z2362,Z2362⟩,⟨(R u63 Z3267 63),Z6480,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4440,(R (R Z7286 u82 82) u108 108),(R Z720 u94 94)⟩,⟨(R Z1655 u94 94),(R Z5069 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2570 113),Z5784,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3528,(R Z6677 u108 108),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z6719,(R u1 Z9 1)⟩,⟨(R u79 Z748 79),Z4508,Z7340,(R u79 Z748 79)⟩,⟨Z1770,Z5127,Z1770,Z1770⟩,⟨Z2658,(R (R (R Z5815 u102 102) u120 120) u126 126),Z2658,Z2658⟩⟩,⟨⟨Z185,Z3765,(R Z6872 u54 54),Z185⟩,⟨Z1063,(R Z4737 u12 12),(R Z7640 u94 94),Z1063⟩,⟨(R (R Z1950 u40 40) u54 54),(R Z5243 u84 84),(R (R Z1950 u40 40) u54 54),(R (R Z1950 u40 40) u54 54)⟩,⟨(R u113 Z2946 113),Z6044,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4028,(R Z7032 u54 54),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1304,(R (R Z4920 u12 12) u126 126),(R (R Z7789 u54 54) u108 108),Z1304⟩,⟨Z2230,(R Z5512 u102 102),Z2230,Z2230⟩,⟨(R Z3123 u108 108),Z6244,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z605,(R Z4214 u84 84),(R Z7217 u82 82),Z605⟩,⟨Z1490,(R Z5013 u12 12),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5679 u102 102) u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3351,Z6539,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R Z6752 u82 82),(R u65 Z34 65)⟩,⟨(R u79 Z787 79),(R Z4550 u126 126),(R (R Z7390 u54 54) u108 108),(R u79 Z787 79)⟩,⟨Z1815,Z5149,Z1815,Z1815⟩,⟨(R (R Z2698 u84 84) u120 120),(R Z5859 u126 126),(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R (R Z6906 u82 82) u94 94),(R u65 Z237 65)⟩,⟨Z1129,Z4764,(R Z7679 u108 108),Z1129⟩,⟨(R u104 Z2074 104),(R Z5264 u84 84),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R Z2990 u42 42),(R Z6104 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4072 u12 12),(R Z7080 u54 54),(R u65 Z440 65)⟩,⟨Z1343,(R (R Z4957 u12 12) u102 102),(R Z7840 u54 54),Z1343⟩,⟨(R (R Z2268 u12 12) u42 42),Z5545,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R Z3198 u54 54),Z6312,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z646 79),Z4332,(R (R Z7236 u54 54) u82 82),(R u79 Z646 79)⟩,⟨(R u22 Z1508 22),(R (R Z5033 u12 12) u120 120),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2518 49),Z5739,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3413,(R Z6584 u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3688,(R Z6782 u94 94),(R u65 Z68 65)⟩,⟨(R u22 Z877 22),(R (R Z4612 u102 102) u120 120),(R (R Z7481 u54 54) u108 108),(R u22 Z877 22)⟩,⟨Z1848,Z5170,Z1848,Z1848⟩,⟨(R (R (R Z2800 u102 102) u120 120) u126 126),Z5956,(R (R (R Z2800 u102 102) u120 120) u126 126),(R (R (R Z2800 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z295 u102 102),Z3875,Z6940,(R Z295 u102 102)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R Z4823 u120 120),(R Z7702 u94 94),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨(R u106 Z2112 106),(R (R (R Z5282 u84 84) u102 102) u120 120),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3056 127),(R Z6151 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u106 Z489 106),(R (R Z4120 u12 12) u126 126),(R (R Z7126 u54 54) u94 94),(R u106 Z489 106)⟩,⟨Z1393,(R Z4975 u12 12),Z1393,Z1393⟩,⟨Z2342,(R Z5563 u120 120),Z2342,Z2342⟩,⟨(R u127 Z3251 127),(R Z6444 u54 54),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4400,(R Z7257 u82 82),Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5055 u12 12) u120 120) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2537 113),(R Z5765 u120 120),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3493,(R Z6655 u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3732,(R Z6830 u94 94),Z139⟩,⟨Z969,(R Z4692 u126 126),(R Z7600 u108 108),Z969⟩,⟨Z1896,(R Z5214 u84 84),Z1896,Z1896⟩,⟨(R u127 Z2852 127),Z5996,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3978,(R Z6988 u94 94),(R u79 Z335 79)⟩,⟨Z1287,Z4877,(R Z7736 u108 108),Z1287⟩,⟨(R (R u106 Z2183 106) u108 108),(R (R Z5307 u84 84) u120 120),(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3093,(R Z6200 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z531 15),(R Z4156 u102 102),(R Z7176 u82 82),(R u15 Z531 15)⟩,⟨Z1427,(R (R Z4993 u12 12) u102 102),Z1427,Z1427⟩,⟨(R Z2369 u42 42),Z5606,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3271 63),Z6492,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4456,(R (R Z7290 u54 54) u82 82),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5092,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2593 u82 82),(R Z5788 u126 126),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3538,(R (R Z6682 u54 54) u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z6726 u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R Z4518 u102 102),(R Z7344 u94 94),(R u79 Z752 79)⟩,⟨Z1788,(R Z5135 u120 120),Z1788,Z1788⟩,⟨Z2665,(R Z5825 u120 120),Z2665,Z2665⟩⟩,⟨⟨(R Z191 u84 84),Z3794,(R Z6877 u108 108),(R Z191 u84 84)⟩,⟨(R Z1070 u86 86),(R Z4741 u12 12),(R Z7647 u108 108),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5247 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2955 113),Z6064,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R Z4038 u120 120),(R Z7040 u82 82),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1308,(R (R Z4925 u12 12) u84 84),(R Z7794 u54 54),Z1308⟩,⟨(R Z2237 u108 108),Z5519,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3137 63),Z6256,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R Z614 u108 108),(R Z4234 u84 84),(R (R Z7222 u82 82) u108 108),(R Z614 u108 108)⟩,⟨(R Z1494 u94 94),(R (R Z5018 u12 12) u120 120),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2475 u40 40),Z5711,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3357,(R Z6551 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3656,(R (R Z6759 u82 82) u108 108),(R u1 Z38 1)⟩,⟨(R u79 Z791 79),Z4568,Z7396,(R u79 Z791 79)⟩,⟨Z1821,(R Z5154 u120 120),Z1821,Z1821⟩,⟨(R u49 Z2717 49),(R Z5865 u126 126),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z247,Z3849,(R (R Z6912 u82 82) u108 108),Z247⟩,⟨(R u88 Z1158 88),(R (R Z4775 u84 84) u102 102),(R Z7685 u54 54),(R u88 Z1158 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R Z5268 u84 84) u102 102),(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u106 Z3005 106),Z6120,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4081 u12 12),(R Z7102 u108 108),(R u65 Z449 65)⟩,⟨Z1366,(R Z4962 u12 12),(R (R Z7846 u54 54) u108 108),Z1366⟩,⟨Z2304,Z5549,Z2304,Z2304⟩,⟨(R Z3203 u54 54),Z6348,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨(R u79 Z657 79),Z4356,(R (R Z7242 u82 82) u94 94),(R u79 Z657 79)⟩,⟨Z1512,(R Z5043 u12 12),Z1512,Z1512⟩,⟨(R u113 Z2525 113),(R Z5750 u120 120),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3451,(R Z6596 u54 54),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,Z6809,(R u1 Z91 1)⟩,⟨Z925,(R (R Z4620 u102 102) u126 126),(R Z7573 u108 108),Z925⟩,⟨(R u104 Z1856 104),(R Z5180 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R (R (R Z2804 u86 86) u102 102) u126 126),(R Z5964 u82 82),(R (R (R Z2804 u86 86) u102 102) u126 126),(R (R (R Z2804 u86 86) u102 102) u126 126)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3879,(R Z6960 u94 94),(R (R Z299 u86 86) u102 102)⟩,⟨Z1238,Z4836,(R Z7711 u94 94),Z1238⟩,⟨Z2128,(R Z5288 u84 84),Z2128,Z2128⟩,⟨(R u127 Z3063 127),Z6159,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z497,Z4132,(R Z7150 u54 54),Z497⟩,⟨Z1398,(R Z4980 u12 12),Z1398,Z1398⟩,⟨Z2347,(R Z5574 u120 120),Z2347,Z2347⟩,⟨(R u127 Z3255 127),Z6455,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z704,Z4413,(R (R Z7263 u54 54) u82 82),Z704⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5060 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2543 49),(R Z5776 u120 120),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3500,Z6663,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z154,Z3739,(R (R Z6837 u54 54) u94 94),Z154⟩,⟨Z978,(R Z4708 u126 126),(R Z7618 u108 108),Z978⟩,⟨Z1913,(R Z5225 u84 84),Z1913,Z1913⟩,⟨(R (R (R Z2882 u24 24) u40 40) u54 54),Z6008,(R (R (R Z2882 u24 24) u40 40) u54 54),(R (R (R Z2882 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z344 79),Z3992,Z6992,(R u79 Z344 79)⟩,⟨Z1292,(R Z4906 u12 12),(R Z7757 u54 54),Z1292⟩,⟨(R u106 Z2187 106),(R (R (R Z5311 u84 84) u120 120) u126 126),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z3097,(R Z6212 u82 82),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z545 79),Z4176,(R Z7184 u82 82),(R u79 Z545 79)⟩,⟨Z1436,(R Z5000 u12 12),Z1436,Z1436⟩,⟨Z2378,Z5645,Z2378,Z2378⟩,⟨(R u127 Z3296 127),(R Z6504 u94 94),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4466 u126 126),Z7304,(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5105,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5802 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3553,Z6692,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,Z6735,(R u65 Z25 65)⟩,⟨(R u15 Z760 15),Z4532,(R Z7352 u94 94),(R u15 Z760 15)⟩,⟨Z1797,(R Z5139 u102 102),Z1797,Z1797⟩,⟨Z2670,Z5833,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z201 1),Z3826,Z6882,(R u1 Z201 1)⟩,⟨Z1075,(R Z4746 u12 12),(R Z7655 u108 108),Z1075⟩,⟨(R u104 Z2007 104),(R Z5253 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2969,(R Z6082 u108 108),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z414 1),(R Z4048 u126 126),(R Z7044 u82 82),(R u1 Z414 1)⟩,⟨Z1324,(R (R Z4929 u12 12) u84 84),(R Z7809 u108 108),Z1324⟩,⟨Z2247,(R Z5531 u126 126),Z2247,Z2247⟩,⟨(R u127 Z3163 127),(R Z6275 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R (R Z4250 u84 84) u126 126),(R Z7226 u82 82),Z618⟩,⟨Z1499,(R (R Z5023 u12 12) u102 102),Z1499,Z1499⟩,⟨(R u104 Z2494 104),(R Z5719 u102 102),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3392,Z6560,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R Z6763 u82 82),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4584,(R Z7432 u54 54),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1828,(R Z5159 u102 102),Z1828,Z1828⟩,⟨(R u113 Z2732 113),(R (R Z5870 u120 120) u126 126),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z262,Z3862,(R Z6916 u82 82),Z262⟩,⟨(R u88 Z1165 88),(R Z4782 u84 84),(R Z7691 u94 94),(R u88 Z1165 88)⟩,⟨Z2095,(R Z5273 u84 84),Z2095,Z2095⟩,⟨Z3018,Z6131,Z3018,Z3018⟩⟩,⟨⟨Z459,(R Z4092 u12 12),(R Z7113 u108 108),Z459⟩,⟨Z1375,(R Z4966 u12 12),Z7850,Z1375⟩,⟨Z2326,(R Z5554 u102 102),Z2326,Z2326⟩,⟨(R u63 Z3237 63),Z6412,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,(R Z4366 u126 126),(R (R (R Z7246 u54 54) u82 82) u94 94),Z669⟩,⟨Z1516,(R Z5047 u12 12),Z1516,Z1516⟩,⟨(R u113 Z2529 113),(R Z5755 u102 102),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z6612 u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z6817,(R u65 Z116 65)⟩,⟨Z941,(R Z4640 u120 120),(R (R Z7583 u94 94) u108 108),Z941⟩,⟨Z1871,(R Z5186 u126 126),Z1871,Z1871⟩,⟨(R u63 Z2811 63),Z5979,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3883,Z6976,(R u15 Z308 15)⟩,⟨Z1262,(R Z4865 u120 120),(R (R (R Z7725 u54 54) u94 94) u108 108),Z1262⟩,⟨(R u106 Z2169 106),(R Z5299 u84 84),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3079,Z6168,Z3079,Z3079⟩⟩,⟨⟨(R u106 Z501 106),Z4142,(R Z7166 u108 108),(R u106 Z501 106)⟩,⟨Z1405,(R Z4985 u12 12),Z1405,Z1405⟩,⟨Z2352,Z5579,Z2352,Z2352⟩,⟨(R u127 Z3263 127),Z6472,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z712,Z4422,(R (R Z7281 u54 54) u82 82),Z712⟩,⟨(R Z1630 u24 24),(R (R Z5064 u84 84) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2550 49),(R Z5780 u120 120),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3510,Z6669,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3756,Z6845,(R Z165 u12 12)⟩,⟨Z985,(R Z4720 u126 126),Z7627,Z985⟩,⟨(R Z1922 u102 102),(R Z5230 u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2912,Z6016,Z2912,Z2912⟩⟩,⟨⟨Z354,Z4004,(R Z6999 u54 54),Z354⟩,⟨Z1296,(R Z4911 u12 12),(R Z7762 u108 108),Z1296⟩,⟨Z2192,Z5425,Z2192,Z2192⟩,⟨Z3108,(R Z6219 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z556 79),(R Z4186 u126 126),(R Z7190 u82 82),(R u79 Z556 79)⟩,⟨Z1443,(R Z5004 u12 12),Z1443,Z1443⟩,⟨Z2401,Z5653,Z2401,Z2401⟩,⟨Z3317,(R Z6520 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z739 15),(R Z4478 u102 102),Z7322,(R u15 Z739 15)⟩,⟨(R Z1734 u42 42),Z5110,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2624 113),(R Z5807 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3572,(R Z6704 u54 54),Z3572,Z3572⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3591,(R Z6714 u82 82),(R u1 Z5 1)⟩,⟨(R u79 Z745 79),Z4500,Z7337,(R u79 Z745 79)⟩,⟨(R u106 Z1753 106),Z5116,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2636 113),(R Z5812 u102 102),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z176,Z3762,(R Z6854 u54 54),Z176⟩,⟨Z1023,(R Z4733 u12 12),(R Z7632 u54 54),Z1023⟩,⟨Z1942,(R Z5236 u84 84),Z1942,Z1942⟩,⟨Z2935,Z6032,Z2935,Z2935⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4016 u102 102),(R Z7025 u54 54),(R (R Z379 u24 24) u40 40)⟩,⟨Z1301,(R Z4917 u12 12),(R Z7774 u54 54),Z1301⟩,⟨Z2204,(R Z5487 u126 126),Z2204,Z2204⟩,⟨(R Z3120 u108 108),(R (R Z6228 u54 54) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z599,(R Z4206 u84 84),(R (R Z7200 u54 54) u82 82),Z599⟩,⟨Z1452,(R Z5010 u12 12),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5662 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3326,(R Z6532 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z6748 u82 82),(R u65 Z30 65)⟩,⟨(R u15 Z768 15),Z4540,(R Z7386 u54 54),(R u15 Z768 15)⟩,⟨Z1812,Z5146,Z1812,Z1812⟩,⟨(R (R Z2695 u84 84) u120 120),(R Z5856 u126 126),(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z6901 u82 82),(R u65 Z227 65)⟩,⟨(R (R (R u22 Z1099 22) u24 24) u54 54),(R Z4751 u84 84),(R Z7673 u108 108),(R (R (R u22 Z1099 22) u24 24) u54 54)⟩,⟨(R u104 Z2061 104),(R Z5258 u84 84),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2983,(R Z6096 u54 54),Z2983,Z2983⟩⟩,⟨⟨Z429,(R Z4064 u12 12),(R Z7052 u82 82),Z429⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z4935 u12 12) u84 84),(R Z7833 u108 108),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5540,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3183,(R Z6288 u54 54),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z630 15),Z4326,(R (R Z7233 u82 82) u108 108),(R u15 Z630 15)⟩,⟨(R u22 Z1505 22),(R (R (R Z5028 u12 12) u102 102) u126 126),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2511 49),Z5726,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3403,Z6579,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3682,Z6775,(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4604 u102 102),(R Z7443 u94 94),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1844 u40 40),(R (R Z5164 u102 102) u126 126),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2744 113),Z5930,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z275,Z3871,Z6929,Z275⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120),Z4820,(R Z7697 u94 94),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u120 120)⟩,⟨(R Z2107 u42 42),(R (R Z5279 u84 84) u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3049 127),Z6140,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4108 u12 12),(R (R Z7123 u94 94) u108 108),(R (R Z485 u12 12) u42 42)⟩,⟨Z1389,(R Z4971 u12 12),Z1389,Z1389⟩,⟨Z2338,Z5560,Z2338,Z2338⟩,⟨(R u127 Z3248 127),(R Z6432 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z691,Z4384,(R Z7254 u82 82),Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5052 u12 12),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2534 113),(R (R Z5760 u102 102) u126 126),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3467,(R Z6623 u54 54),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3727,(R Z6827 u54 54),(R u65 Z128 65)⟩,⟨(R Z965 u84 84),Z4680,Z7591,(R Z965 u84 84)⟩,⟨Z1885,(R Z5192 u126 126),Z1885,Z1885⟩,⟨(R u127 Z2847 127),Z5991,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z3974 u12 12),(R Z6983 u94 94),(R u79 Z328 79)⟩,⟨Z1283,(R (R Z4873 u102 102) u120 120),(R (R Z7730 u54 54) u94 94),Z1283⟩,⟨(R u106 Z2180 106),(R (R Z5304 u84 84) u120 120),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3088,(R Z6195 u82 82),Z3088,Z3088⟩⟩,⟨⟨Z506,(R Z4153 u102 102),(R Z7172 u54 54),Z506⟩,⟨Z1423,(R (R Z4990 u12 12) u126 126),Z1423,Z1423⟩,⟨Z2363,(R Z5584 u120 120),Z2363,Z2363⟩,⟨(R u63 Z3268 63),Z6484,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z721 u94 94),Z4448,(R Z7287 u82 82),(R Z721 u94 94)⟩,⟨Z1659,(R (R Z5070 u84 84) u120 120),Z1659,Z1659⟩,⟨(R u113 Z2572 113),(R Z5785 u126 126),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3531,(R Z6679 u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3614,(R Z6720 u94 94),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4510 u126 126),(R Z7341 u54 54),(R u79 Z749 79)⟩,⟨Z1783,Z5128,Z1783,Z1783⟩,⟨Z2659,(R (R Z5816 u102 102) u126 126),Z2659,Z2659⟩⟩,⟨⟨(R Z188 u84 84),Z3767,(R Z6874 u108 108),(R Z188 u84 84)⟩,⟨Z1064,(R Z4738 u12 12),(R (R Z7641 u54 54) u94 94),Z1064⟩,⟨Z1977,(R (R Z5244 u84 84) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6052,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4030,(R Z7034 u54 54),(R u88 Z391 88)⟩,⟨Z1305,(R (R Z4922 u12 12) u84 84),(R Z7790 u108 108),Z1305⟩,⟨Z2231,Z5515,Z2231,Z2231⟩,⟨Z3124,Z6248,Z3124,Z3124⟩⟩,⟨⟨Z608,(R (R Z4218 u84 84) u102 102),(R Z7218 u82 82),Z608⟩,⟨Z1491,(R Z5015 u12 12),Z1491,Z1491⟩,⟨Z2454,(R Z5704 u126 126),Z2454,Z2454⟩,⟨Z3352,Z6540,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R (R Z6753 u82 82) u94 94),Z35⟩,⟨(R u79 Z788 79),(R Z4552 u126 126),Z7392,(R u79 Z788 79)⟩,⟨Z1817,Z5151,Z1817,Z1817⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z5860 u120 120),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z238 65),Z3843,(R Z6907 u82 82),(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R Z4770 u84 84),(R (R Z7680 u54 54) u108 108),(R Z1153 u24 24)⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R Z5265 u84 84) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120),(R (R u104 (R Z2077 u102 102) 104) u120 120)⟩,⟨(R Z2991 u42 42),Z6107,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4076 u12 12),(R Z7096 u94 94),(R u65 Z441 65)⟩,⟨Z1356,(R Z4958 u12 12),(R Z7843 u108 108),Z1356⟩,⟨Z2295,Z5546,Z2295,Z2295⟩,⟨(R Z3199 u54 54),Z6316,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4336 u102 102),(R Z7237 u82 82),(R u79 Z647 79)⟩,⟨(R u22 Z1509 22),(R Z5034 u12 12),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2520 49),(R Z5740 u120 120),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3417,Z6588,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3697,Z6790,(R u65 Z70 65)⟩,⟨Z888,(R Z4614 u102 102),(R Z7484 u54 54),Z888⟩,⟨(R u104 Z1850 104),(R Z5171 u126 126),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R (R Z2801 u86 86) u120 120) u126 126),Z5959,(R (R (R Z2801 u86 86) u120 120) u126 126),(R (R (R Z2801 u86 86) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3876,(R Z6941 u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120),Z4824,(R (R Z7703 u54 54) u94 94),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u120 120)⟩,⟨(R u106 Z2113 106),(R (R Z5283 u84 84) u102 102),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3057 127),(R Z6152 u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u106 Z492 106),(R Z4122 u84 84),(R Z7127 u94 94),(R u106 Z492 106)⟩,⟨Z1394,(R (R Z4976 u12 12) u120 120),Z1394,Z1394⟩,⟨Z2343,Z5564,Z2343,Z2343⟩,⟨(R u127 Z3252 127),Z6448,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z696,Z4404,(R Z7259 u82 82),Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5056 u12 12) u126 126),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2538 113),Z5766,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3495,(R Z6656 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3733,(R (R Z6834 u94 94) u108 108),Z141⟩,⟨Z972,Z4696,Z7602,Z972⟩,⟨Z1897,(R Z5220 u84 84),Z1897,Z1897⟩,⟨(R Z2855 u120 120),Z5999,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u79 Z340 79),Z3980,(R Z6989 u94 94),(R u79 Z340 79)⟩,⟨Z1288,Z4889,Z7738,Z1288⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z5308 u84 84),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3094,(R Z6203 u82 82),Z3094,Z3094⟩⟩,⟨⟨(R u79 Z539 79),Z4160,(R (R Z7177 u82 82) u94 94),(R u79 Z539 79)⟩,⟨Z1430,(R Z4996 u12 12),Z1430,Z1430⟩,⟨(R Z2370 u42 42),(R Z5608 u102 102),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3272 63),(R Z6495 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4458 u120 120),(R Z7291 u82 82),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5093 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z5790 u102 102),Z2594,Z2594⟩,⟨Z3539,(R (R Z6683 u54 54) u108 108),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3618,Z6728,(R u65 Z22 65)⟩,⟨(R u79 Z753 79),(R Z4520 u102 102),(R Z7349 u94 94),(R u79 Z753 79)⟩,⟨Z1789,Z5136,Z1789,Z1789⟩,⟨Z2666,Z5826,Z2666,Z2666⟩⟩,⟨⟨(R Z192 u84 84),Z3797,Z6878,(R Z192 u84 84)⟩,⟨(R Z1071 u86 86),(R (R Z4742 u12 12) u102 102),Z7648,(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5248 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2956 113),Z6068,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4040 u120 120),(R Z7041 u82 82),(R u104 (R u88 Z398 88) 104)⟩,⟨Z1311,(R (R Z4926 u12 12) u84 84),Z7795,Z1311⟩,⟨(R Z2238 u108 108),Z5521,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3140 63),Z6260,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z615 u108 108),(R Z4238 u84 84),(R Z7223 u82 82),(R Z615 u108 108)⟩,⟨(R Z1495 u94 94),(R Z5019 u12 12),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2477,(R Z5714 u120 120),Z2477,Z2477⟩,⟨Z3359,(R Z6552 u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R Z6760 u82 82),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),Z4572,(R Z7397 u54 54),(R u79 Z792 79)⟩,⟨Z1822,Z5155,Z1822,Z1822⟩,⟨(R u49 Z2719 49),(R (R Z5867 u120 120) u126 126),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z249,Z3854,(R Z6913 u82 82),Z249⟩,⟨(R u88 Z1159 88),(R Z4778 u84 84),Z7686,(R u88 Z1159 88)⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5269 u84 84),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R u106 Z3007 106),Z6123,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4084 u12 12),Z7104,(R u65 Z450 65)⟩,⟨Z1369,(R (R Z4963 u12 12) u120 120),(R Z7847 u108 108),Z1369⟩,⟨Z2317,(R Z5550 u126 126),Z2317,Z2317⟩,⟨(R u63 Z3233 63),Z6404,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4358 u120 120),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u79 Z658 79)⟩,⟨Z1513,(R (R Z5044 u12 12) u120 120),Z1513,Z1513⟩,⟨(R u113 Z2526 113),(R (R Z5751 u120 120) u126 126),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3452,Z6600,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R Z6813 u108 108),(R u1 Z92 1)⟩,⟨Z926,Z4628,Z7577,Z926⟩,⟨(R u104 Z1857 104),(R Z5182 u126 126),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),Z5967,(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2805 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z300,Z3880,(R Z6969 u54 54),Z300⟩,⟨Z1254,(R Z4850 u102 102),(R (R Z7721 u54 54) u94 94),Z1254⟩,⟨Z2135,(R Z5290 u84 84),Z2135,Z2135⟩,⟨Z3068,Z6160,Z3068,Z3068⟩⟩,⟨⟨(R u106 Z498 106),Z4136,(R Z7163 u108 108),(R u106 Z498 106)⟩,⟨Z1399,(R Z4981 u12 12),Z1399,Z1399⟩,⟨Z2348,Z5575,Z2348,Z2348⟩,⟨(R u127 Z3257 127),Z6456,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z706,Z4415,(R Z7264 u82 82),Z706⟩,⟨Z1606,(R Z5061 u84 84),Z1606,Z1606⟩,⟨(R u49 Z2544 49),Z5777,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3505,Z6664,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z160,Z3742,(R Z6838 u94 94),Z160⟩,⟨Z979,(R Z4710 u120 120),Z7622,Z979⟩,⟨(R Z1918 u102 102),(R (R Z5226 u84 84) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R (R Z2883 u24 24) u40 40) u54 54),(R Z6011 u108 108),(R (R (R Z2883 u24 24) u40 40) u54 54),(R (R (R Z2883 u24 24) u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z346 79),Z3996,Z6995,(R u79 Z346 79)⟩,⟨Z1293,(R Z4907 u12 12),(R Z7759 u108 108),Z1293⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z5312 u84 84) u126 126),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3099,(R (R Z6214 u82 82) u108 108),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z550 79),(R Z4178 u120 120),(R Z7185 u82 82),(R u79 Z550 79)⟩,⟨Z1439,(R (R Z5001 u12 12) u126 126),Z1439,Z1439⟩,⟨(R u106 Z2381 106),(R Z5649 u126 126),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3297 127),(R Z6512 u94 94),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4468 u126 126),(R Z7305 u54 54),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5106 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2621 113),(R Z5803 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3560,(R Z6695 u54 54),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z6737 u94 94),(R u65 Z26 65)⟩,⟨(R u15 Z761 15),Z4534,(R Z7360 u54 54),(R u15 Z761 15)⟩,⟨Z1799,Z5140,Z1799,Z1799⟩,⟨Z2671,(R Z5834 u126 126),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z213 1),Z3827,(R Z6883 u54 54),(R u1 Z213 1)⟩,⟨(R u22 Z1081 22),(R Z4747 u12 12),(R Z7658 u54 54),(R u22 Z1081 22)⟩,⟨(R u104 Z2009 104),(R Z5254 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2972,(R Z6084 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R u1 Z415 1),(R Z4049 u12 12),(R Z7047 u82 82),(R u1 Z415 1)⟩,⟨Z1330,(R (R Z4931 u12 12) u84 84),(R (R Z7810 u54 54) u108 108),Z1330⟩,⟨Z2248,Z5532,Z2248,Z2248⟩,⟨(R u127 Z3164 127),(R Z6276 u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z4252 u84 84) u126 126),(R (R Z7227 u82 82) u94 94),(R u15 Z619 15)⟩,⟨Z1501,(R (R Z5024 u12 12) u102 102),Z1501,Z1501⟩,⟨(R u104 Z2495 104),(R Z5721 u102 102),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3393,(R Z6563 u54 54),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,Z6764,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4588 u126 126),(R (R Z7439 u94 94) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1832,(R Z5160 u102 102),Z1832,Z1832⟩,⟨(R u113 Z2733 113),(R Z5871 u126 126),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u22 Z263 22),Z3863,Z6917,(R u22 Z263 22)⟩,⟨Z1168,(R (R Z4783 u84 84) u126 126),(R (R Z7692 u94 94) u108 108),Z1168⟩,⟨Z2096,(R (R Z5274 u84 84) u120 120),Z2096,Z2096⟩,⟨(R u63 Z3024 63),Z6132,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z4098 u12 12),(R Z7116 u54 54),(R (R Z481 u12 12) u42 42)⟩,⟨Z1376,(R Z4967 u12 12),(R Z7851 u54 54),Z1376⟩,⟨Z2327,(R Z5555 u102 102),Z2327,Z2327⟩,⟨(R u63 Z3238 63),Z6416,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,(R Z4368 u126 126),(R (R Z7247 u82 82) u94 94),Z671⟩,⟨(R u22 Z1517 22),(R (R Z5048 u12 12) u120 120),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2530 113),(R Z5756 u102 102),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,Z6615,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,(R Z6818 u94 94),(R u65 Z117 65)⟩,⟨Z960,Z4644,(R Z7584 u94 94),Z960⟩,⟨Z1873,Z5188,Z1873,Z1873⟩,⟨(R u63 Z2814 63),Z5980,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3884,(R Z6977 u108 108),(R u15 Z309 15)⟩,⟨Z1264,(R Z4868 u102 102),(R (R Z7726 u94 94) u108 108),Z1264⟩,⟨(R u106 Z2170 106),(R (R Z5300 u84 84) u120 120),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3083,(R Z6172 u82 82),Z3083,Z3083⟩⟩,⟨⟨Z502,Z4144,Z7167,Z502⟩,⟨Z1407,(R Z4986 u12 12),Z1407,Z1407⟩,⟨Z2356,(R Z5580 u126 126),Z2356,Z2356⟩,⟨Z3264,(R Z6474 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z715,Z4428,(R (R Z7283 u82 82) u108 108),Z715⟩,⟨(R Z1631 u24 24),(R Z5065 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2551 49),Z5781,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3515,Z6672,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3758,(R Z6846 u54 54),(R Z166 u12 12)⟩,⟨Z986,(R Z4724 u120 120),(R Z7628 u54 54),Z986⟩,⟨Z1923,(R Z5231 u84 84),Z1923,Z1923⟩,⟨(R u49 Z2920 49),Z6019,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z375 u40 40),Z4006,Z7003,(R Z375 u40 40)⟩,⟨Z1297,(R (R Z4912 u12 12) u102 102),(R Z7764 u54 54),Z1297⟩,⟨Z2193,Z5427,Z2193,Z2193⟩,⟨Z3110,(R Z6220 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z557 79),(R Z4188 u126 126),(R (R Z7191 u82 82) u94 94),(R u79 Z557 79)⟩,⟨(R Z1444 u84 84),(R Z5006 u12 12),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5654 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3318,(R Z6523 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z741 15),(R Z4480 u102 102),(R Z7330 u54 54),(R u15 Z741 15)⟩,⟨Z1735,Z5111,Z1735,Z1735⟩,⟨(R u113 Z2632 113),(R (R Z5808 u102 102) u120 120),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,Z6708,Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3593,Z6715,(R u1 Z7 1)⟩,⟨(R u79 Z746 79),(R Z4502 u120 120),(R Z7338 u108 108),(R u79 Z746 79)⟩,⟨(R Z1761 u102 102),(R Z5118 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2645,(R (R Z5813 u102 102) u126 126),Z2645,Z2645⟩⟩,⟨⟨Z178,Z3763,Z6855,Z178⟩,⟨(R u22 Z1025 22),(R (R Z4734 u12 12) u84 84),(R (R Z7638 u94 94) u108 108),(R u22 Z1025 22)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5237 u84 84),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨(R u113 Z2940 113),(R Z6036 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4018,(R Z7028 u108 108),(R u88 Z382 88)⟩,⟨Z1302,(R (R Z4918 u12 12) u120 120),(R Z7785 u54 54),Z1302⟩,⟨Z2214,Z5510,Z2214,Z2214⟩,⟨(R Z3121 u108 108),(R Z6232 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z602,(R Z4210 u84 84),(R Z7215 u82 82),Z602⟩,⟨Z1470,(R (R Z5011 u12 12) u126 126),Z1470,Z1470⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5663 u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3327,Z6535,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z6749 u82 82),(R u65 Z31 65)⟩,⟨(R u79 Z785 79),(R Z4544 u120 120),(R Z7388 u108 108),(R u79 Z785 79)⟩,⟨Z1813,(R Z5147 u126 126),Z1813,Z1813⟩,⟨(R (R Z2696 u84 84) u120 120),(R Z5857 u120 120),(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),Z3832,(R Z6904 u82 82),(R u65 Z232 65)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u54 54),Z4754,(R Z7676 u54 54),(R (R (R u22 Z1100 22) u24 24) u54 54)⟩,⟨(R u104 Z2063 104),(R (R Z5259 u84 84) u102 102),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2986 u42 42),Z6100,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4066 u12 12),Z7055,(R u65 Z434 65)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R (R Z4936 u12 12) u84 84) u126 126),(R Z7834 u108 108),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5541 u126 126),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3184,Z6292,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z634 15),Z4328,(R Z7234 u82 82),(R u15 Z634 15)⟩,⟨Z1506,(R Z5030 u12 12),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z5728,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3410,Z6580,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,Z6776,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4608 u102 102),(R Z7451 u54 54),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1845 104),Z5166,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2745 113),(R Z5934 u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z284,Z3873,(R Z6930 u54 54),Z284⟩,⟨(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120),Z4821,(R (R Z7700 u94 94) u108 108),(R (R u88 (R (R Z1231 u84 84) u86 86) 88) u120 120)⟩,⟨(R Z2108 u42 42),(R (R Z5280 u84 84) u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3050 127),Z6147,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z486,(R (R Z4112 u12 12) u120 120),(R Z7124 u94 94),Z486⟩,⟨Z1390,(R Z4973 u12 12),Z1390,Z1390⟩,⟨Z2339,Z5561,Z2339,Z2339⟩,⟨(R u127 Z3249 127),Z6436,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,(R Z4388 u102 102),(R (R Z7255 u54 54) u82 82),Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5053 u12 12) u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2535 113),Z5762,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3488,(R Z6624 u54 54),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3729,Z6828,(R u65 Z129 65)⟩,⟨(R Z966 u84 84),(R Z4684 u120 120),(R Z7595 u54 54),(R Z966 u84 84)⟩,⟨Z1886,(R Z5208 u84 84),Z1886,Z1886⟩,⟨(R u127 Z2849 127),Z5992,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z3975 u12 12),(R Z6986 u94 94),(R u79 Z331 79)⟩,⟨Z1285,(R Z4874 u102 102),(R Z7731 u94 94),Z1285⟩,⟨(R u106 Z2181 106),(R Z5305 u84 84),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3091,(R Z6196 u82 82),Z3091,Z3091⟩⟩,⟨⟨Z512,(R Z4154 u102 102),(R Z7173 u82 82),Z512⟩,⟨Z1424,(R Z4991 u12 12),Z1424,Z1424⟩,⟨Z2364,(R (R Z5585 u120 120) u126 126),Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R Z6487 u54 54),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z722 u94 94),Z4450,(R (R Z7288 u54 54) u82 82),(R Z722 u94 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5071 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2573 113),(R Z5786 u120 120),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3534,(R Z6680 u108 108),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3615,Z6721,(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4512 u126 126),Z7342,(R u79 Z750 79)⟩,⟨Z1786,(R Z5129 u102 102),Z1786,Z1786⟩,⟨Z2660,Z5823,Z2660,Z2660⟩⟩,⟨⟨Z189,Z3773,(R Z6875 u108 108),Z189⟩,⟨Z1065,(R Z4739 u12 12),(R Z7642 u94 94),Z1065⟩,⟨Z1989,(R Z5245 u84 84),Z1989,Z1989⟩,⟨(R u113 Z2952 113),Z6056,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z392 104),Z4032,(R Z7036 u54 54),(R u104 Z392 104)⟩,⟨Z1306,(R (R Z4923 u12 12) u84 84),Z7791,Z1306⟩,⟨Z2235,Z5517,Z2235,Z2235⟩,⟨(R u63 Z3127 63),(R Z6252 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z612,(R (R Z4220 u84 84) u102 102),(R Z7219 u82 82),Z612⟩,⟨Z1492,(R Z5016 u12 12),Z1492,Z1492⟩,⟨Z2466,(R Z5707 u126 126),Z2466,Z2466⟩,⟨Z3353,Z6547,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,(R Z6754 u82 82),(R u1 Z36 1)⟩,⟨(R u79 Z789 79),(R Z4556 u102 102),(R Z7393 u54 54),(R u79 Z789 79)⟩,⟨Z1818,Z5152,Z1818,Z1818⟩,⟨Z2700,(R (R Z5861 u120 120) u126 126),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z239 65),Z3847,(R Z6908 u82 82),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),(R Z4771 u84 84),(R Z7681 u108 108),(R Z1154 u24 24)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5266 u84 84),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u106 Z2994 106),Z6108,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u12 12),Z7098,(R u65 Z446 65)⟩,⟨Z1363,(R Z4960 u12 12),(R (R Z7844 u54 54) u108 108),Z1363⟩,⟨Z2300,Z5547,Z2300,Z2300⟩,⟨Z3200,(R Z6330 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z648 79),Z4348,(R (R Z7238 u82 82) u94 94),(R u79 Z648 79)⟩,⟨Z1510,(R (R Z5035 u12 12) u126 126),Z1510,Z1510⟩,⟨(R u49 Z2522 49),(R Z5744 u120 120),(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3418,Z6592,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3699,(R Z6791 u54 54),(R Z87 u82 82)⟩,⟨Z917,(R Z4616 u102 102),(R Z7486 u54 54),Z917⟩,⟨(R u104 Z1851 104),Z5178,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),Z5960,(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3877,Z6942,(R (R Z297 u86 86) u102 102)⟩,⟨Z1235,(R Z4825 u126 126),(R Z7706 u94 94),Z1235⟩,⟨(R u106 Z2115 106),(R (R (R Z5284 u84 84) u102 102) u126 126),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3061 127),Z6155,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u106 Z495 106),(R Z4124 u84 84),(R Z7135 u54 54),(R u106 Z495 106)⟩,⟨Z1395,(R Z4977 u12 12),Z1395,Z1395⟩,⟨Z2344,Z5572,Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R Z6451 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,Z4408,(R (R Z7260 u82 82) u108 108),Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5058 u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2540 113),Z5774,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,Z6659,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z147,Z3735,(R Z6835 u94 94),Z147⟩,⟨Z973,(R Z4700 u120 120),Z7604,Z973⟩,⟨Z1911,(R Z5222 u84 84),Z1911,Z1911⟩,⟨(R (R Z2880 u40 40) u54 54),Z6000,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R u79 Z341 79),(R Z3984 u84 84),(R (R Z6990 u54 54) u94 94),(R u79 Z341 79)⟩,⟨Z1289,Z4890,(R Z7739 u54 54),Z1289⟩,⟨(R (R u106 Z2185 106) u108 108),(R (R Z5309 u84 84) u126 126),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3095,(R Z6204 u82 82),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z543 79),Z4168,(R Z7178 u82 82),(R u79 Z543 79)⟩,⟨Z1432,(R Z4998 u12 12),Z1432,Z1432⟩,⟨(R Z2373 u42 42),Z5613,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3273 63),(R Z6496 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4460 u120 120),(R (R Z7292 u54 54) u82 82),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5103,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),(R Z5791 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,(R (R Z6684 u54 54) u108 108),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3619,(R Z6729 u54 54),(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4522,(R Z7350 u94 94),(R u79 Z755 79)⟩,⟨Z1791,(R Z5137 u126 126),Z1791,Z1791⟩,⟨Z2667,Z5828,Z2667,Z2667⟩⟩,⟨⟨(R Z193 u84 84),Z3799,(R Z6879 u54 54),(R Z193 u84 84)⟩,⟨(R Z1072 u86 86),(R Z4743 u12 12),Z7649,(R Z1072 u86 86)⟩,⟨(R u104 Z2004 104),(R (R Z5249 u84 84) u102 102),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),Z6072,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4044,(R (R Z7042 u82 82) u94 94),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1317,(R (R Z4927 u12 12) u84 84),(R Z7796 u54 54),Z1317⟩,⟨(R Z2240 u108 108),Z5528,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3149,Z6264,Z3149,Z3149⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4242 u84 84) u120 120),(R Z7224 u82 82),(R Z616 u108 108)⟩,⟨(R Z1496 u94 94),(R (R Z5020 u12 12) u126 126),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2478 u40 40),Z5715,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3375,Z6556,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R Z6761 u82 82),(R u1 Z40 1)⟩,⟨(R u79 Z793 79),Z4576,(R Z7429 u108 108),(R u79 Z793 79)⟩,⟨Z1826,(R Z5156 u126 126),Z1826,Z1826⟩,⟨(R u113 Z2727 113),(R Z5868 u126 126),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z256,Z3860,(R Z6914 u82 82),Z256⟩,⟨(R u88 Z1161 88),(R Z4780 u84 84),(R Z7687 u54 54),(R u88 Z1161 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u120 120),(R Z5271 u84 84),(R (R u104 (R Z2082 u102 102) 104) u120 120),(R (R u104 (R Z2082 u102 102) 104) u120 120)⟩,⟨(R u106 Z3011 106),Z6124,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4086 u12 12) u102 102),Z7106,(R u65 Z452 65)⟩,⟨Z1370,(R Z4964 u12 12),(R (R Z7848 u54 54) u108 108),Z1370⟩,⟨Z2318,(R Z5551 u102 102),Z2318,Z2318⟩,⟨(R u63 Z3234 63),(R Z6408 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4362,(R (R Z7244 u82 82) u94 94),(R u79 Z659 79)⟩,⟨(R u22 Z1514 22),(R Z5045 u12 12),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2527 113),(R Z5752 u126 126),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,Z6608,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3706,Z6815,(R u1 Z104 1)⟩,⟨Z939,Z4634,(R Z7578 u94 94),Z939⟩,⟨(R u104 Z1863 104),Z5183,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨Z2806,Z5968,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),Z3881,Z6972,(R u15 Z302 15)⟩,⟨Z1259,(R Z4859 u102 102),(R (R Z7723 u94 94) u108 108),Z1259⟩,⟨(R u106 Z2167 106),(R (R Z5291 u84 84) u126 126),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3071,(R Z6163 u54 54),Z3071,Z3071⟩⟩,⟨⟨Z499,Z4138,(R Z7164 u108 108),Z499⟩,⟨Z1401,(R (R Z4982 u12 12) u102 102),Z1401,Z1401⟩,⟨Z2350,Z5577,Z2350,Z2350⟩,⟨(R u127 Z3258 127),Z6460,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R Z4418 u126 126),(R Z7266 u82 82),Z708⟩,⟨(R Z1628 u24 24),(R Z5062 u84 84),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2545 49),(R Z5778 u126 126),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3506,(R Z6667 u54 54),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3745,Z6839,(R Z163 u12 12)⟩,⟨Z980,(R Z4712 u120 120),(R Z7623 u108 108),Z980⟩,⟨(R Z1919 u102 102),(R Z5227 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6012 u108 108),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z349,Z4000,(R Z6996 u108 108),Z349⟩,⟨Z1294,(R Z4909 u12 12),(R Z7760 u108 108),Z1294⟩,⟨Z2189,Z5421,Z2189,Z2189⟩,⟨Z3101,(R (R Z6215 u82 82) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z551 79),(R Z4180 u120 120),(R (R Z7186 u54 54) u82 82),(R u79 Z551 79)⟩,⟨(R Z1441 u84 84),(R Z5002 u12 12),(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u106 Z2387 106),(R Z5650 u120 120),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3300 127),(R (R Z6514 u94 94) u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4470,Z7320,(R u15 Z732 15)⟩,⟨Z1712,Z5107,Z1712,Z1712⟩,⟨(R u113 Z2622 113),(R (R Z5804 u102 102) u120 120),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3561,Z6700,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z6738,(R u65 Z27 65)⟩,⟨(R u15 Z762 15),Z4536,Z7361,(R u15 Z762 15)⟩,⟨Z1800,Z5142,Z1800,Z1800⟩,⟨Z2681,Z5853,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z221 65),Z3828,(R Z6884 u82 82),(R u65 Z221 65)⟩,⟨(R u22 Z1082 22),(R (R Z4748 u12 12) u120 120),(R Z7662 u108 108),(R u22 Z1082 22)⟩,⟨(R u104 Z2010 104),(R (R Z5255 u84 84) u120 120),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2976,Z6088,Z2976,Z2976⟩⟩,⟨⟨(R u1 Z421 1),(R Z4052 u12 12),(R (R Z7048 u82 82) u108 108),(R u1 Z421 1)⟩,⟨(R (R Z1335 u82 82) u94 94),(R (R Z4932 u12 12) u84 84),(R Z7813 u54 54),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2250,(R Z5533 u102 102),Z2250,Z2250⟩,⟨(R u127 Z3165 127),Z6280,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4314,(R Z7228 u82 82),(R u15 Z620 15)⟩,⟨(R u22 Z1502 22),(R (R Z5025 u12 12) u102 102),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R Z2503 u108 108),(R (R Z5722 u102 102) u120 120),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3395,(R Z6564 u54 54),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,Z6767,(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4590 u102 102),(R Z7440 u94 94),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1833,(R Z5161 u102 102),Z1833,Z1833⟩,⟨(R u113 Z2738 113),(R (R Z5872 u120 120) u126 126),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u22 Z266 22),Z3864,Z6920,(R u22 Z266 22)⟩,⟨Z1171,Z4816,(R Z7694 u94 94),Z1171⟩,⟨Z2102,(R Z5275 u84 84),Z2102,Z2102⟩,⟨(R u63 Z3025 63),Z6135,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4100 u12 12),Z7117,(R (R Z482 u12 12) u42 42)⟩,⟨Z1381,(R Z4968 u12 12),(R Z7852 u54 54),Z1381⟩,⟨Z2328,(R (R Z5556 u102 102) u120 120),Z2328,Z2328⟩,⟨(R u63 Z3241 63),Z6420,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z679,Z4372,(R Z7248 u82 82),Z679⟩,⟨(R u22 Z1518 22),(R Z5049 u12 12),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2531 113),(R Z5757 u102 102),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,Z6616,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3721,Z6819,(R u65 Z118 65)⟩,⟨Z961,(R Z4646 u126 126),(R Z7585 u94 94),Z961⟩,⟨Z1875,(R Z5189 u126 126),Z1875,Z1875⟩,⟨(R u63 Z2815 63),Z5983,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,Z6978,(R u15 Z315 15)⟩,⟨Z1265,(R Z4870 u102 102),(R Z7727 u94 94),Z1265⟩,⟨(R u106 Z2171 106),(R Z5301 u84 84),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3085,(R Z6184 u82 82),Z3085,Z3085⟩⟩,⟨⟨(R u106 Z503 106),Z4146,(R Z7168 u54 54),(R u106 Z503 106)⟩,⟨Z1409,(R Z4987 u12 12),Z1409,Z1409⟩,⟨Z2357,(R Z5581 u120 120),Z2357,Z2357⟩,⟨(R u63 Z3265 63),(R Z6475 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4434 u102 102),(R (R Z7284 u82 82) u108 108),(R Z718 u94 94)⟩,⟨(R u88 Z1649 88),(R Z5067 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2568 113),(R Z5782 u126 126),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3517,(R Z6675 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3759,Z6847,(R Z167 u12 12)⟩,⟨Z990,(R (R Z4726 u120 120) u126 126),Z7629,Z990⟩,⟨Z1929,(R (R Z5232 u84 84) u120 120),Z1929,Z1929⟩,⟨(R u49 Z2921 49),Z6020,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4008,Z7006,(R (R Z376 u24 24) u40 40)⟩,⟨Z1298,(R Z4913 u12 12),(R Z7766 u54 54),Z1298⟩,⟨Z2197,Z5429,Z2197,Z2197⟩,⟨Z3112,(R Z6223 u82 82),Z3112,Z3112⟩⟩,⟨⟨Z562,(R Z4194 u84 84),(R (R Z7197 u82 82) u108 108),Z562⟩,⟨(R Z1445 u84 84),(R Z5007 u12 12),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5659,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3320,(R Z6524 u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z742 79),Z4484,(R Z7332 u94 94),(R u79 Z742 79)⟩,⟨(R Z1736 u42 42),(R Z5112 u120 120),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2633 113),(R Z5809 u102 102),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R Z6711 u54 54),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3595,Z6716,(R u1 Z8 1)⟩,⟨(R u79 Z747 79),(R Z4504 u120 120),Z7339,(R u79 Z747 79)⟩,⟨Z1765,Z5125,Z1765,Z1765⟩,⟨Z2647,(R (R Z5814 u102 102) u120 120),Z2647,Z2647⟩⟩,⟨⟨Z182,Z3764,(R Z6861 u54 54),Z182⟩,⟨Z1049,(R Z4736 u12 12),(R Z7639 u94 94),Z1049⟩,⟨(R (R Z1948 u40 40) u54 54),(R Z5241 u84 84),(R (R Z1948 u40 40) u54 54),(R (R Z1948 u40 40) u54 54)⟩,⟨(R u113 Z2943 113),Z6040,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 Z383 104),Z4020,(R (R Z7029 u54 54) u108 108),(R u104 Z383 104)⟩,⟨Z1303,(R Z4919 u12 12),(R Z7788 u108 108),Z1303⟩,⟨Z2215,Z5511,Z2215,Z2215⟩,⟨(R Z3122 u108 108),Z6236,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z603,(R Z4212 u84 84),(R (R Z7216 u82 82) u94 94),Z603⟩,⟨Z1471,(R (R Z5012 u12 12) u102 102),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5669 u120 120),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3328,Z6536,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z6751 u82 82),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),Z4548,(R Z7389 u108 108),(R u79 Z786 79)⟩,⟨Z1814,(R Z5148 u102 102),Z1814,Z1814⟩,⟨(R Z2697 u84 84),Z5858,(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,(R Z6905 u82 82),(R u65 Z233 65)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u54 54),(R Z4759 u102 102),(R Z7678 u108 108),(R (R (R u22 Z1102 22) u24 24) u54 54)⟩,⟨(R u104 Z2065 104),(R Z5262 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z2989 u42 42),(R Z6103 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4068 u12 12),(R Z7057 u94 94),(R u65 Z437 65)⟩,⟨Z1341,(R Z4952 u12 12),(R (R Z7835 u54 54) u108 108),Z1341⟩,⟨(R (R Z2266 u12 12) u42 42),(R Z5542 u102 102),(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨Z3196,Z6311,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z645 79),Z4330,(R Z7235 u82 82),(R u79 Z645 79)⟩,⟨Z1507,(R Z5032 u12 12),Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z5738,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3412,(R Z6583 u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3686,(R Z6777 u54 54),(R u65 Z66 65)⟩,⟨(R u22 Z875 22),(R (R Z4610 u102 102) u120 120),(R Z7459 u54 54),(R u22 Z875 22)⟩,⟨Z1847,Z5168,Z1847,Z1847⟩,⟨Z2750,Z5950,Z2750,Z2750⟩⟩,⟨⟨(R Z294 u86 86),Z3874,Z6937,(R Z294 u86 86)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u120 120),Z4822,(R Z7701 u94 94),(R (R u88 (R Z1232 u86 86) 88) u120 120)⟩,⟨(R u106 Z2110 106),(R (R Z5281 u84 84) u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3051 127),Z6148,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z488,(R Z4116 u12 12),(R Z7125 u94 94),Z488⟩,⟨Z1392,(R Z4974 u12 12),Z1392,Z1392⟩,⟨Z2341,Z5562,Z2341,Z2341⟩,⟨(R u127 Z3250 127),Z6440,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,Z4392,(R Z7256 u82 82),Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5054 u12 12) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2536 113),Z5763,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3489,Z6628,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3730,(R Z6829 u94 94),(R u65 Z130 65)⟩,⟨(R Z967 u84 84),Z4688,Z7596,(R Z967 u84 84)⟩,⟨Z1893,(R Z5212 u84 84),Z1893,Z1893⟩,⟨(R u127 Z2850 127),Z5995,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z3976 u12 12),(R (R Z6987 u94 94) u108 108),(R u79 Z334 79)⟩,⟨Z1286,(R (R Z4875 u102 102) u126 126),(R (R Z7732 u54 54) u94 94),Z1286⟩,⟨(R u106 Z2182 106),(R (R Z5306 u84 84) u126 126),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3092,(R Z6199 u82 82),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z524 15),(R Z4155 u102 102),(R Z7175 u82 82),(R u15 Z524 15)⟩,⟨Z1426,(R Z4992 u12 12),Z1426,Z1426⟩,⟨Z2368,(R Z5586 u126 126),Z2368,Z2368⟩,⟨(R u63 Z3270 63),(R Z6488 u54 54),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z723 u94 94),Z4454,(R Z7289 u82 82),(R Z723 u94 94)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5072 u84 84) u126 126),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2575 113),(R (R Z5787 u120 120) u126 126),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R (R Z6681 u54 54) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3616,Z6722,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),Z4516,(R Z7343 u94 94),(R u79 Z751 79)⟩,⟨Z1787,Z5134,Z1787,Z1787⟩,⟨Z2664,Z5824,Z2664,Z2664⟩⟩,⟨⟨(R Z190 u84 84),Z3793,(R (R Z6876 u54 54) u108 108),(R Z190 u84 84)⟩,⟨Z1069,(R Z4740 u12 12),Z7644,Z1069⟩,⟨Z1990,(R (R Z5246 u84 84) u126 126),Z1990,Z1990⟩,⟨(R u113 Z2953 113),(R Z6060 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),Z4036,(R Z7037 u82 82),(R u88 Z393 88)⟩,⟨Z1307,(R (R Z4924 u12 12) u84 84),(R Z7792 u54 54),Z1307⟩,⟨(R Z2236 u108 108),(R Z5518 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z6255,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4224 u84 84),(R Z7221 u82 82),(R Z613 u108 108)⟩,⟨Z1493,(R Z5017 u12 12),Z1493,Z1493⟩,⟨Z2467,(R Z5708 u102 102),Z2467,Z2467⟩,⟨Z3355,Z6548,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,(R Z6755 u82 82),(R u1 Z37 1)⟩,⟨(R u79 Z790 79),Z4560,(R Z7395 u54 54),(R u79 Z790 79)⟩,⟨Z1820,Z5153,Z1820,Z1820⟩,⟨(R u49 Z2712 49),(R Z5862 u126 126),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨Z244,Z3848,(R Z6911 u82 82),Z244⟩,⟨(R u88 Z1156 88),(R Z4774 u84 84),(R Z7683 u54 54),(R u88 Z1156 88)⟩,⟨(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R Z5267 u84 84) u126 126),(R (R u104 (R Z2079 u102 102) 104) u120 120),(R (R u104 (R Z2079 u102 102) 104) u120 120)⟩,⟨(R u106 Z3001 106),Z6119,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4080 u12 12),Z7101,(R u65 Z447 65)⟩,⟨Z1364,(R Z4961 u12 12),(R Z7845 u108 108),Z1364⟩,⟨Z2303,(R Z5548 u120 120),Z2303,Z2303⟩,⟨(R Z3201 u54 54),(R Z6344 u54 54),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R u79 Z656 79),Z4354,(R (R Z7239 u82 82) u94 94),(R u79 Z656 79)⟩,⟨(R u22 Z1511 22),(R Z5042 u12 12),(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u49 Z2524 49),(R Z5749 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3420,(R Z6595 u54 54),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z88,Z3701,Z6808,Z88⟩,⟨Z922,(R (R Z4618 u102 102) u126 126),(R Z7567 u94 94),Z922⟩,⟨Z1854,Z5179,Z1854,Z1854⟩,⟨(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R Z5963 u82 82),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126),(R (R (R (R Z2803 u86 86) u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3878,(R Z6944 u54 54),(R (R Z298 u86 86) u102 102)⟩,⟨Z1236,(R Z4829 u102 102),(R (R Z7710 u54 54) u94 94),Z1236⟩,⟨(R u106 Z2116 106),(R Z5286 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3062 127),Z6156,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z496,Z4130,(R Z7143 u54 54),Z496⟩,⟨Z1396,(R (R Z4978 u12 12) u126 126),Z1396,Z1396⟩,⟨Z2345,Z5573,Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R Z6452 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,(R Z4412 u120 120),(R Z7262 u82 82),Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5059 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2541,Z5775,Z2541,Z2541⟩,⟨Z3498,Z6660,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z153,Z3738,(R Z6836 u94 94),Z153⟩,⟨Z974,Z4704,Z7611,Z974⟩,⟨Z1912,(R Z5224 u84 84),Z1912,Z1912⟩,⟨(R (R Z2881 u24 24) u54 54),Z6007,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩⟩,⟨⟨(R u79 Z343 79),Z3990,(R Z6991 u94 94),(R u79 Z343 79)⟩,⟨Z1290,(R (R Z4904 u12 12) u84 84),(R Z7746 u54 54),Z1290⟩,⟨(R (R u106 Z2186 106) u108 108),(R (R Z5310 u84 84) u120 120),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3096,(R Z6211 u82 82),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z544 79),Z4172,(R (R Z7183 u82 82) u108 108),(R u79 Z544 79)⟩,⟨Z1433,(R (R Z4999 u12 12) u120 120),Z1433,Z1433⟩,⟨(R u106 Z2375 106),(R Z5640 u120 120),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3274 63),(R Z6500 u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z729 15),Z4464,(R Z7296 u94 94),(R u15 Z729 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5104,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),(R Z5792 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3543,(R Z6688 u108 108),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R Z6731 u82 82),(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4524,(R (R Z7351 u54 54) u94 94),(R u79 Z757 79)⟩,⟨Z1796,Z5138,Z1796,Z1796⟩,⟨Z2668,(R Z5831 u126 126),Z2668,Z2668⟩⟩,⟨⟨Z194,Z3823,(R Z6881 u54 54),Z194⟩,⟨(R Z1074 u86 86),(R Z4745 u12 12),(R Z7650 u54 54),(R Z1074 u86 86)⟩,⟨(R u104 Z2006 104),(R Z5250 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,Z6080,Z2965,Z2965⟩⟩,⟨⟨Z406,(R Z4046 u126 126),(R Z7043 u82 82),Z406⟩,⟨Z1318,(R (R (R Z4928 u12 12) u84 84) u102 102),(R Z7806 u54 54),Z1318⟩,⟨Z2241,Z5530,Z2241,Z2241⟩,⟨(R u127 Z3162 127),Z6272,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4244 u84 84) u120 120),(R (R Z7225 u54 54) u82 82),(R Z617 u108 108)⟩,⟨(R Z1497 u94 94),(R (R Z5021 u12 12) u102 102),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2479 u40 40),(R Z5716 u126 126),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3380,Z6559,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R (R Z6762 u54 54) u82 82),(R u1 Z41 1)⟩,⟨(R u79 Z794 79),(R Z4580 u120 120),Z7431,(R u79 Z794 79)⟩,⟨Z1827,(R Z5157 u102 102),Z1827,Z1827⟩,⟨(R u113 Z2731 113),(R Z5869 u120 120),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3861,(R (R Z6915 u54 54) u82 82),(R u22 Z261 22)⟩,⟨(R u88 Z1162 88),(R (R Z4781 u84 84) u120 120),(R Z7688 u94 94),(R u88 Z1162 88)⟩,⟨Z2083,(R Z5272 u84 84),Z2083,Z2083⟩,⟨(R Z3013 u126 126),(R Z6128 u94 94),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨Z455,(R (R Z4088 u12 12) u102 102),(R Z7107 u94 94),Z455⟩,⟨Z1371,(R (R Z4965 u12 12) u126 126),(R Z7849 u54 54),Z1371⟩,⟨Z2319,(R Z5553 u102 102),Z2319,Z2319⟩,⟨(R u63 Z3235 63),Z6411,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4364,(R (R Z7245 u82 82) u94 94),(R u79 Z660 79)⟩,⟨(R u22 Z1515 22),(R (R Z5046 u12 12) u126 126),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2528 113),(R Z5753 u102 102),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R Z6611 u108 108),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,(R Z6816 u54 54),(R u65 Z115 65)⟩,⟨Z940,Z4636,(R Z7580 u94 94),Z940⟩,⟨(R Z1868 u108 108),(R Z5184 u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2808 63),Z5971,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z305 15),Z3882,Z6974,(R u15 Z305 15)⟩,⟨Z1260,Z4863,(R (R Z7724 u94 94) u108 108),Z1260⟩,⟨(R u106 Z2168 106),(R Z5298 u84 84),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3073,(R Z6164 u54 54),Z3073,Z3073⟩⟩,⟨⟨(R u106 Z500 106),Z4140,(R (R Z7165 u54 54) u108 108),(R u106 Z500 106)⟩,⟨Z1403,(R Z4983 u12 12),Z1403,Z1403⟩,⟨Z2351,(R Z5578 u120 120),Z2351,Z2351⟩,⟨(R u127 Z3259 127),Z6464,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,(R Z4420 u126 126),(R (R Z7270 u54 54) u82 82),Z710⟩,⟨Z1629,(R Z5063 u84 84),Z1629,Z1629⟩,⟨(R u49 Z2549 49),Z5779,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3508,(R Z6668 u54 54),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z164,Z3746,(R Z6843 u108 108),Z164⟩,⟨Z984,Z4716,(R Z7624 u108 108),Z984⟩,⟨(R Z1920 u102 102),(R Z5229 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R Z2885 u24 24) u40 40) u54 54),Z6015,(R (R (R Z2885 u24 24) u40 40) u54 54),(R (R (R Z2885 u24 24) u40 40) u54 54)⟩⟩,⟨⟨Z353,Z4002,Z6998,Z353⟩,⟨Z1295,(R Z4910 u12 12),(R (R Z7761 u54 54) u108 108),Z1295⟩,⟨Z2191,(R Z5422 u102 102),Z2191,Z2191⟩,⟨Z3106,(R (R Z6216 u82 82) u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z555 79),Z4184,(R Z7187 u82 82),(R u79 Z555 79)⟩,⟨(R Z1442 u84 84),(R (R Z5003 u12 12) u102 102),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z5652 u126 126),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R (R Z3316 u120 120) u126 126),(R (R Z6516 u94 94) u108 108),(R (R Z3316 u120 120) u126 126),(R (R Z3316 u120 120) u126 126)⟩⟩,⟨⟨(R u15 Z735 15),Z4472,(R Z7321 u94 94),(R u15 Z735 15)⟩,⟨(R Z1733 u42 42),Z5109,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2623 113),(R Z5805 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3566,(R Z6703 u54 54),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,(R Z6746 u54 54),(R u65 Z28 65)⟩,⟨(R u15 Z766 15),Z4537,(R Z7368 u54 54),(R u15 Z766 15)⟩,⟨Z1808,Z5144,Z1808,Z1808⟩,⟨Z2687,(R Z5854 u120 120),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z225 65),Z3829,Z6891,(R u65 Z225 65)⟩,⟨(R u22 Z1084 22),(R Z4749 u12 12),Z7663,(R u22 Z1084 22)⟩,⟨(R u104 Z2013 104),(R Z5256 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨Z2978,Z6092,Z2978,Z2978⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4056 u12 12) u84 84),(R Z7050 u82 82),(R u1 Z424 1)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z4933 u12 12) u84 84),(R Z7815 u54 54),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2259,Z5536,Z2259,Z2259⟩,⟨(R u127 Z3166 127),Z6284,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4318,(R Z7229 u82 82),(R u15 Z621 15)⟩,⟨Z1503,(R (R (R Z5026 u12 12) u102 102) u120 120),Z1503,Z1503⟩,⟨(R u49 Z2509 49),(R Z5723 u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z6568,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3677,(R Z6768 u94 94),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4592 u102 102),(R Z7441 u94 94),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1834,(R (R Z5162 u102 102) u120 120),Z1834,Z1834⟩,⟨(R u113 Z2739 113),(R Z5886 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z267 22),Z3866,(R Z6921 u94 94),(R u22 Z267 22)⟩,⟨Z1181,(R Z4817 u102 102),(R (R Z7695 u54 54) u94 94),Z1181⟩,⟨(R Z2104 u42 42),(R (R Z5276 u84 84) u126 126),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3037 63),Z6136,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R Z4104 u12 12),(R Z7119 u94 94),(R (R Z483 u12 12) u42 42)⟩,⟨Z1383,(R Z4969 u12 12),Z1383,Z1383⟩,⟨Z2329,(R Z5557 u102 102),Z2329,Z2329⟩,⟨(R u63 Z3244 63),Z6428,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z688,Z4374,(R Z7251 u82 82),Z688⟩,⟨Z1519,(R (R Z5050 u12 12) u126 126),Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R (R Z5758 u102 102) u120 120),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3464,Z6620,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R Z6824 u108 108),(R u65 Z126 65)⟩,⟨Z962,(R Z4648 u126 126),(R (R Z7586 u54 54) u94 94),Z962⟩,⟨Z1879,(R Z5190 u120 120),Z1879,Z1879⟩,⟨(R u63 Z2826 63),Z5984,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3886,Z6979,(R u15 Z318 15)⟩,⟨Z1268,(R Z4871 u102 102),(R (R Z7728 u54 54) u94 94),Z1268⟩,⟨(R u106 Z2172 106),(R (R Z5302 u84 84) u126 126),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3086,(R Z6188 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u106 Z504 106),Z4148,(R Z7170 u54 54),(R u106 Z504 106)⟩,⟨Z1412,(R (R Z4988 u12 12) u120 120),Z1412,Z1412⟩,⟨Z2358,Z5582,Z2358,Z2358⟩,⟨(R u63 Z3266 63),(R Z6476 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z719,(R Z4436 u102 102),(R (R (R Z7285 u54 54) u82 82) u108 108),Z719⟩,⟨(R u88 Z1650 88),(R Z5068 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2569 113),(R Z5783 u120 120),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3525,(R Z6676 u108 108),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z172,Z3760,(R Z6851 u108 108),Z172⟩,⟨(R Z995 u24 24),(R (R Z4728 u120 120) u126 126),(R Z7630 u54 54),(R Z995 u24 24)⟩,⟨Z1931,(R Z5233 u84 84),Z1931,Z1931⟩,⟨(R u49 Z2930 49),(R Z6023 u54 54),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4012,(R Z7007 u54 54),(R (R Z377 u24 24) u40 40)⟩,⟨Z1299,(R Z4915 u12 12),Z7767,Z1299⟩,⟨Z2198,(R Z5464 u102 102),Z2198,Z2198⟩,⟨Z3115,(R Z6224 u82 82),Z3115,Z3115⟩⟩,⟨⟨Z593,(R Z4202 u84 84),(R Z7198 u82 82),Z593⟩,⟨(R Z1446 u84 84),(R Z5008 u12 12),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5660 u120 120),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3324,(R (R Z6527 u54 54) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),Z4492,Z7333,(R u79 Z743 79)⟩,⟨(R Z1737 u42 42),Z5113,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2634 113),(R (R Z5810 u102 102) u126 126),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3579,(R Z6712 u54 54),Z3579,Z3579⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36833 ok36833)
